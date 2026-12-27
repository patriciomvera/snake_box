import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2480233 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (lf 106113677893785) (lf 106115691389089) (lf 61029808365607)) (node (node (lf 1302673) (lf 126455112319016) (lf 1302673) (lf 1302673)) (lf 10847144907794660253730) (lf 745549) (lf 16040943847)) (node (node (lf 117108525670533) (lf 139653278580836) (lf 117108525670533) (lf 117108525670533)) (lf 12819226791) (lf 47834326425623) (lf 2056315)) (node (lf 119857371906203) (lf 105015642841255) (lf 12913153249393756520478) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 55531042086981) (lf 128108608659625)) (node (node (lf 11879456905) (lf 109963377180726) (lf 11879456905) (lf 11879456905)) (lf 26940786663461) (lf 15906480325) (lf 17248886961)) (node (lf 10256632915856673923090) (lf 12953460905) (lf 119311441764505) (lf 68727664902204)) (node (lf 87971467526284) (lf 106115288703129) (lf 6510338081) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 100065759117336) (lf 22541666164741) (lf 22541666164741)) (lf 55528088969221) (lf 1630279) (lf 4501501009324950700074)) (node (node (lf 10403111059) (lf 2080894) (lf 10403111059) (lf 10403111059)) (lf 8560081976655523119240) (lf 123709085524113) (lf 811091)) (node (lf 18143619768329) (lf 11289650596080848748562) (lf 14967070931) (lf 572022031244836926)) (node (lf 10671579287) (lf 35738356211759) (lf 6913040483) (lf 3326247))) (node (node (node (lf 110512261177481) (lf 116558702215196) (lf 110512261177481) (lf 110512261177481)) (lf 125905424130181) (lf 43985364631560) (lf 16980484325)) (node (node (lf 46732801122309) (lf 117661971955796) (lf 46732801122309) (lf 46732801122309)) (lf 129754184630412) (lf 1744981) (lf 1040503)) (node (lf 101715631349897) (lf 101167217918116) (lf 8389402653) (lf 17249050817)) (node (lf 35736342732817) (lf 140200551833759) (lf 55531981545509) (lf 3326271)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 141300197695649) (lf 531481387455791142)) (node (node (lf 1187857) (lf 1474612) (lf 1187857) (lf 1187857)) (lf 127004935774371) (lf 1925325) (lf 17114718383)) (node (lf 7822122132367603810436) (lf 1450033) (lf 531472590289027094) (lf 8523833451)) (node (lf 2214830101) (lf 9076653869361651925158) (lf 140202833862875) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 11953940565911115702276) (lf 15638241481)) (node (node (lf 14027202705) (lf 125356540198966) (lf 14027202705) (lf 14027202705)) (lf 26391030841380) (lf 1712209) (lf 1153052362330144944)) (node (lf 118207768879251) (lf 1581233) (lf 123709622493385) (lf 17181942010)) (node (lf 4228128799) (lf 864792845495992472) (lf 123710025179345) (lf 3277083))) (node (node (node (lf 40133852274697) (lf 116558433779736) (lf 40133852274697) (lf 40133852274697)) (lf 10773348927598900822020) (lf 179227241136199) (lf 9224444023324234498218)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 163830319898658) (lf 1728595) (lf 2056439)) (node (lf 13745371906056) (lf 12282388643) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 14966579351) (lf 69823350956063) (lf 6913024035) (lf 3244337))) (node (node (node (lf 900812294115631236) (lf 126454307012636) (lf 900812294115631236) (lf 900812294115631236)) (lf 125906229436549) (lf 110514274869385) (lf 2072813)) (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 5704818709) (lf 8523800679)) (node (lf 7969822190145161576596) (lf 101167217803412) (lf 12839366270349736509468) (lf 3162371)) (node (lf 53328528744465) (lf 1144019871287591070) (lf 55531914428452) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3195229) (lf 1089541) (lf 1089541)) (lf 123708011454609) (lf 1153027620231053472) (lf 9076870068535266394310)) (node (node (lf 5435957257) (lf 117659824472116) (lf 5435957257) (lf 5435957257)) (lf 100617059360931) (lf 663629) (lf 17248936169)) (node (lf 17044108140563) (lf 1369121227842846736) (lf 9076798002144061571270) (lf 16980599003)) (node (lf 88521223397517) (lf 9076653868811560468630) (lf 140202833862815) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 125908377215173) (lf 1049465172316979368)) (node (node (lf 3422724115) (lf 1572928) (lf 3422724115) (lf 3422724115)) (lf 97318121824421) (lf 1513254010118275088) (lf 1153051262549885104)) (node (lf 100615985488019) (lf 11879653521) (lf 1008925627905638600) (lf 69827243663455)) (node (lf 4228112407) (lf 35738221977629) (lf 141302345441441) (lf 3178789))) (node (node (node (lf 9740205143287027277828) (lf 126454038577176) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 12148056227) (lf 15436792007) (lf 1639370194860933196)) (node (node (lf 15944596496389) (lf 139650862661696) (lf 15944596496389) (lf 15944596496389)) (lf 129204361715875) (lf 6107619411) (lf 2056419)) (node (lf 119307280507029) (lf 29140480991253) (lf 6510305309) (lf 9408965512754617893054)) (node (lf 18144022470681) (lf 11732696719620923834398) (lf 15369789603) (lf 3227955))) (node (node (node (lf 10537246853) (lf 100066832859176) (lf 10537246853) (lf 10537246853)) (lf 56627600613411) (lf 119311039013061) (lf 15906676941)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 4228243495) (lf 119311307415701) (lf 7986798647)) (node (lf 1269787) (lf 34638307581975) (lf 53332690034775) (lf 3227907)) (node (lf 87046200935750735069642768) (lf 35738356260897) (lf 130307497435301) (lf 3342663)))) (node (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 55530505183301) (lf 9076870068535266164902)) (node (node (lf 2951695242168969035784) (lf 138550545711156) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1035923583082487970) (lf 893005) (lf 16040730801)) (node (lf 47830836387863) (lf 1450159) (lf 9076798002144061472918) (lf 2072701)) (node (lf 720662262378037388) (lf 106115288719529) (lf 1144037465621479582) (lf 3277077))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 55528088969251) (lf 125908377182341) (lf 7315742763)) (node (node (lf 5570224147) (lf 1835104) (lf 5570224147) (lf 5570224147)) (lf 101716168335497) (lf 15101206733) (lf 974899)) (node (lf 963870386419851410) (lf 3557187619) (lf 1794139) (lf 572024230805094494)) (node (lf 10805829787) (lf 1423172670715232284) (lf 1153045214564843680) (lf 3326245))) (node (node (node (lf 110511187370117) (lf 100066027552796) (lf 110511187370117) (lf 110511187370117)) (lf 11342749829) (lf 44535120437257) (lf 1941739)) (node (node (lf 46730922074117) (lf 125357748158536) (lf 46730922074117) (lf 46730922074117)) (lf 15906152589) (lf 14698586323) (lf 1859763)) (node (lf 119309428007063) (lf 29140413874196) (lf 8389402709) (lf 17249067233)) (node (lf 53330676293663) (lf 140200686117047) (lf 1053968771944571042) (lf 3326269))) (node (node (node (lf 253969) (lf 116559507521576) (lf 253969) (lf 253969)) (lf 30239724199971) (lf 7969930299079227113608) (lf 69826438324271)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 12819243183) (lf 117112082825364) (lf 17114783927)) (node (lf 1270064574955216914) (lf 531454995955236886) (lf 69825498701855) (lf 3293443)) (node (lf 106113677910169) (lf 35738289143840) (lf 1062975421309026468) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 141300197744825) (lf 61029808136231)) (node (node (lf 1433745) (lf 138549740404776) (lf 1433745) (lf 1433745)) (lf 10847144912193109418018) (lf 876635) (lf 17114718443)) (node (node (lf 117110136348821) (lf 138553901154406) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 52232641372183) (lf 8523849851)) (node (lf 119857371898002) (lf 105015642742935) (lf 12913288357932669026334) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 3422871587) (lf 55531042021381) (lf 15638257865)) (node (node (lf 14026940553) (lf 116560447045686) (lf 14026940553) (lf 14026940553)) (lf 22542605918217) (lf 13758931085) (lf 15638077617)) (node (lf 10256777031044749778962) (lf 11879653521) (lf 123709622509769) (lf 141304224768237)) (node (lf 1302559) (lf 101716973658265) (lf 53332689952801) (lf 3326231))) (node (node (node (lf 40133852209157) (lf 1245208) (lf 40133852209157) (lf 40133852209157)) (lf 55528894275589) (lf 56630687899719) (lf 15906726059)) (node (node (lf 7748434236364146507923) (lf 109964048269376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8560118005452542083208) (lf 14027399313) (lf 811059)) (node (lf 18143619751945) (lf 12282405043) (lf 16846151899) (lf 140204578693311)) (node (lf 12819095707) (lf 35738356211743) (lf 7181475939) (lf 3195179))) (node (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 12148056197) (lf 43985364615176) (lf 15906676941)) (node (node (lf 83418980732527781374738436) (lf 125358553464916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 129754184581260) (lf 5704933445) (lf 974951)) (node (lf 119309428072601) (lf 101167217918100) (lf 8389304397) (lf 141304224555201)) (node (lf 53328528777233) (lf 864796144030826654) (lf 59930162274341) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 869299194036617376) (lf 531485236082032678)) (node (node (lf 3288473613) (lf 105565196386356) (lf 3288473613) (lf 3288473613)) (lf 100617059377319) (lf 1925339) (lf 140203773485287)) (node (lf 7822230218758660702340) (lf 35737416622121) (lf 531476438915268630) (lf 8523833435)) (node (lf 4093911069) (lf 9076653869361651925142) (lf 123710025195679) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 12013838499) (lf 117111747322053) (lf 15638241449)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 22542538801160) (lf 53331750395977) (lf 1071986469257216176)) (node (lf 100615985504407) (lf 1450129) (lf 123709622493337) (lf 16980590828)) (node (lf 6375612447) (lf 833265998702641304) (lf 141302345490649) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 11342749859) (lf 127008023060679) (lf 1941613)) (node (node (lf 46730922074131) (lf 125357211287616) (lf 46730922074131) (lf 46730922074131)) (lf 11745452195) (lf 5839167571) (lf 2023651)) (node (lf 17593863946248) (lf 12282388627) (lf 1126021967331868826) (lf 9445881521099733975230)) (node (lf 14966841503) (lf 69823216672815) (lf 7181459491) (lf 3260721))) (node (node (node (lf 1207006483456303108) (lf 138548935098396) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 8412526037914533249156) (lf 114912455614601) (lf 1941709)) (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 46734747664404) (lf 8523800663)) (node (lf 7969822186296669536392) (lf 1499191) (lf 12839492374438240419868) (lf 3187075)) (node (lf 53330676293657) (lf 1144019320927797406) (lf 59380406452260) (lf 3211591)))) (node (node (node (node (lf 872488965) (lf 3244381) (lf 872488965) (lf 872488965)) (lf 7084274890716363292816) (lf 9445602264933327044768) (lf 9076870068535266394278)) (node (node (lf 3288604689) (lf 123157382692916) (lf 3288604689) (lf 3288604689)) (lf 127005875298467) (lf 7315529805) (lf 16040927441)) (node (lf 30238247673875) (lf 1369129474381430800) (lf 8191327264458147414166) (lf 17114816747)) (node (lf 86322065875085) (lf 106115288719541) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 8338730055520019054755) (lf 117111478853765) (lf 1925227)) (node (node (lf 5570207763) (lf 1638472) (lf 5570207763) (lf 5570207763)) (lf 92919941079177) (lf 1513262256791060496) (lf 1007735)) (node (lf 118209782145171) (lf 12953460881) (lf 977398781112287384) (lf 69827243663423)) (node (lf 6375596055) (lf 68723839311925) (lf 1153045214564909264) (lf 3195173))) (node (node (node (lf 9740205152083120300036) (lf 138548666662936) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 15369281699) (lf 1646665) (lf 1639378441399517260)) (node (node (lf 29139004497941) (lf 116561655005256) (lf 29139004497941) (lf 29139004497941)) (lf 128654538793122) (lf 5839151123) (lf 2056403)) (node (lf 88520954929289) (lf 33538661720085) (lf 8389353557) (lf 17249067261)) (node (lf 35736342749213) (lf 11732696719070564040734) (lf 15772475619) (lf 3195197))) (node (node (node (lf 112710479093893) (lf 1376296) (lf 112710479093893) (lf 112710479093893)) (lf 30239724216359) (lf 128107668906181) (lf 16980484301)) (node (node (lf 86321931657349) (lf 139652339056726) (lf 86321931657349) (lf 86321931657349)) (lf 7449468967) (lf 118761551708356) (lf 7986667575)) (node (lf 1270031589472165906) (lf 279253416822489110) (lf 69825498701915) (lf 3252619)) (node (lf 88521357631641) (lf 35738356162593) (lf 1062977070778040516) (lf 3162443)))) (node (node (node (node (lf 1409392645) (lf 3244383) (lf 1409392645) (lf 1409392645)) (lf 2617548835) (lf 55531042054213) (lf 9076870067985174806694)) (node (node (lf 10805715085) (lf 139650057355316) (lf 10805715085) (lf 10805715085)) (lf 1035927981128999074) (lf 14027432133) (lf 17248919785)) (node (lf 47832447000599) (lf 106114751783081) (lf 9076798001593970114710) (lf 8389615725)) (node (lf 87971467575444) (lf 106115288719513) (lf 1144036915530088606) (lf 3326229))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 55528894275619) (lf 954875284611965060) (lf 7449960547)) (node (node (lf 3025491222364862709779) (lf 1867876) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 97318121808009) (lf 123709085556881) (lf 1007715)) (node (lf 1253401) (lf 3557187603) (lf 778331) (lf 572024230805094462)) (node (lf 10805829783) (lf 1423205656265465884) (lf 9445746397715736690848) (lf 3211559))) (node (node (node (lf 110512261111941) (lf 1277980) (lf 110512261111941) (lf 110512261111941)) (lf 15369314469) (lf 43985364631620) (lf 139104127639781)) (node (node (lf 46732801155093) (lf 126457259802696) (lf 46732801155093) (lf 46732801155093)) (lf 96768433094796) (lf 14295916691) (lf 1728691)) (node (lf 88520954912905) (lf 32988905898004) (lf 6510256157) (lf 17249067201)) (node (lf 18143888220177) (lf 140200686117039) (lf 1876069) (lf 3211583))) (node (node (node (lf 385041) (lf 117659019165736) (lf 385041) (lf 385041)) (lf 56628540137507) (lf 8560262138234951729288) (lf 69826438291503)) (node (node (lf 117108257235077) (lf 139653010145376) (lf 117108257235077) (lf 117108257235077)) (lf 11745452199) (lf 118761551593620) (lf 16577781975)) (node (lf 87421711769747) (lf 531458844581478422) (lf 69825364451415) (lf 3326211)) (node (lf 123705863954585) (lf 35738289045536) (lf 1062977070777794724) (lf 3293515))))) (node (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (lf 106113677893777) (lf 141300197744817) (lf 531485236082262086)) (node (node (lf 1433759) (lf 139649252048936) (lf 1433759) (lf 1433759)) (lf 96218610196643) (lf 181426532859980) (lf 17114718439)) (node (node (lf 117110136283269) (lf 139653412798566) (lf 117110136283269) (lf 117110136283269)) (lf 16040583343) (lf 531476438915366982) (lf 8389615723)) (node (lf 1286173) (lf 135802505322663) (lf 12913288357382577635358) (lf 3260685))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (lf 3615787041520735256611) (lf 11953868503918762827780) (lf 15638257833)) (node (node (lf 11879587985) (lf 117659958689846) (lf 11879587985) (lf 11879587985)) (lf 26940786663433) (lf 15906480269) (lf 17248690353)) (node (lf 10256777044239291965458) (lf 1450153) (lf 123709622509721) (lf 140754468946156)) (node (lf 2214846491) (lf 106115288604825) (lf 6510223393) (lf 3195163))) (node (node (node (lf 40134925950981) (lf 105563317338136) (lf 40134925950981) (lf 40134925950981)) (lf 10773132748219717271556) (lf 179226167279687) (lf 16846282987)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (lf 8560118009301034123400) (lf 15101206673) (lf 679987)) (node (lf 144128933447761928) (lf 12148170915) (lf 14967070875) (lf 140203773386943)) (node (lf 14966579355) (lf 69823350956087) (lf 6778806307) (lf 3178801))) (node (node (node (lf 756688309946753156) (lf 123155772080156) (lf 756688309946753156) (lf 756688309946753156)) (lf 15369412773) (lf 119310502125765) (lf 1941733)) (node (node (lf 83418980840616371454885892) (lf 126458065109076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1433647) (lf 5704933397) (lf 974935)) (node (lf 6789122479188201341064) (lf 828761849185206420) (lf 8389304349) (lf 17248821441)) (node (lf 53330676293661) (lf 1144019871287656622) (lf 59380406698052) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (lf 123705863905425) (lf 1153027620231119024) (lf 4353927053985891008550)) (node (node (lf 2214731785) (lf 109963242962996) (lf 2214731785) (lf 2214731785)) (lf 127005338443943) (lf 15705260236) (lf 140203773452463)) (node (lf 7822230220957683957892) (lf 35737416572945) (lf 119311441748167) (lf 17114833147)) (node (lf 4093878293) (lf 9076626847213796245654) (lf 140202833862871) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3260783) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 125907840344261) (lf 128108474212521)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 26391030841352) (lf 53331750395921) (lf 1153052362329948336)) (node (lf 118208171548823) (lf 106114751733905) (lf 119311307448473) (lf 17181941996)) (node (lf 2080595991) (lf 864792845495894168) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 99517145063587) (lf 14362935495) (lf 68726792478821)) (node (node (lf 29139004465171) (lf 126456722931776) (lf 29139004465171) (lf 29139004465171)) (lf 15772016811) (lf 6107603027) (lf 2023635)) (node (lf 17593863929864) (lf 1482805) (lf 6510305365) (lf 9445881521099197104318)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 15504023779) (lf 3309873))) (node (node (node (lf 10537279629) (lf 139648446742556) (lf 10537279629) (lf 10537279629)) (lf 1368103) (lf 119310502125705) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 4228243499) (lf 119311307530437) (lf 8523800631)) (node (lf 7969822190145161576584) (lf 34638307680279) (lf 12839492371139302883356) (lf 3195139)) (node (lf 53330676293649) (lf 1581121) (lf 130307766132933) (lf 3227975)))) (node (node (node (node (lf 1409359877) (lf 3277149) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773776) (lf 1153027619828400288) (lf 8781695141208057757862)) (node (node (lf 5436088337) (lf 125356405981236) (lf 5436088337) (lf 5436088337)) (lf 127005875364007) (lf 630853) (lf 16040927409)) (node (lf 47830433718291) (lf 11879702697) (lf 9076798002144061571222) (lf 17114816731)) (node (lf 88521223348365) (lf 101717107974313) (lf 140202699579551) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 125907571875973) (lf 7449976939)) (node (node (lf 1812127763) (lf 1736788) (lf 1812127763) (lf 1812127763)) (lf 128104447402149) (lf 123709085556937) (lf 974947)) (node (lf 118209782210711) (lf 1466419) (lf 1008925627905540248) (lf 69827243532351)) (node (lf 6375858207) (lf 68723839311901) (lf 1013431976446263456) (lf 3260709))) (node (node (node (lf 92918464454789) (lf 92369446043676) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436579) (lf 40136939708425) (lf 15906726117)) (node (node (lf 46731190542357) (lf 117661166649416) (lf 46731190542357) (lf 46731190542357)) (lf 11476967565) (lf 12470404365078758055954) (lf 2056371)) (node (lf 119307817394327) (lf 32988906012708) (lf 8389353501) (lf 141304359002337)) (node (lf 35736342749209) (lf 106115691372719) (lf 15504007331) (lf 3244349))) (node (node (node (lf 13758603405) (lf 105564391079976) (lf 13758603405) (lf 13758603405)) (lf 56628003282983) (lf 128106595131529) (lf 1957999)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 118761551708308) (lf 17114783975)) (node (lf 10404368998033204142098) (lf 531458844581576742) (lf 69825498701911) (lf 3260675)) (node (lf 106113677910173) (lf 35738221944865) (lf 1062977070778040484) (lf 3195211)))) (node (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (lf 3422855203) (lf 46734143692805) (lf 15638257893)) (node (node (lf 14026940557) (lf 1490998) (lf 14026940557) (lf 14026940557)) (lf 1035927981531652258) (lf 15906513101) (lf 17248919761)) (node (lf 47832446984211) (lf 11879702697) (lf 123709622509781) (lf 8389615677)) (node (lf 87971467575436) (lf 101717107875993) (lf 1843297) (lf 3211543))) (node (node (node (lf 22541129293829) (lf 92369177608216) (lf 22541129293829) (lf 22541129293829)) (lf 29139809902597) (lf 1026932878649892996) (lf 8255299691)) (node (node (lf 10403094675) (lf 1884262) (lf 10403094675) (lf 10403094675)) (lf 6789194545579406164104) (lf 14027432081) (lf 1007699)) (node (lf 18143619768341) (lf 3691405347) (lf 745555) (lf 572024230804963390)) (node (lf 12819112095) (lf 1423205656064065564) (lf 1153045214162190496) (lf 3227943))) (node (node (node (lf 92919001391241) (lf 105563585773596) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063557) (lf 360328107062231048) (lf 15906726117)) (node (node (lf 29139004465157) (lf 138551887888456) (lf 29139004465157) (lf 29139004465157)) (lf 129754184630436) (lf 14698602707) (lf 1126035161941164210)) (node (lf 101715094446217) (lf 101716973625493) (lf 8389402701) (lf 141304358772929)) (node (lf 35736342732825) (lf 140200686117023) (lf 59930162520133) (lf 3244351))) (node (node (node (lf 385055) (lf 123156577386536) (lf 385055) (lf 385055)) (lf 56628540203047) (lf 8560262142083443769480) (lf 1648378493627318318)) (node (node (lf 117110136316053) (lf 126459138850916) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 1761367) (lf 16577781943)) (node (lf 120407194837147) (lf 105015777091763) (lf 52232909938719) (lf 3350935)) (node (lf 123708011454623) (lf 35738154827808) (lf 1892455) (lf 3342667))))) (node (node (node (node (node (lf 141839281831940) (lf 3195219) (lf 141839281831940) (lf 141839281831940)) (lf 123705863938193) (lf 141300197744801) (lf 531485236082262054)) (node (node (lf 11678236816) (lf 100067638165556) (lf 11678236816) (lf 11678236816)) (lf 100616656707747) (lf 1794253) (lf 16040911023)) (node (node (lf 6641530511650192507012) (lf 139654889193596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8781505959783715651750) (lf 531476438915366934) (lf 8389615707)) (node (lf 33537319477269) (lf 7010591510958326464662) (lf 123710025195735) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 11953940561512800755716) (lf 128108608430249)) (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 26940786647049) (lf 1062963875027648652) (lf 1153052362330144976)) (node (lf 100615582834835) (lf 12953460881) (lf 119311441666201) (lf 140754468946156)) (node (lf 2214846487) (lf 864792845495992488) (lf 53332622835744) (lf 3244315))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 10773348921001831055364) (lf 179227241021511) (lf 16846250155)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 8560118009301034107016) (lf 1008921229187940496) (lf 549504032302579762)) (node (lf 17593863946260) (lf 12148170899) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 12819095703) (lf 69823350956079) (lf 7181492323) (lf 3211569))) (node (node (node (lf 900803498022609028) (lf 125354795368476) (lf 900803498022609028) (lf 900803498022609028)) (lf 15369281669) (lf 128106595147973) (lf 16980484301)) (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 46734814781461) (lf 974903)) (node (lf 7969714099905612644488) (lf 99517749035156) (lf 8389238813) (lf 1157564759124213952)) (node (lf 35736342700049) (lf 1144019871287656606) (lf 59380406698020) (lf 3227973)))) (node (node (node (node (lf 10872832132) (lf 3178845) (lf 10872832132) (lf 10872832132)) (lf 123708011454617) (lf 1153027620231119008) (lf 131407277777063)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (lf 127005875314855) (lf 5436448837) (lf 1144045712696983726)) (node (lf 1237015) (lf 1369129474381430824) (lf 119311441649815) (lf 16980599019)) (node (lf 2213753419977885646860) (lf 9076653869361651826838) (lf 123710025162911) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 12013854883) (lf 112713432342661) (lf 15638012073)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 26391030824968) (lf 53331750363153) (lf 1153052362061512880)) (node (lf 118209782161559) (lf 12953460905) (lf 123709622395033) (lf 2089087)) (node (lf 6375596059) (lf 864792845361676440) (lf 123709622460577) (lf 3277089))) (node (node (node (lf 9740061028098951421956) (lf 125354526933016) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905424130211) (lf 15436677319) (lf 68726792429645)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 15771984035) (lf 5704933395) (lf 2023603)) (node (lf 101715094462613) (lf 33538661834789) (lf 8389402715) (lf 9445881518900173848766)) (node (lf 1318945) (lf 11732417495893667069982) (lf 15772459235) (lf 3326257))) (node (node (node (lf 112710479126669) (lf 98967321215016) (lf 112710479126669) (lf 112710479126669)) (lf 30239321546787) (lf 128106595147913) (lf 16980484325)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 7449468971) (lf 117112149942421) (lf 7986798679)) (node (lf 7969822190145161560200) (lf 30239992635415) (lf 1826911) (lf 3219847)) (node (lf 87045020344130017658339344) (lf 35738356260913) (lf 128108474179749) (lf 3260743)))) (node (node (node (node (lf 2483101701) (lf 3342685) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624741008) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 5436219409) (lf 126455917625396) (lf 5436219409) (lf 5436219409)) (lf 819750800968704162) (lf 7315497029) (lf 17248936113)) (node (lf 30238650343447) (lf 12953460911) (lf 9076770979996205891734) (lf 1144052860663447770)) (node (lf 720662262378037388) (lf 101717107974297) (lf 1008928926708973726) (lf 3227925))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902627) (lf 125908377247941) (lf 7315742819)) (node (node (lf 3422740499) (lf 1753174) (lf 3422740499) (lf 3422740499)) (lf 97318121824393) (lf 14027432137) (lf 974931)) (node (lf 963857191877664914) (lf 3691421747) (lf 1008925627771322520) (lf 69826438225983)) (node (lf 3468267126628559306774) (lf 68723570810909) (lf 1153045214564909216) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (lf 12148088997) (lf 44535120453641) (lf 16980484331)) (node (node (lf 29138736029701) (lf 123158724870216) (lf 29138736029701) (lf 29138736029701)) (lf 11879620749) (lf 14430150867) (lf 1859795)) (node (lf 119307280507017) (lf 32988906012692) (lf 6510256205) (lf 141304359002305)) (node (lf 53328528793625) (lf 106115691372703) (lf 15772442787) (lf 3277117))) (node (node (node (lf 918820095555379332) (lf 109962437656616) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540153895) (lf 8560262142083443769540) (lf 69826438324327)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 972894631594852500) (lf 17114783959)) (node (lf 1270064574955225115) (lf 531458844581576726) (lf 53332690001951) (lf 3285391)) (node (lf 123705863954589) (lf 35738289143856) (lf 1044961022799544484) (lf 3244363)))) (node (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (lf 6644080675) (lf 55530236715013) (lf 128108608659657)) (node (node (lf 10805715081) (lf 105565330604086) (lf 10805715081) (lf 10805715081)) (lf 1384489) (lf 14027432077) (lf 17248886993)) (node (lf 47832447049751) (lf 12953460911) (lf 119311441764553) (lf 8389500989)) (node (lf 86321998758028) (lf 106115288703145) (lf 6510338129) (lf 3227927))) (node (node (node (lf 40133315338245) (lf 98966247473176) (lf 40133315338245) (lf 40133315338245)) (lf 55528894308389) (lf 1026937276964839556) (lf 7449960491)) (node (node (lf 14161191059) (lf 2064508) (lf 14161191059) (lf 14161191059)) (lf 8560118009301034123428) (lf 15101206729) (lf 1007667)) (node (lf 13745439023113) (lf 3691405331) (lf 745499) (lf 572024230268092478)) (node (lf 14966595743) (lf 1564735) (lf 1859683) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 109961632350236) (lf 110511187435657) (lf 110511187435657)) (lf 125906229469349) (lf 40136872591368) (lf 16980484331)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 1062946280492531852) (lf 14430134419) (lf 2023543)) (node (lf 119309428007061) (lf 828761849185206420) (lf 6510190621) (lf 17249050849)) (node (lf 53328528777241) (lf 140200551833775) (lf 59930162520101) (lf 3277119))) (node (node (node (lf 148437157003280) (lf 125355600674856) (lf 148437157003280) (lf 148437157003280)) (lf 10846928735012546469922) (lf 8560262142083443753096) (lf 1648386740300103726)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 16040452267) (lf 52232641470487) (lf 16577650871)) (node (lf 120407060603027) (lf 105015777091751) (lf 69825364418591) (lf 3178761)) (node (lf 88521223381137) (lf 106115691389105) (lf 61029808365639) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2480233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22400b80150032004c01c81751126215c115885d074a05b40fc892d010e274442c49138f4612143bec77d0ff9224e0098015002e02340b9817511260e741d289129127004401c8013002a022401f808d021e05cc0ba898b1126222a4c5c0390026005400b8089011a043c0b981751162262c45c89e9010e07e40b6852d13e3156c45a49e9916227444e9c92d113925762ba873c82eb05d442d422b8a5a149c43089b110c505d644483b1031d05ce01e895d007605cc437822b02ea21e4008810f02e2215441e80f512f6274a4aec03b13e20044087817113d208ac41d897b02ea2124081898f12b927ce36b84f493e327a41afc01106bd27be25a85bc93db1c3c4f5c711091927a60b9888893cf080c3d2c4bf0a5e16f23b7c755133505d6115803b00f2005400c80011362048c3ce876f0f4a14fc0ba49e587b60f7404349e3858a089c16349e1850e0e324c9c28b010d05ce115803b00f2005c00a800106b20cdc4c9817293bf0c9412d82c693bb14bc101816c93b7093c16149d78b9a17ca4e9c98f135a003a4dfc3b106b526b61288366845700f41158872935309441b049a3878a1cea115c22b0076210a4d0c257064a0b1a4cec08f07f9214614782c2845708ac42883b1002e00541ad49998d0a1d224c9c9a90241242e3d087ef905e1fba428c01106be2222422c44b0df6145a1afc97b121508ae01f803b002e0064115884706be189c316885113aa213a1afc03b045621140088015002e0d7c4cc83991325266e3868728933300ec11588450642004401c8015002e0d7c16282c704b6213c4968841051e00ec00b801913aa21424c9c92d10810d7e422883f073e25ec48f422b821e00fc0448017002a006401c80110456230c1af839d1227244c4c94987886217da4b1c28505810d7e1af86270c5a23344ea88ca8b570a1c1a4838c86bf0d7c46289bf1332232c12582c305122754466435f8b560d7c0438315058a0a2c489c92d113d16ae445898704ae156c464852f02da05ac0fd80e9010e003c18a828505790d7e2ad88c90a5e26b2115c18502e2043c01f8089002e005401c8011074a0c84115835f111a16ac469892d1142274404381f902ca03ac007824b050e0af22d5c321074a24b445089d10ab6021c46b81f907ae05b420985ab03990d7e19083a51346095c4bd89d706be08b4489422b830a043c01f8089002e005400c80390022224c4b1899d04550ad61ec86f90e9108ae313899b074a0c8411582b513b625444eb422b874a0c8415e824b1332274c043822b07ae0e1a4cdc3a513a2266c142899913a5266e1d289d106420af44cd89d2933b0e94190899d1342276e04381f907ae102a4d0c98b134126761d2898b13a226824b1c3a506420b1c162824b12c626744cc892d11460a3c47289d58b8217a24e9c92d1145258e1d2898b13a6258c293855b136223aa4e9c3a51316270c4d0c55b125a229a449c3a5131606144ea89db11262684447852d132e05b400781f913a5276e4d1832104ae275c17d822d0c4e0e9414e89d986860d824ebc2db05ba129403b48938ab6224a4eac3a513160c84163824b04ae224c00789970ab6223a4e9c285010d274614589c5938a0f544e7c6cf071d273600789cb850e0d241c349c985f2271e0de8086938b0f541c3496392c605b24e1c31b05160b124e0c31b010d26fe296843102d626cc2fb80eb137b093c007490b8746242a4ddc24d06c126e61a28360936f136427a49b588fa11ec24d843e93671b5c2e8899109ed26c626584ea935f199419484bf0eca1ac24d6c1fb02d926ae37b851493531e7441c87a4934f0d1c4d2c0e906c5268e1908257073e0af24d0c9931342264c4c38321057a095c1258999111d261e445898711892686461888d0642095c15e499f8cde1c9a4cec25b1339265e2968996933b232c47183a51337092c4ccc52d001e265e075816a8f8720e43e149958daa1caa4c9c3a3074a222a4c8c0eb001d263e26d80c2931b232c10788f4931714bc107816c931321dc31588d8930f03f4296816a930b0cbc357498380fe12143c488390fe926061c4838d038e04da4bfc4d70a2d25f61a380f106c525ee1a38345001d25e60ee83fc845708ac4bbc34b001d25d626b851492e7070c2a5497183860f8a4b7c2770c0d25b626b851092d7192c390496981d6259e26d84f492cb0834043496383f2021a4b0c07f00a61e1c41b877e92bf040c1b3495d92320d9a4adc6f10c0e1b0c1bc495981460b024abc7f10f2301fc3be879092ab07e4105808692a701b40554951845a0a724a7c205010d25361948410929707f41088086929309dc1ba4947882e13aa4a2c66504ca17d248ac6f11229250e11f835492830b8c170822905a524fe0f583f8927b03d41b1493b898a16e249cc06d05c524de3b588230ca524d60f283f8866318ac19882c701461ac2499c00700fe1db441c87888ee7001c3b98770926319a4393492f866e0d5a496c33706b124ae00384850ee220d43fb4929898a0cc43574927874a1052492c0df06ad248e03f83110f0e20dc3e2492184ae0994318491f84ae0d8248ec7130e2a123248dc20703ee021a48cc24d04ba003a48bc625051e0b1248ac2770c0e1b0c1ba491381d2003a488c11f0aee0f0c487c5070d8a0dda486c43109e5242e1b0836301d203e4484c24d001d) (q (ReplayFast.packedGroup 6 0xddc4a48b230e7622f42b786750b6e16e435485250952187445b88bb0a06106c22d4b8196f6192c3b286650f4a2dfe43988bb116608fc53e4b7d8ab222e25bdc3a5082a2de62ac8b778eca22e23bec281090a1df43e049c9810602040368ae707d6067407381830a8a156445c875d082a057c2db40a5814a27225bac5d104652dce368861296e31b0c2f34b6f82660e2a3b4c007048e1da441b87b096db179c3fac6c306b11dc6179821b0aa6158c2c0881b103220d441c87710f7a1fd40038485047a19dc1404b6b8b2216e434c874c96d30cac18c808692a7017c4a94b67859e08ca1f3c6710cba12321f2c3e7010a0f92414c4850cfa1fd441c882896cb14bc25f85b48f971f2c41787ae96c71bfc09a838a96c31b541c4410d824e04325afc12f0a252776031812f13b92d7606d835696b710445acc75b11812d5e06d814696ab19942fd4b53899a1b1a117c231045e1b725a8c3ab08292d3e2bf857b13052d363ad86850d512d2e2e885f896872d0c03f4b49818a059a5a3c26f04492d1633a861a83df01fc0f78b438f0e20dc3d64b418cca096c2fd4519877e0dda096c12d0b1e144e28986cd0a311ece41c87b2967f1bec2258518967b043c0b44b3b8ed61f9259cc6e711392cde1e887df8fbe01fa3c6c82f0f192cd61b885089667140c3044adf8d0a285c56f48af8dc222ba598c33712912cbe37286e711492cb645c88c1165715d445b49538986254a594c33706e92c9e1db885a964b19ac3564b23877e2ba44604b218c461a143574b1f839e104258ec3b706a92c6e34186590d592c661db8b1781be24ba58ac33712852c4e225851096231aac3098319052d2c3e1db8356961b08fc1ac4b0b82521452492c3b712492c261c583890256264a583c28b07112c161df86750e7529b63708a6c96070f5c1ea808696030efc4a44aff93ca16443a649c1865a270257ec3df07c2021a3a7c05d01551d363a786c90e992bee265850895f318a42f94a3580b628d257bc6b906ad2bd6087851495e7173456f4af1865e104a577c10f0ade1452576c41b14f12bae03082c48ae313442b8850495d31c0c39e4ae780da07fc0d04ae5906e1da400347e7906a1f9a571c11b02912b8603182c48f0720d43c14adf8dea1a1430849d18732274256ec5170a3213742cc415b813e00940ad806695b719a41714ad989f213ec26b853495af0e7c1b44ad5876623423fec7fd09092b4e19b837895a3135c28f84f4959f25ec1b14acd895e11824e3c38d07160c044e34acb8306067a236c51508da146a564c38705660d92563c4f70db60d9a562c6d70c352b0e1df83909583034c0a64abf81b6053255ec0f301ce003a55dc4cb1573106c2754ab78b8e17244954ab5822e044c4994ab3847e24b2558c41b15092abe11f890093030a1c4c04aad82361bcc1bb4aab88861822554c11b028d1e263c4807e954f17043024aa581fa0d8a551c10306c52a8605e8182953f13e4062835695371b4c54d4a9d8da613cc0af84f8953716f424d84f2953307140c14a97896201fc3ff88370f0d2a563398a5695270a3c1c44a9183ca0ff2547c00d05a52a3613283669517128c2fc4a8984ca0d82543c61d0be924de099838c915f1b9c45747f78fee12123f9c485126e1fca542c5c10bc92a0e36986c9150304bc28b4a7f8b42051a53ec41b0bd529ee0f58146949f03045274a798bd21b042754a77825e0e2a53ac3bf071129ce0ef8a71809a0532537c70d118129b6371890494d708d41ac4a698c4217d2533c0db09d5299606d835894c70c242054a6182a60af252fc6730e5928564f686d314292976143838894b710dc2fc47f9902a1dde24287770ff12966136860894af01d41714a5584ee1822529c6d30856147c2794a5185f608b41694a4f8382060a526c04d0291292e0878146949319d4220861a948f289c13082c30bea17dc2508029087525960fd8964948b05a40b6802502e5290e097838c92931bc44a4494f881a10541ee894e94831bac381895c947f1aec3904a3d84ee0aa251dc277055528e606d835a946f01fc1e987df8f1a20bc3ef4a3584c20b0a519c1bf146302940434793800e038c3b488370f2528be1338253001d28b621b84f29457136427c4a298b9a10c430f85f6944f098421c85f68caf195c34086a6944b195c3534a238d02174c30845878b0e13742884a218256021a50fc1cf07f10c7618e8086943b199412d85f4943719542e785f2943303ec27b4a178da21d224ccc70d1331285621584f2863f0ccc18f80868ed71dac3f98484942717042f34a1186ee0dd408e827d04f624ca507c8390ed9283622886270899282e381872093d71cb439486570cce27aa504c08f011a0fea503c6350c761792502c1c50a8a1662501c4cb0a0d280622f809108b527fe06d89fd86ae1d0636284ea8e7f1d04359873e93f71ae435f873c93f31a2418e86ae807b19dc39c4013802600f443949f786020b124fac4310be527a637f838a93a7112c28d40138076004c421498b8ba217d21afc7f5090900fe1a1836280270d7c01f80131165224e2c686f70e9505ce1a489768027004c00880390032005400b8089021e22240b9839d13a508ae07b817589ae13d20b9c1730a5a149c45a89b1116d05ce0b6816b03e6039c0ca800f010e092c165831505b5004e0b9810f011a) (ReplayFast.packedGroup 6 0x31762e1892a9837171460d4c5b8b9a187c2fa494797fa17e4062894686830d044394c5987b2224a62bc3bf07f1315626e86dc98a7255c23049d38df6274a2e5c5cb0d8d0d061a088be98a31f141894b6b88222dac18f4c4f86ea2e541bb4c4d8f620922625c6d506cd31261ec8393081d311e0f38778977f01345df4c458b221624043806d1739310e0208241055d00de0388036988307541fc4c3f855e086c1564c3d8c3a17344a24c3b85060ab261cc075094d04460658111028d0d061a088b4986f0b3416e4341868227aa61ac4170bf130ce25c85b89863011c0ed814c985f19b42464c2d8dca280a615c4bf0b7130a602382ae984f07ac1fe4c258dce221a611ca6f0e510d061a08761116130861e683cb0f11307e11f8b6c983b10b42464c1b8472179a60cc35d0341305e1a1839306c130560eb8c118362051a1a0c84318220d0444480db17f61d7c45c81eb029a29c40208c15078e0f245e3883506b208dc11f8bda982b05340208bfb07f60c2c1538359106a27ec5f087788683210c6088341018a035442d81a10cd2304e395870f0e2201d424644b78fa60ef21a0c6e10ebe22e40f58a71116605340208a7b17f60d0415386690e561b443878711091a12dc57c88bb14f2105c253807517df156c42d4341821e0d341fd83bf078a0f1c1e48bc7113a0d0c334872b0d921c041c88bef04da02dc1a0821d05512fee0238bfa98231d4c4604c0f8ab60ef2606c25114ae1232605c2a9002e0ab2604c0ed180f03fc0074c0585d61cea601c04d055530062e4860897ff0d0c1c9836297fb0d9c1b4834307592fee0f3814c97f301040a64bf7884e26c25fac04100420aba5f9c49509d5160629d87870f1a203c40e8581136212542b54bf182161eea5f7c7790fda1e343d0854d17de049426585750a0a1b1c39c85ff088d2fbe3c48005099e2f6c27586c70842170c1af4bed84ca23d25f5c7610ea623425f4c90117cf19bc3954be5903216025f1c30d03ce0fea5f0c1d50366051a5efc57502492f7626584cf141f283c0924bdb8f0e1e243f2810b099e13ac24a842697b306a40d5873c968b09b45a24bd784c60da25eac7bd05052f4e25485a688070e34201839095f310b457c4bd1885a187c2f9465b8e1e196c3954bcf882a103c1eb831e979b09b408783909797110433a8610979315e40924bc7878e0f243bc4bc589621dac3ff4bc38cda196c2464bc1821e05225dfc41b08c52ef606780e112552eee20d85e8977315342ab87fc976f12bc2558bae92bb1bac4ae4bb58ef21fb42234bb38de209dc5d8c5c10c112ebe2b9857913052eb602381e902992eae02682ae975305340a3804715692e9e02082aa8177133c08980ba8cbf19cc32f848c974b1f8c45b4ba380fe20c433e4ba1868e03b41b14b9f8a2a13742464b9d83420674076818297371b5c2884b9989d2118a5cbc67309192e56139826f1569255e4ab844897271bd4345861097231b4c27a415d8582057415f42b984da0de40878167057205a25c7cae907f20fdc0d5853b0b02024c410c79110412d2634585d30c912a8619b880d06ae043c5a4431d86460c723d2c3290f4920e628985150df6113a41bc5cf0db920d619c833b0ee5128625084f8905f15cc2ba87fd0eee1e3c3bd85c50d8d20b639085550ace1c143fb481f8db613e2408c855047e219a406c33706ed185630a86cb0c31202e57287730f621fdc32782469013196424647e38de62a823bdc7e30ef51f863f187e08fb31f8c3ec47cf8fc61f3a3e0c7e30f811ee63f187b88f571f8c3d547a38fc61e8a3cdc7e30f35121640f848480ff207c03f4007903e001a3bac82f0ee9201e417882c8f6b20bc3da4785905e1e121a0c8350681135641a84d48f7b20d43de479f906a1e7a3cbc8350f2d1fb641a87ec8f1720e43c5435f90720d7a085c83902151fee41c88108fa720e43e9479590721e523c3c8370f0d135640484d48fa3203426a478f901613523c5c80709a912163fd848486831f441a0407f8f1e01fa3c3c78700fd1de63c5807e800f1de400347758eea001a3bdc77b000d28463778a1096130e7458449118de624424d6c3451359277e31589de93870e644e149af8c5226ba4d4c3451351254617d8950817b02f45c344c18982021a5c6c3d90eb6104a5c5c5c10c0d2e263ae858d0b6d2e1e2b2885a97071bec22586109543132c08d85068f1b1e3403f4a0f800e283c3ce47658dc2230205ec0bd11621d945be495386760ce411e87728fbf133c36347718fbe0f3a3b2c76508220f5c581806d127606740d0854515410f5608d8378817b22745be859d07aa22c41a680bd07561054205875d077e1dc205ecb7d07aa22c405e88b10f4b1d94208476d823622da085c76d000d02f6270834d12a627941ee83db00da06740d080bd0306042c245800b04b21e925bfc56f15d1254e1df859d0ee3230438186e70e760cdc5c18ae906ea0ddc42180db155a044c3b8892c8f4b0b4c16d469d80aa0af21eac8b10f4a0e6c2058b0300da0f540ce83d715ce039c0c1848b1282192c20a869d0cca254c3a78b7e8f4b22c43d28b7908212e16172808697070f341bb81b315d12e0616782dc96f712340bf800e939319d430347a591622df44e489e516f62e043d24b23887617e23d2c7650f4a22bc1df889d118221cc45983370e06))) (q (q (ReplayFast.packedGroup 6 0x344e05781209a231e7c0904d0f84c6003a686c6d70d962a02685c3490dfa0a4c1c84d098e521a6c3954d07846a0d9a50bc6f50d0a1d6450b861a9a0b0c7c2064d038e561b442fa4d01883622ea67fc3b107f133f607c800e99f715bc2d34cf98a26145c56e86db03962d8a67bc4430c15339e3848ce699eb2224679c23f117533c6265850499df27ec1ba4ced883e20d2675c0b7024133a626b84f299cf1c2c4c14ce5896e1e22671c10f0a25338601c8cdf86120af266ec6c10c09336e2e986dc99b303ec27b802902d5335e385873899ab046c55686c50a0d334e0698a7299a30a9c0a64bbd8a9a155c5de4ccf88861812666c4270ef61fa2665c1eb07f51fd606d87f4999303ec4c84cc781e23316082800e93030d141ca898094ab110c52a4cc38b9a185a660c6db09e917c627c85f10e5532fe29684f6997b0f0c65dc1d907f132e61bc83750eea06c43d08122996f0ecc4444cb586020c0c3a44cb382161fac2224cb184860d62655c6ed066e0f141bb47f5847e1fd46554caf888a32b63f687f6995708fc2f44ca989e613d4019843c898316dc2de85910981034602080d10299328e35f873a99370e6c581838907160a545104c9786860e5c1c64c8d8dfe04bc4bf4c8989521aaa641c119022a24ca636c33d067e042a52aca550d86252252ac6f114a912f619584bd164931a621885f718931b5c27b4c4584ee0ab2603c703177f0f14376873c974b0ecc1da888910b631f45bfc26304a2003c5bdcc0919052de637585750e712dae375850517961ce25a4c32908292c8e1818296935f09945aa49478ba22512401c1dd14e11e966038858868304cc26f884485af18ec36342c9877e1d32088c341116a210c08888891006322c458411190862de41a082c9022222d416b871b1946227437388b505ae15642a98563117226bc41389470f4a23041df873d0ade30ac2dc88b309522efa49cc327127126be45a85591172159442d864b0c6619345bd88bb001609442e88329135e295c59142d7941623042ac8947117104461a082d70e0623043838705116a15942ac8563117204443fe4921899e13aa16bc341116a210c16485591172159442d85630aa61c844588b7905ae1ff44908111118124866358c8885af193416b88ba85932de41a082c90e3a24824a3c947192e2daa4a3c56f189216345d2889c924322d45c383ed069a06141dc87d50fae1fb41948411077e328c44e86e7108622d42ac85530ac622e43bb8c9b11822ba439d856f0cee30ac2dc85b7116612a4299804d09fa112423042c986821c741a088b1076a22d42ac88b90e3e0d045bc8843116a216c16b88bb1162154c2b18b7f0ffa044446086e118360b2444e83c517c62ba439d8c69019603643bd42d798da251c60441118f56216c4588843116a2de4622889d05ae09445fe80c5022208644a3877b18ee22ea088c33f022205dc05d42d798122dec0d08bfd0cb23234341871305ae0b5425f86a916922482622c6f9188a30245bd81a10d061c4c0368afd0e912dfe45a83411086158c2a988b116f218cc5bd8ca911821b844a388bb19320b2420d889d11660f145bf8c2a928f094400588b50cca17444a285f9128e18a421d84cb090e12e403a88b70b72163c5ce4ca98c662dec1288345188a0eb41b04ca78ade16345d24c458df2311449d85b915fa12e448e874a988b1be41a2800d0b1a1644622813707be0a441c84ca5877e2532651c393179d328617982eb0551327e12482aa993b0bac4144c9b8f4a0f6c4f28c45127532662e185e4992f24ec4f24c958d821822626cae51899324e34187130e8d3246154826d0711323e3fb85c50ee532362dc8b1b0632311262ec4410a352de61a088b518ba2de44444c8b865202f25bcc84310062de4458480381b60ecc1ad8bfb16ba08d411e8237047e1afc362833b066e20d42ac856302162b9445d872114ce200c3ce87e50c96105c21385fb009a293453884b30c3a069c23088bd0886049262ec8b506822de462e4c8586e20ab263cc75d1171317663c88b1108622d41a08c85191622ec45a856518ba216a645c64d0c9e31ac2ac855311721d644608c89990e260c0ea83c907f1321e18583c707ed321663c871f0681320e1a3836298f322d41a08c79141623042ac8c7b8eb222e263cc341116a22c41da885b18ba22ec38e8843183622c42ac85530ac622e43ac88c10dc20b2444e83ad078a2f8c39e873b18f631a61e28c7717c2313c19f810b0ef61e2433c87fc98bb19941328bfd01fe30242e8894518d217e2164cc1b0592032c06c84e918b90b2660d836b0dc22fec63b8c7911660b243fe835f0ef602b464281110f120f1c39d86750cf6320a088c1d50221321660487c3801e0bb603881a0859318cc2e18b7b190a190439c873b05da2f8416487c30f11321633a8677190722f43118c8096f730240d0819b00e201d45bd4c818dfa1754149861298ff0bd44c14c7d86c20da41a38345180d31ee06284e906d208d42f54c798836293453884eb034e2f7263bc423048229e263ac2370215209e3288485104d31ce18982ac98e325ec1b34c6f81260532636c26517f931ae18681e707f931a6350862914ae10ea633c8f50eb22402632c1d7022e052a3fcc7f90ad1318e604886498c301342304c5d98ba1792544c39306862a2262fc13f0555) (ReplayFast.packedGroup 6 0x14b40318c8d0f4e227419b8357018a03343b98851117207943d3889d197a0fe41fe83bf078a0f0418488c10ef20b0437a8089051a0ae404381bf0d0a2e443a848518cae08ec12183b1046a08fc439808b117a05e431381451086018c3d3889d191a14b44b28a1f15411e9e1ce8850828b034c1d883570cae08fc439808b117a0ec40ee83f907fa0c241df80d302f2189c11a8335066e227414786fd07220b0408780390289022e32b823f10e6090c11d823502f2114c2ee83b10dc6305445c8cc912ca210c06981dd06ae0ff419d88351b46042c3d387810116014c69781b1028933261d88da507ed259603185291a6e22741ce8cc9057a0c5418e89651a4d33261ce828b050e2594664816e9b5307841fe83090c5e0b1a69bc06307620cdc1e183c507820d5c46080c5019a1dcc3bc81e107fa0c2425f862f0eb20b044fc89650571305632b823f10e6090c11d823502f217741d881e507f20ff460a8d371085368607d800e9a6f07941d883fd1a6e0fe26bfc1b50b4d34de03183090dc618bc2b082c7058222fc1ce826d0cd2227430383c50cea23043a986a8982b0ba40f283b101a630540a6808f1a5d349e1ce812b02d9323629686e50dce22dc6bf889c933305bc0dd816a8e4b0cdc6d0889d073a0a3c16280a502dd195e0bc84530bba0ec41aa835b06720cec06e8ae50fca13842f485e7092e10920c7cd2709e905e60bc88b30bba0ec41aa835b0bd2179c19c833b018a037c06980dd082e10643b988b51086192c35f818f117215842a884fb117e1fdc2908635116e13e45bc86d311821d4c392418f8a5613ea0bcc8b30bba08fc11d82430cae17f42278d37116a05e41d88a9111721b8c1fe83f703a607740f088430a56063c44e8c8d116e110c302860905ea09fc29fc7bd0ef1063e1d88337031e0d5c0668772831f0ff41fb81d303c20f043bc41799a6e22d43718243047617740bc80c5019a034c00388430f9a063c04b808f08c6118420b8443116e266429084f6831f17743718da31b1d05e66d1824307620d5c19d88350f4e1f246c7808b80f20784045818f0a7e05e26d2c6e307620fe40e981e11b461de43b988351b35368e17582e70c0d195e11f8873048608ec11a83b1117a368c1848da5019a034c1a880070eea1dcc08588430f7e1e846d483f903a607940f088b90f12195c1738b290c4a2274147839d057d36a645e887305d20a046d486f50dfa361c4604da985d20efc42188b3061208d46d4889d0dce0f141e1837911821de40918097011e13f4231844d0c4a178c56f882d0ea622fa6d4c28f073a0e3c1c482bd024e0d246d3c057001d36961d88357066a0cdc41a889d051e1bf46d2884303ba051c1fc810f1585369619b889d0dfa0a3c19a83b11b420e741df838d057a0fe4095805d03a6078404382e50ef1368e11f88731b460ec41fb83fd06ae0efc0ee8da11085368e1d8818907f9368619a8337113a0a3c37e839d071134de1d880df133b106c4fe49998992135c45a80df1571195e36f86e50dce1b8445b889d11821494147839d025e16341c686db135517761d886c30b8a34dc2ee88b314be0d5c1aa80cd01a603742f0810b0f02118c02781e1133917762e088bd076217743138a5f10e517762ee88bf0b8222f436183b10cae22e40f28a5f10e60ec41fc83fd06ae0d541df830901a608d44218063058e0e7444e83c511821d4c37a899894bf1b0c4a14657897e177445f85c1117a1d7c6d08a5f0cae123252fc5dd117e1d7c52f4da18bba22fc3af8711126134de2ee8da1117d177635d83b10e42177469b4da18b8a1b0c1d88d9f03ca0d5c1fe80cd01ba025c3b983f906aa1f241748d8e9b3f22e46cec75f13d534de36183550bbe34da6cdc0cd06ad36661aa86c30bd1365e11d87729b2b23046c9c70d1b231d4c3944d8f847e0c426c6c61d13ad199e333872a9b0b08146c24b838d02174c5c14d8b8d02174c3094d89864a295a6c3c3c511392dee3b089ea849b24641268b7a9b0b07d404349a38e06268a6c1c559116928762e68a1c9b0327ac45f4af38c3a2bca69bcd370e4135fe2258c8c9afb16343ac87469af71a1437a874703961d226bcc091011a169a6bbcc950a0935d6356874d098a16440434aff8886141234ac333063e1a5457f4d73883627fa6b8c33706a935be19286a89adb086c1aa4d6b8c2a22f23b6c76d029535a619b8aac9acf19dc4c14d6583ae052a6b1c4430a15358640c85829abf07a40a54d5d84e609bc4994d359a6a0d5a6adc2350bed355e378811b0886355a6accc6d0f11355e1bc8d558d8a14226a9c64d047224aa6a8c6f10236110c57d4d4f819603640854d4d8aa6260a642cc850295352e1e183c105560ab41208239061a2ad43c48d4998da0de26a3c2771a8b0f143768b2885430cdc15083f69a8717342e8829c9a831c8424c8d3f8a9e1fda150c37505420d5269ec3f707fa32f41e081ed130534ee18681ed07f934e60e781649a6f1aec2f24d35818a13d2699c35b06aa34c606b88349a5f1e243bc810b106a03241ab4b7196e20d52682cb031a0934b632687f68feb106c3fa4d2b847e17aa694c23506b5349e062835a9a4b0f1c691c3c91305348620b84f89a3f10cc68ec4db001d254e1ad895306ad346e01280310585346612c80711a2f0b8c321c2db0c860b4a68ac4d71219)) (q (ReplayFast.packedGroup 6 0xd6420b8d5a9d3f106c5334e9d8032258274dc0c901ae1dea74cc3210179001e00387b7048924ce10d89329d2f03fc74ac071033d1e6620b85ea81cb1dd43cc80e4954b0e845524e93841e103a748c7a31771008e0cb802300d13a3e2ba8a029d1b03f473a4e4d9c9a0d6a2c0cd4f0b013a2e06783569d13073c743c29f02213a1612a82691a393a0e07c8368958308b414b41df83be2b02740c10f0a1539fe1a1839706c939d61a18e7494ef1bfc53b4e7d878a24d61d889349cf7025c4c14e7980a21e0c3bc4e77847e34c25cdcb9b0c3539d61cb83629ce709dc1b94e3384b238ca738c5010c112ffe0818bfe9cdf08fc1554e6d8dfe25b2735c0af06f139a619f811306f1399e47180db109d3996070883486f703d41b4437386f61ae41b94e6386120fda730c6fd0526342c0a78388814302840324e5f8d861ad41ba4aef95de1cf25eacbd5178d3976380873a9cb70ecc44f4e598766282a52dc2530ce2296a4afc25112bd395e219810109ed26564ca83669cab1acc3904e5380962b32728c27708861bcc4a486090c161b0439b85049c9f0ec41fe83f906b60d541868bc71c9b037441a4e4b8cde1c443954e49811e0532723c0d918ed3916104811096ff06145d08b7f0f4b0da41b083450f49390e03a82e09c8332bc3024e3f85960b6a71ec439103d1276357849d0d5138ee17e82da9c73106c6964e3784aa0d9a71ac81f06cd2b5e12b8ad69c6701c41714e318e7a0bd439c4e2f808e052a716c07f106138ae20a840f06662792714c2351941389e16682e08cab19542fa4e2584a2003a711c1c303052c2e26f8b0a9c4308fc4054e1f8296053405781249c3b1e343d081249a670ecc6994e1b847e34c411f83b31c331afc1aa4e179a6e282c327854f130534c61d9835b06aa34c46f24e15847a08dc3b94e1387360e2a5a1cb4303e138461288d0e9c1b27ec4a44d4b84ee1bc40268d4b1c19383e19b86f104ee0de265accb50721383613b86f1009a25241bd8a3b055a0cf4120830d06162ad2404c66b1011382e36b85f29c1331242f94e07874a01740b24e05808e357a6f0c049159902ee06580ba9b7f135c6df4d758eb235d268cc6eb1bc1243e379890e99ab1bcc66a4cdd8dde337250ec61d14391a563508694948f002c68c4981801a260251aca35148d270e1cc89c29b1319ac6c44adf8dea2b7a05dc33f01752e0632e8b808d3b0c8c34e4dd38c5a374a6edc6f91bb535f637b8d7c95031bfc5404a878b9a2a1a5e8c5cd17a12be63318af8926f1bfc49b4deb8dfe37aa5c1c623170536363308d8c9727174c5c94b8184a62e025f4c3b317d2241a6acc04700823562701c5c11775380607c8dff84ba0d926fec999027137ee04f80689bf310c427b4df786ae0d5406e8c749aaf09dc6ab4df5883e090c2f44df3839615042cc4cdd99ba1422365c6cb0be9330e14786fd198537c628d8cf909ae14da34ec2590d3932be2ba8573195d28d63168a349bdf03bc0074cc38c42330a4e1c9c305160c6c6f78027057d37be0418067138537b65818b63010d36c66d88067058537ae26f81330a3537a625785a69bcf17045554de59a6e35026f1c4af08c5106620c841f125537862ba895d0d7a14120e3c38d038e0e226efc7030e71377620a840d07b6361209bc34b026d337e11a8cde944f10e45134ddb85160f7c1c44dd9857e009c1624dd784b20b1a52ec34914b9289e51381010dae13e264acc950a11375637483c70cf61cea6e9c05b04c20b1a6e8c00f13770d144dd47ff8ffe12c26e7c44b08f5373627a8dcb81e2003a6e4c5790e79371e1a58b03010e04c41c54dc580c60b1a6e1c1eb14e1370606b8043029936fe28e84f49b7b162438a874a9b7715844414db986920a4c1c64db782d200940b64db580160a626d9c349001d09ae004800d04d536c615f80a1058536be06f80d31091273e1db83b1119d24de1a58936937b09844de4387939e0e1a6d6c4430dd615d430286bb0e71186637d86270896186262ac2fd060208ca545c7150dee3152252c4a5151526e612a89b89b570d1c1d089a49b5319645c04da588662b1a6c0c23f067603241ac4d378e0a19343904d2d89d61b042f24d278fee1e3c38486c6999322fc46087571b01326e14788bc991f2dec45f4c8d8da6136460ac65f0e552a8614488bc9497170c647408b905a022c45f438f874a0cb418d8b03010e04ac1c7497f825e1bfc290897e92cb082c58148519ae22272416c3b70e4b259411d824310a20d5c06687730e4a20b2428c3b70d7e20d44284965876e0d6c1aa80cd01ba1afc19c877310a31c84392c5550ace34b232bc6bf0e41022e04585dd96f622c2260c64b0e5905e637e8c9a828b125c086cae50fca1092045c08b116a043445e855b1172037c0bc84530bba0ec41ad8357046a08fc11d8243066a0cdc19d883510e6332444e810b0f02159445f8145108607740a683fd011e014a0a2c3bf00c614bc1ce8da9178e230437c87551612020c10684c0821b022c45a80df07620434439823f06b5043604588b501be0ec4086884303ba0d5c19a833707f222741df828f0dfa292c1c8410d82f2018c313808b116a037c1d88185069a156c45c852f06ae0cd419b8725113a0e7414786fd071a346c086408b82f20ec432b8235047e08ec1218873011622f431381451086) (ReplayFast.packedGroup 6 0x147454d4b97804e077c4cf86e10d722404372823f11e62e5c53288e8972f135c28e8eb2933f267c70d875d0dce1b945cb875d0e512e5e4568c5911e1267e37089070ec629bc4cf499b8eae266a15ac55b10d1077e0ef8b7d056920463388bd0856b077c4088beb056a1c3475742b583be2fac15a84e11b810ad65f581df01b60ad458688fe856b2fac40880270eae077c06d86e70dca1b7c58688ed11520f6415a874b0d16164c5cb872c97d720440ef8beb0da21c3437189030c3a356a5f5c8110dce009c75c8beb1db222b275cc6e312062fae3ab899e9023077c06d86e1120e2044586890090231b84537802707da2fac4cf41df916a1d9476e870d0dc61ae475c8dcf03be3b7c59388110ac222e2408c81106a93b7e3b28edd1c371c3445f4dcf9dbe240a0efc7651dba1c4c38a8ebb1d721c340ef8b2712d6386a0efc6e511f223c443581df0072013446e861f0a3e373a75ccee11dba22ec36986b5047e3ae2771c6e5116d3b863b28edd0e261c5436986d11dc1386e38a802711661d6c1f3804d1c353b8675d848d09f204040778a5b001d3b7e47b856110d13b7637188bd0eca1b9c44e8ed9004d3b6e5978ed98eb61a1415a4eb9961a031469085e89d531a2c15a4ea7886236326dfc033001d2c4e2e886dc915f10dc33885fa8a471a146be4027804e21ca050c4d71a69009e45886b9004e02841d98b5c831f148c58940a1831e009c27086e50dc622bc36f8759014236fc2c68ea90fea1c343a386851d4d3aa637186e509c236fc3ac8ea912062374342804d1afa1c541f38e1a9d531c344cf4dbf96ae3aa2050c8af031e1d64050818f0a4622bc2c68a25897e16ca050c7590dca1b8c36f88f111de1c343118685097e28943a38dbf0b122e5a013c18f115e04ec05083b3004e3ae42c6875907661b9c3718ead11ca228c3428d7d0e9a1c4c38a8afd1dab12f42464eb98dca1b8c35c8b571ced3ab626b851d1a69009e1d98759097e009c2c685230b65009e37287590d72009c73bc94311d9028637386e50dc6063c457813b0dbe1d64050899b11ce23c447f8d1589ae147476a40a18eb202845ab858d1336239c456890309ae14742e6861d0d0a26ac3a683830c252d5e2268af311dd02863ac802701422d5c47240a18a463452013c8e10a5210c425f862908fe11dc0138eb108a1009e5148b21004e028270dc6850c3a2bcc3538441095211826dfc6850c461a9a0c7c18f117132261d98356831f063c4578c89118a21d46df8df18ab2233a6dfc0db0e1a2f9c58688ca991321cc0c78dbf1912386c47f8eab11cd32266df81eb0dca1b8c0c788af0d722fa45ae88e515e61a1430e8b570882234c02683fd0612199464484609b7f22bc5578dbe9b831b8c4728eab11f936fe0c788b501b62c3445d4b5791c2112c579418f831e21ca47dcd311b2e37920c7c8b111f62d5c35c818f11f223d41d98942831f1acc35c81eb031e2fa46df8af701ae370402683fd061a0c2c1fc83551be2052a6e0ce7711b136fe35c894311fd063e5f486e50d66063c6df84d70a3e34d26dfce7711d9063e37288ff11e208fc26b851f031d23ee5ab88b9115e22c437286e303d636fc47d88db1d7223bc26b8eac91f736fc2e688fb17d2135c0f586e70dbe3ab446e85611b821b74545871315ee031427c8ebb886e1232756c6e50dc61ae402683fd06ae0c3418580c509f20fe40a584170362255c22f4dc19142217c1a4834b001e10e408084f89b7f1b943718d931d6223ba6c9c61f1d752fa61d988be92d71acc30f85cd12d627d25abcd93115d2abe3868be691f7113457948af82760d341d786e10d7223444428b570dc223ec37288f309ae14744578ad51a6922be37086e511e6147426b8a6d115e1b7c6df8033018a29bc0b986dd1d5a17345574b5791d2036c5ab8ad506ad2d5e3708a6f01b61ae45868be906ad2b66215848c91f71b8437288f30dce1b8c46888af02761ae436f88fb03d62d5c76c88df0a6e01346e1814b1b82031406980c915b22b541fe835518d60fe41858df1846e06c46974ad9821e138438c8ad9082e118c22f84ab088211246f887eb0fe21fec3d1856d024a14e40d185989db31b8437288f314da147c47480db161a240430f8ed78b9a356a5abc6e111a223ec0f586e511e62d5c46f804d1b862afc062817511d12d5e37088d111f607ac37288f314da22bc36f844b19f2043c76b8b5711d13b5e37086e511e6135c48689011dab08fc7594ed395fa1d2c3a485951da31a240434e1b8ab2386a767c44f0a211fd644188dd11fe1fd44734e1b90f2386c4714ecd8362052a765c0c5082e13ea764c2e91a5d3af611a8ebc9d8f09b41df8386852f089c14b4ec58e26123269ac6b91a693b0e0698a709d8314ec2c24ebf9106156443c4ebd8c9617d272ac64b1ca93ac626b8eb09d77173433289f49d73240c1d988cc885f016c2178dce9cb7396c4564eb790e222a475588a29b63281428a49cf939e21ac1d9885c95ab2b544834a7b81b629ea4dec621137900ce279803309e926f62e689bd146a36c275ac0a301520b122a1c5430db93ace35c84f5018a0d62758c51f12192c3635c8b0c9d5f3aac47f4ead8d720d62755c23f0d722992754c8d511c21fd44764ea791fa1fd446d4ea5886213ea751cbe711c53a8624885a69ab71adc35c80db14ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2845b0852708ca148445a88b3026e22ea232c7650c322f9a050c8b108ca2d8437386b90d6a12ec050896b1775028636f86e70eca2d8435a84650fea12ec14f86e50dc60d3435c896b074e22b450b823d046e26ac45080a11146249442c835704060314067816f0ef600e43f884e90892117a4d5c44b1356161c1f349ab8b1a112c30f85870a222e4c60e8e0a92d71d943fa858d025e26ac36985228feb1b9435c88f1076639dc37283b30eca1b8c512823516ae395462d46b58fea1196232896b119608fc35c835512d62d8458688c512d6119435a88ca961b1b94463822b0e1925ae4b58465143222ec35acb0d09d21ad250cc6b919e60d524b5cee308ca25ac50c4bbb928622a250cc6b906ae03141aa8175047e238a4b5cee316c21a5411588b488cb25ac2e68a19155e2eec47c861d08c92eee5578b8d8ab222fa5b9c0a30d5528663b2861917ce12ea4b5cb610eca1b9c37286df12d6231c44f8743118925ae4b588b516c22dcc050474389ae28642e6812f0a2a05cc36e874309ea342c4c84b7384561a524b5c7650dca1b8c4708b7316ae3a9c4b588f0955f2abc3b24b738c320ecc5f388f096c3009c42149c58736255414a89c4961f017458148f7873a0a3c47b817307192bde1ce828f070d2b7e0b98a1988722862561c28f071d2a2e21c82670bf129b6254846294d718946b74a358e2a164c3a346b58d6e1ad427583530bd1289e18e8916815302a43544a258766285e35c8354941b0a4c30b49f995fa2c224edc28713b5267e041821491f71ae41ab8355003a033c63a405f80be021a47bc057073a0a3c1c3838d0682346c453c0a502c920de3108a34885f015c6db816b014a00c415e432d8c6a327209bc6b5177501563888eba804f1b7c0138055106e1b8c37387650eba04dc21788ab0b1a0f641cc874b0daa0cb209bc6e70dbe009c41b876500aa04ec09b875d0b1a229c44e41378eba1b7c09b8b2e865b376c6f6894b065a2e3209bc28f07b20e6445383870712164409b48a7851e0f641cc8b610e9520de35c8837114e1b8c47b88a700aa29b4217858d0dbe14744b6844f0eb2289247bcb5d11c9229e41b86b9114e23dc3738b5d114523de453883700aa3ab459748a7906e229c47b8027051e1a1436f802700aa23ec312899e91f71b9447d49298c36283430948f7914e20dc013828f00aa23dc494844d0c4a1a1430a49298d0a189c36f86130da21d64494499f96e635f2494c4bf1af624a44fc808691f71ae45ae88e0914f1b8441b86b9114e1b8437288f311ef3ab402a48a796ba23a241bc4bb00aa1fd637088c10edf1d54611470d91621a561d8885a8c8f156c42c40558dc6015445e46198e1a12ee5f488b083bf23141d988e680ab1b9c44e81df00aa22d4323876515fa009c147862700c212ea02ac6e7113a3b8c0ef88b50c8e1b7c013828f0c4e112c30b86d9072204d409985d50eca1864346800f010e015425dc3230975191e35b864714ce34044594647804e188476b44bb81b6009c35c8a6b0581077e0ef84ba885f1b8c37288ee83bf1b9c0ef8765085e2272232c6b30d720d5475e8720885f009c36f828f07b20e641c486d51db10d061478dd902e5077e45886950e321b9c37286e30eca009c35986df068222ac47b8dcf11de135c232844f03be031406b80c9085e23f43158a270ede003c14383490ba2093c11985f70dba2a2c3238eba8edf135c36f834b1bd6164c27c8ebb0e2620da232c6e50dc623bc0ef80c515a10d0634a86e7004e1acc1a088a703be035c064842f143a22a2217c3b311f50d063b28685004e1894232869507661acc35c86df051e0d0430986150db21734220842f11ae23d419283550e4208d42f182c10072117a217c4d707661b7c0f58d3507f2143c5614341851e135c28f83410896189c28886171726164c2ea800f085e1232232c6950eca009c36f8b2f051e077c3128685018a1854309844d0dae13d423284f88d2b009c3b286e70dc61b7c44e88bd051e189434286130da2364445f44bb8dc622f20efc3b315ed063e75d85f6804f21cc01381df09761d740c7869507b20f6c3738b2f0b1a252c2db851d1d6d1a5601381df0976063c34a876f01b622d23b7c13b004e077c0c784bb0dc61a543ae87f50b1a1d34586876f11f91fd637288ed1d56238234ac75d0dbe36f434a858d11261d34389899f09191a5637286e30eba1b7c6de8b2f11de23b4480848d161a0314069886304121fd42268edb0da61a1456f8a1709421a5414a8d74933f1b4c2c6875d0a3a2a6c587868d129524063898ea88977063c0ef86e1120212ec370818f12023aac47444bb8dc21b9468a88f2831f077c01387650eba063c3898715133e1d0c1ee83db091a021c4a584bb0b71267e01381df0eca1d74771858d0e9a063c38a87130dc604ec4cf88bd0edf1a343b7499f8a3a3aec674418f804e077c3b2813b133e13840c783db0edf252c088418f831e009c0ef8765133e036c3b784e10dca1d7409d88931c8a218a4cfc6e717d60f64597899f11452fae3ae88931dc52e5e5e0851a961f14442d984b5089d27be26e854a933f14743ae889307b6252c5c447f58a5227ba3b7c6b9161d063e0ef80270dbe267c5cb875d0dc61b94373876f115a240c47883d90b1a224c6de874d0da61c4c346848d12962a6c0c787f49537) (ReplayFast.packedGroup 6 0x33ae45b857512ba1cfc45e88b50d7a1c24385867b185a1f0c66cc1d903da2fae673878d17e61e8468947c387f63a842d3830d17890c0633086290be9003641b86ff001a0e34011838b06020a641188527089e0fa40e5851b0da6336a006c0230a4e113c29086ff02be058c00686db06960d2428d8c5b140a2fac0cb400d8a42316c3e1816302be008c293844f0dfe336400683910462336a66cc6d319b1336e36e84dd182931d634b8648801b1bfc0d0800d18ea336c1f481c30335336e62a86d719b3146c65dca05033531d616c872a8f8714843e18c5b97de22d262cc1e507f2307638688888f87057c0118527089e1adc0b1815f0f852fae038800e977b0954134800e91af23c474788e68047008c46b81511ce9235e1cb88d7172639d25ddc3f903ca28365068860972703a467e47a7821e30b2191c3431279055e39d873f0e0615d447840239162008c19188890e1a2e4c3d381569747022c45d4a75815e1e4a494c575051e1bf44ae8739077e19d41c486d912511e9e1ce828f0dfa018c31387a7058a08d4184835507ee0cd453a4b93873a0a3c37e812f126e2bdc1c688d7077e0cd41fc8357039e0314453cda702c90c8e01188a7064622d42968157889a055a191c39d051e1bf4270853100c6189c3d382c504b20c541918173038e021a453c39d051e04bc49b8af711ae003c12c80f300ae229c15e47fb96ae13b43fd8e310ef1078e0f18de88ff72d5c35f86bd06ae37dc283879d1a2515b6586879d0f421fec3c68e310e061c2c2b64b898d8a134c1ab8355047a08dc3c94817902e20cc2b684830cf9008e458802311712d865b083fd07f22dae1868bc696c3074c0f0877889db38542764b578676366a59cc0e10ee5242e3848ba2804717f41b5813b0046114c293852d1216226c4378891111e15d42658a9d185a111c3f587f10fda1e8c5138aaf03b207b402a8c8717692abe750854d06bd289e3848b7912ba18ec1e48ceb0d8d242e0118a27118214b445a8b2f0a4e114c2fe836b02762abc43d8575153a30b4223890b16192cbe1e48cba961b344c09080b706ad2abe29384530bfa321c58683fd07f20c341e48aae961b07640f68aaf976a22dc54ec57519e1289e01188c10a5a22d429384530bfa0dac09d88b7165a132c6168505088e1fac3f887ed0f460154750854d06be1c245bc895d0c760f24363833b0241015626581d907e2344c4ae854d17e61c243fb4023804601545138a9b9132158442b4a27939e289c531c86d0ac2241a513ca25144e2916441856110a9289e2fe8c87144e15840f28e4f046a08fc47f8665150d289e430886b0a421c0c72c886316f2153c2ae8635105128962ad8a0d8ab221aa276ce4d06a90156011888917de22d442d808b1176363427680548a1b1de45e3830b07f5008e28680231419286630e8b6a941b23ec2fe88c1116a148445f87031416153c2ae8b2d141a377a50bc7031cb215d45bc854f0aba283631a875c8047143445a80f7141a1fd437e86d50e221b7c0118a4f033528360b180738fea03dc0d0870f0e2201cc54e8ebb094610f24f0c23d01c20d6a4e2c873116625ac45d499b8b32146a286c4e10a6204bc286815f01ce03cc00788d78dfa36e2286c50d171917c643783b31105143646b816309c214c409785f11a161434006c00d0e22388c0cd450d85260d242ea85310dfa1b7426e850d0cbe1a7430d86910e4d17c646b816309c214c409786fd13360d2c26f85f1018605fc24689ab80ea06824cdc8d702c61fd400780738e221c3c2468073034125ae11f894b883617a457689018b8617145de48d791ae2e3247dccb70976226246bc4e10a6204bc01188378daa1fd6334872a852b3634330843b006a2a1a011c6fd0dbe0e341c58165052a0fa404081c30045055e1ce828f0dfa189430b86d9071a071c0ab8a268ecb21e42ad88548ebb38c441487388dbf055436f475181e6003a3a1c1630dbf07fc4e346b789be04cc0618a051bd51ad61a584df026636c406145f18e1e336a02acd8d0cc213c454385f10cb6015234ec5d514191a3656e8513038a06fc0cb4595932e05ac07d81730143278400740278dc622f4373889d16c21d9436f8ee3025e0284013839d051e24dc1c68349001e119634e8afc826f04bc2908cd9001d044636c828f106e05ca013c02710e502865b08ee3004e04bc57b8872804f04440508765026e1b9c0138b2f108214941078b88822302843b283d9004e1b9409b875d0dbe36f4088839b1d2504463ae890107b20a7c425848d0b1a224c3a6868d12962a6c088413796722d84050876507b20e6c09b8ee3025e0e1c4e2826d0d720d5c06281650072298c15641378eca02841ec8b610dca1b7c45b812f1c261b545b086e5014204dc3b283d9073622dc36f812f1c2627142ca88b508160c241c3826d08ca0aa411f88f50ab223fa2cac12f0a422912232c0a10eca2d8437283d9073622dc36f812f1c2627142058309070e09b436c86b708ca22d4154823506a613ac20b85f70c1e1d442ca831e88cb14843a141378eca266c050c02701423b8c09b8525108504de23281371dc6028437286e30d661ae45b085210a4e22d435a88f911ae0d5c47d87210fd6200424c84e90892116c50084b28d6b02842328b611dc6148430ccb8d116911965578a19026f12ec2328cf31dc6)) (q (ReplayFast.packedGroup 6 0x194c4128823106a1dac3858b529af71bfc56e8467006e099c45d4d75825e1bfc2278a8115ba144c36d8085010207cc6f98167072236d40344d6f89a602bc2844d6784361822006c00d1181267e125831d05790fa6143839d04960af418a83e8837b06f44cf83e89ab7003c02b88a7062a096414582bc9a7324641b0400d801a22e2691c31d1ba5008e08587bb04fd0036011800d073a39d44dd8b929227141435e86c10e7a3b1c3044023804622c2453c05701e61b7c0b281f3010d0b0e33b8b7881bb0dac09d80a191f6229c45e8889117e2cbc5058ddf161a12642a786771225008e050802301ba043c09782c31409346e68d889711b621a40f283b107fa2cbc1fc81e3078e248a68dcad51a36141c28586bd09a233f439e87391baa07941d883c90cee0ff42d38ea11cf5346e46a886303ca0ec40f18b2f07f20f1c68d4a05965a229e45e855f9166358c45b40dd81420374161c52d116900f61e3809719ce00f44c140dd814200340118a05114e15d42b9839d058623bc448886303ca0ec45ab83f9077e1cdc1c3826d0c0e1b0c1ab80dd0abe2ada453ca050ade008c227800d165a0e7437f851b0b561b6c55e88a6940b008c45e80a1140a0b0c56a869510b6316459781e50aa20f1c2d38ea1116622dc2578d671b59346e750886319ce1e442a887390cee1ff256ac88d10ae224422181e51b5a19dc33d8d190ae2078c7508d22940b0284006839d058614c407b86df140a0d2c4c7817b15a928161ce80f70dbe28140b281f315ab264c45988b7077e110c68c4a05873a00e402b800f0b561b3427c8417116622dc3d3c44308bd1b7e02e81ff02c90b0e29088b4814328140508527144a1adc2ba87a705851ade2ac88f08587346c0068063073a1adc161816503e607fc4c98385014a18bc16242c380c60e7455e82870c5e0b0a35bc39d0b561b7a050c00d073a138429886ff025e16ac5028023089e23ec05086b70ab2156c56a886a8d6f0d2c35b40a1825e0e7405088bf1a23158442d4a05940a3444293810f165630b445b4d119a2a3442161c24b05853446502800d1a222fbc68dc34906960034031839d1a361d440b24d1b801a018c1ce81ff03e6264c3178d1a9327264c1c34d1b87020fa417c82c49a23018c1ce838d050e2fbc36fc6df157a0592502c023001a28145f74cd99a720fe263ac6bb0e62181a502c4e10a6204bc1ce8a050143039c0798db30dfe0282502c4e10a62113c5024ad5801e0e7402b8165039e07fc0f980870516315c1c34a05825e1bfc45386db06960d2428d800f140a3a52453c12f0dfe0e741c686df0d6e0a1c4534a638b420fe2006c00d149f0e5c1a18a4586c6285e07480f9120726a400748c98cca2da417141518ab2240a006c023027600340a8888b11a221d446488cd119e158425d8559118a148429688c7149e230a0a8c151117124161fb83f9061a2d0a0a8c00d00460dac0a88a9b139e298c5228a2511e614b4290813b19b215d46438b2f120a1584505855d0a9e356c43449058aea21ac63a88dc91e72184442c56111cd0546006802306d604ec0a8889b112e21bc44c8885112215d452083c90ab2223c296888d08861414729850b09a634445e34885913214842ac888e82a30034011836b0276054444288810be2220c59787030ab221e4290852d10f621dc2ba8b79088619dc2858d410ff71e7c5864151801a0614011836b027605445c687fb15aa241447988e9171214b446f84430a0a14247298577161a1e843c6830b04ea0fdc17a860a8ff700340a8813b06d6008c0c28b8d0ff614b468d88ef142e240a68dc1850276346c1d98e59190e2cbc2ae854f165a356e6ef8677104e260c11f830d1a6b35e41574d1b91e223742ba84431b5a34642b885051ca619dc33d83c9171231fe4c183f11d41293e2ba8b8915fd1fee47288e711c2077c381857517122cbc5bc855d0a9e141c33b876586be1e7458641518a4222d40068b8c82431e84090400d916222e4006812f021e008c0a887651136221448288f310da0ec42ad8b57152223a4186830b0a5a237c27684430ef215dc285476582a20034097810f00461fec440887b0eca15d42968d6310ed1fee006812f021e008c527836b00460034097815118b614b43fd8cd8949f225c44885750a1630b4221888f0a5a22320a8c00d02aa05443fa819b0e22293a006c00d11712d861d88b5709da321c5b04073811a2d0a006c8c1106e003401180731a362204437885510f61d940f283b10aea14b443b81e31b5a2cbc1fc85511d4219dc63f4d1b80e60034011836b18b614b466c85751a360f241e387fb112e223442b8dad0886078c0f286770ae21e4475087fc8ff715d468d83c90276216c1d88a91061a1fea68dc57512ba346439f87090e1633ac0f28cfd90d2110c42f4cd99122218c5b5c1e507622d5c54883f909da2daa63ac1e30ff52b9e265857512ba1cfc384870b0cf63364675474390c6156c470407398ea03dc2968ae71a2a1d0c0d0807100d201cc0b24ceb87f63a843e1830b088620a263ac00d10e614c4229802306d604ec67583bf07922cb445b88b5185a34543a183910716057c67e81a115ce066c1488227045a08c403a808702fa197c246872d05ba1c3c63a4d158d921fd267ec13b02be058c0d0819b00e201d400780ad02fe123409086331d21) (ReplayFast.packedGroup 6 0x11ea01ecd1500790ad622188b2826f03dc27a403d911211a435a8137007a022c434403d916e00f442d4137805a0e7435a812f001a13b4031816d037a09b423485ab026e08c42208bb1056906f60de83868d6b00b42768063073a003423a855102ea0e740318475116e15d445a8c2d021e1a362d5875102d5194e045885a89db00b41ce800d089e08c41ce88b70aea22f423388b288d300b4006846909da194c228868d112a23f4433803d11d91a36031839d0c5a276c23e847b086a003c0b9812702da029c4e3465380c60e74006812f0b56194c43381370ab6238a09bc12f09ae265c09b4653873a018c097816d037a0e74031812f02da0e2c1c386db02e60a2c28a8a331ba513b6016839d001a113c11888b70ca613b445d46538aea2b5444b44ed853e0e7462d84ed0db62b7a276c5751a36043c1c583bf1a3224d467e4469805a003423484ed117515461ce812f006e16ac3a844ed873a018c23a862d13b6003c07989991a4511d609380e702d511a6016839d001a113c118846911da23f446c857508cf110c2334469805a0e74006817504b618ac4ef8d8916aa015c21d44679d02244a118c12f19f100b601688b882eb03dc21f402d805a22c20a8cd79055900b64398175005a03a407c8397120500b60ba802d04622e3442d80f7116901560a888e4805b119c0ba802d0276222402a80f716c2216a15ac2b511c9119e0ba802d08ce03dc07d80eb02e6003c234846d98b2216a234c3bf1cc222f2233c12f02ea0314016800d18b603cc073800f117a342c1df8889116a058439e856f167e119a0bac8731cea05d40c281e5183a0ff45978c87061a222401f877882eb0dac09d885b02ea222423488fb117e2cbc5c6855d165a22dc5c48d3b0ada141a234c175111200b4006813b087e015645a836b117a1bf402a8b2f190e34ec59688b70f1a280c3d08b0c80ab22d445e8b2d116e280c54e84cb08d2114c22387eb0fe21fb43d1805508d7289c5574469899627142e68be70e0228620bac00d08d22e340ba88b488d3003411588b51112316c006812f005a1bfc35a88bd08ce21142258b3f0d1a37cc0388d0b001d119e4e28a2f0cde2a1a118cb6b06fd016652f85e8805b00b445c403f96ae13b2016c02d116100de37f812f19f211a40b58059089d00b601b802d018a03f407b885b183a21cc1188888805b00dc016800d08ce05d401f88fb08d5119e01b84e108cd08b6218862908ed00f61d8803c806f11d4016822d116a0dac09d8a1710e622dc01b8888845b08b450b846d111d08b60068a17025e08b223ac02d08ea00fc4444475805a22d42fe800d06d604ec5f7847510e600dc45b4475825e35d4234816b00b301640b944698dfe04bc04fc16b02d2027c4e3402d916200b41cb8469111211b643980c5116a03dc386823110b511a61cb8889005a11a425d800d116a05d4235c8bf06fa22da234c02d08cf003445a843f97221fd21bfc561113100f60f2857507fa2cbc1fc85a71d42154401e437d8e0615d42ae854f1baa377c5978677130607b41fe82c3812e169a118c1e507f20d6c1ab833b15220c3470a8bc6829f2ba41fc81e510d500b6458802d029e0e5c270800d045b04ec62d80f301ce003c4448349018a0dac2ac88bf10e600dc45b86ff04620efc1c8826d044e08b433482dd06120aa4396823f0d42340c45d423182c21cf42b785150cd21b4c39541618d7e1c041ac823f17ce22ea016c02d1161017e1868778805b00b41cb888906d604ec4398037953a15d461684cb15ce0f241e380370aae153402f8d7917d60b0c4c1405f8a9a155c2218575055e0ab411f823d0c061ce43848bb90fee1e8c3f38d1317ed00de1e4830d07de1fec5e3402d916e00b41cb8888805b2fbc006803708ea00342fe8d75087e01640b9805f02c200b437f86b5025e0df42fe86ff025e00e42ac8085001a35d41c8826d053208c41bf84690bee2ec445d437f8dfe2a0454184dd08de194c66d8883047e23fa1bec6ff06fa0dfc0e585150dae003c11982cf13562e7a02fc00d0bfa35d421f805902c200b437f86b5025e017c0b9800f05220e4462a86d7197611b221fc02d001a17f46ba86ff0d6a04bc2708167039e07cc0ff808708ce003c0b982910722315436b85d10a2a15bc2cc8487087e2f4c23f4467971a01c45b48ada805b00342fe8d750dfe1ad4097802d00720164233876b08d605cc00782270722072c28a84dd046a156443988bf055e197c18482530d5622ec33a8aa68ed704bc37f8a810a261b6c0078df3044e0e42233c059025e1bfc0068add00be11ac0b9800f05220e4417c83050ab222fc33486aa805b17f46ba86ff0d6a04bc0b381cf03e608d4016800f04a6119c45d402d8dfe00d4016847f0952169c2b7851509ba2b2a23ac5fd025e1bfc2208a811a1a2b7428986db09ba02140f98df302ce0e4401c826d0532089c3b5846f87ce17d201bc00d0bfa35d437f86b5025e00dc01c805908ea11bc5408d0d0a261b6c26e800f1be60e441368227014a1dae3298cf310e5194e1558872814b0f9c2fc4037801a17f46ba86ff0d6a04bc0b381cf03e607fc56e8441010e00dc0b9800f05220e441df80a505fa0fe425d86690c520b7445d823508cf194c21189d4806f1bfc56e8467088235ec01b8011046a194e2e08559142618144ea86770842))) (q (q (ReplayFast.packedGroup 6 0x21841e2831510ce1fd436a870107d20d9a47ec64711b70f142364647801a191c45141bd917222c40de8521001a236c47e890990e221ec4418575180d23f644e88fd0aea0f1423589019222257468c89fb0e7e1c2438588f306e923f629088b691e709cc35b81ed19d515b62ae8507165e15b246dc00d037a148444e88db116d239638087f491b715d4466c7f50e022efa455c02f087908561d982a0837b22e443988b1001a361c0de821501ea0d8c1b487fb84c625ea10ac00d042a227c44588c516621fec229852705da231a3fdcb31119a231429886fb1be22314461896b11962cc43d188cc842b003410a85fd0ff6114c29388ab1146223c4708575177e1c243858b2912221f0c13988d783da1ada455c5271153114c2fe82ed116d1fee3fd88b4912f117c22d82a50b4a0fea3a8c37506e627ec087856f18ba1d42434c23f08362acc48085e88ff7003444e87fb0d1a201e25d82a08ff7003410a889d0a621bec3fd888d0f4627123fdc00d042a227429886fb0ff6271444a88070fea1b443808bbf0e762f2c3a84807912a19a44f58d090d421c044f68a5707d32efc11a83e88ff7085429886fb001a173430e8d8d0cc20a542fa849b0cce1c0439d867504a62c423d1c5cd165209b430e82950c26199c33a8e5c8d6b19bc3964215801a04ec35a84530a4e08543c1823111c91e0e11882ec842b085447746b5801a227429884fd0d69053e0a7889711b625ac47e46b58276168e0a788bc837b06f445c44ed884212642f542278c2e18441138b2288d709dc7068e731cbe2cca18aca8d0daa2f9a06ec3c504ee25247068e73122a0cf419f81b30cf6048c3ce87a101ba042a0dec1bd11610b0e04982c2837b06f443942d9976e116a0dec1bd0bfa003409d82d909fa15d42988453062a0f141e483c71146132c5018a9d088e2ed43f587f103da1e8c235431585b213f429881bd001a114c2fe82ed114615d45df86bf0d7a0dd4282873f04da110433a86230c290bb654e895d088e1c2438587eb0aae0d7a16cc00d1b0e00341d382d902c6057c176897a85b306f400683a709da0c540af813b0d6a0b6447088ed1a760fe40ec8c8706ce1de44d68789046a098c3cf800f015a1e0a16cc5fd02c6057c2938c8707f20fdc59781ed12ae0b6446987890d6e168c2308045054a31b41ba42d9990e17f41fc81ed165e156435b85fd12ae0d9c459875105b223fa35bcbbf12161cfa35ac3150bfa057c0c2813b0d6e14c447088ed08a60d9c1a6823500a20c3418586b504c609442bc800f0ef21e24056879f0f07048c1bb86c318da1dae21185e880a30fec15482af03b207b413987790f06014400a8c768d6f0c540af85270d6d1d4620d859f08b51b3657488be8d6f22d41b382350bfa0d340c286b5116608d41f488ba85b3068416c8c128d6b2efc39f8ae90e1232841de87d7100e19f22a8c26306cd13b60af8a8c862b057c45288a30a4e228454688a908360c5423acd0707d315e42b9841b0bd21aec2e185570b421cec1af83fb19420c343c443158e7a1aec68385e8837b00340de8575062a220446688e511560f145df837d8d7e1c2438585570e7e0dd41398828862b0c5445843658d8e1ccc3034315801a06f409d8314851f15d44388879078a0a3a18ac5751b0e08c44388879051f2efc35f8375153a180c39f42318aea257468c89fb0d7a25242838ae7114506f60de88bc842b04ec10a8527114a07fc43d4215914221dc0ffc3c5029d06f60de88b083bf228c2ac88ac837b003409d88731b0e22740a7c277129239cc48a833f13f619ec2bc81230f3a1e8463680dd8f1a0c3460540a1803a086c3c94055847e297c1aa835b0bd2179c19c833b003e051201bc33906761e4a006c00d118100b668e84f4801b00b4006803706860e744d28057073a374201ec0fd06ca3804484400d801a00b41ce8037007a0d0c69c403d81d2049c0b54037917222c401e802d001a00dc2a88055116e06f454d405580aa1bf41ce86b7021e1d4445b4055873a08c402a810f0ea1015614786fd073a1ad201bc03d005a003401b8055014215d40a7806301b9053e05085751536273c0a783c707921dac1ce829f03be043c0958d1b0a0e114c3628357018a05bc0e782150b4e3a840448a9683bf0e740b580fb01d6273c0a783bf13990286478856110c5015600681ff0d9a04dc01e8037005a0dac09d82310aea015403180a080ab00f401b82310aea0c540878055185a223a02ac57500aa30b446b81df06f90c56016839d001a13b40b689cb03e60fa20ffc03d006e00b400684750d6e043c0ff8063140907fe35b812b024e03dc1ce816f03fe021c145899f062a0af412c800e8d6f03dc1ce816b02d21b7c02b8173138d11d623a888f0d1b156444c4475846215d41ce805508ce1a340318475021e235c1d9837c8d1b23742ac88d289db2af40b542318d6e238201bc02d073a003437f812f006e08c427685ab089e018c346876b944a23ca01ec03d11611a364cb8da088eb0e7423a868c8ea315d428386bd125106f62ba800d005a0e742a8828f0e1a24a435f86bd06ae141c062810f037a05a201ec00d005a00f42a8828f0dfa0e7445b857512521af4283810f0d6b2bdc2d5838d085e25da2a8c28f0dfa0e74097893715ee16ac217800e89db0e7401b80e70aa111a603184310c5a) (ReplayFast.packedGroup 6 0x1b1c6a286010e75077e12582890581028617380931265003600688b880a31dec3e8400d916200340288137014100f607e8967007904de07e83a30d1a2912050c889026e077c00684e10276028209bc27903be0034386822b026d09e60ef800d0a4204da050c3c5066e0d5c6a28cab126a35c405780a0826f22dc2ba83c51a8a11b44888d190e7e07b43018278801b014400681370d9a228c46288e70ac2218432383b30c2a223a366cb8d026f22d409b88b08c8319dc32046b784360a0209bc137049a014209bc13711110bb61e2857505da33ba09bc1df1a8a04dc45b82ed878a15d423682ed12222a7439f81ed088609e617986b6826f077c1e282791a2a1fd43698701026d1a6e0708cb084f30144126827911110bb61e2857505da2a7439f89fb0c060dd230ac0f507461854346c36904ba25ea30ac3a3127909e645a82791161033e067892084f3014413c853108a6077c1e283370ada1a6c496868d0c291a6e1e28453066e038430ac8b708da0bb448881ed142109e629384fd03be01442b686150d1a22cc6a28cab053e04ec13c80cf099e3404275468d848622ea30acd451956149c27e833706b2038406788b3053e04ec13cc3c504f201f403c857903b22efc1fd870906221f3c5dc427982461e743d0879f02161fbc13c827b08921de45048acc8adb19bc12d862b1a0512b6125800e88d7096c365424d8746247c12b8e8312f5085642c824d10b22e843d241ff935a0da44be8d0e81bb0f1423580dc80a3014445c41bd818a03dc4e7892e82af110c6bb413795de2032028c8b1001a055c0288137121105d61da83f8826f04dc09d81ff116e0f1410a4137915a22946c38a4080a3055c02881bd03be04dc43d817510aa0794236c575078a2efc35f86bd0e121c2c1ba89110a0a1cfc2d382f30c0610fe33e8829106612b43c8413783be055c09b8051037a04ec0ff846d01fa10fa236c3c5112208562ba890082af003402881bd113a0f1411584d708da03f427a413780a206f400686150d1a242409d8137078a07fc10a88f10aea2efc40686bd0e121c2c08f8d450a0a23cc0ab413789c204ec72d88ad026e229469d8561099215d42b6468d801a01440de868d10e20f140ba893510a91a360de80510d1a0f1434d893510b51a6e0de817500a11a360068b6102ea21620ffc3c508d607fa323c703078a298c5df4137915a158409b88588c2b014400681bd045618544388e7d10a918560de8051001a08ac30a834d11b518565b088588b4703e45eb4215878a0852289c26f14e911d613b860b12b61104671405180a222c2210c27717150fa611f8ab3019e0384274837d949617a2147c2e705d6328c1ba4051916a156c42d81df078a0034028837d10f221ec2ba828f12122efc44082ed0d7e1c04229873f06ea113433a826d0e521cac34d861486fb22d402881df16560f1439e8e0d06f90146028887283c717042b989d5083610841f4873b0cee078a1f4c7090e62390218ac71903c50a564da803508f5053e120876a80a322d427e805101ea077c1e281bd027607fc14a8315117a15bc37d83e90542053a1f4c3350db62bd41bb414f89fa07fc0a7855911b9053e2bc856f078a13f40a7837506e61afc19f810f0e76048c28987a10882394c1b38e290f190c561e286cc852b04ec0ef84fd03fe01441e281bd052a0c541f4856f08ea0a8622582a1167d11d627e81ff11790fa61e289fb0e7e0dd41bb8675117a09b408786fb08962b1442242a1821e0a8218ac8b3027613f40ff80f5119a15e41e2814f06ea0cd423a88ba829f09cc0a7429581ea0c520a7c5a10b3e0fec18682a518a501460ef83c5001a053c028887910f621bc2ba828f177e1c243858b290e7e0bcc1f44231839e0c341fd4051829e077c006813b046201445c64231878a23844478575122234644ae823116521cfc384870b11e501460ef83c5029e003409d85a3052a014432388910aea2574118837c8ccf0bcc1ba4647878a2cc4594886904e623b42ba891111ae191a2d1c3c5001a04ec22988a90f0607fc477429591120f145988b2904e6168c3d186c90529168e477857512ba1cfc384870b07d3155c414414f829e3afc0a781df078a168c1f4868c8b47223c10a88e687d30f14403414f90e6077c27e83c5037a04ec0ff814f117a1bec22582a1021e2cfc422856f0dae27ec39f8b4506e90a8637d837306ee09b435f89fb0e7615bc33a8b9a829f22d40ef83e9078a04ec27e814f0df601444e287f5112a1b44369870108361d4439d889704da2922028c3c5111a23641508b29047e2acc02880cf01c20c341fa8d5d0af21d0a1f4c13b09fa07fc00685a307d222f22d1c4fd078a168c37d87a311110a56333829487d3112c37d861f0b9a089c18041e39426275421087f283bf003444e41bd917222c40ef852d0a4206f400683e90f8621c443d88770aea0f140f28bbf0d7e0dd448883fb03c63a841738ce68f8700340ef85210a5a06f41f4889d03ca22dc323c575078a2efc35e87090e161414675873e87d3216442a886310be0f142ba8a551201077e45c88b110e606f400683e9141a191c1e281de8c8f2eec1da855b11cd0fa60de8647078a003409d83e909fa15d429884530f0621840f28743878a2efc384870b0f850fa60de874313e2149c47e864707d2057c50b43e990be)) (q (ReplayFast.packedGroup 6 0x2b02470c33b06ad04d609a808683c307841fe48db83ba33fa46bcc6d06ed201665583f9125e20146b847658e6e18d43b28a02919b19dc2e085e5119a13a455448cd8ac617942a984e906be2f845f247518e061cec009859d0ea20fdc1758b8e8ea31c0c574873b07ee0fe42bf8750918b0fb447d88a98c2a216a44bc8bb072a097c63e437b910e0e8c1bd48818b3a1cf23f9c5630aa632742e18c990bce13a4668473d8fe61cf2434cbcd0295217e6358d4c909f1bfc521484d81ea05a23bec5e5193217143be8e5e862b075418a41ab83562d0a41bc1d5188d20ce61f8c3a902301341564807804220d2402c1a701411fce64383f9035624123ecc4e906b51f0e098817b01850dee12b837b0aca216203dc07b03e11e8e381873a8f07132c57f47818dfa2a4a3a8c09305d6248a18ac1e70f110bb612a898a802722e439783ed09c2014c44483150e5e0fb42708053002615643d187830f860bb411a883706cd0c5639783ed09c2014c2ac87a30f061f0c06281eb0fb20fe2176c1eb046a0fe41fd854d0fb2031406a80cb01b20da43e882ed0aae13943a8873d0af21e04504831502951f9631d88288fb307ac1fd814d1412156c2ab87510e7a15e43c047c380261e8c3c183ed0e5e003411a829f17fa03140f58cd119951e8e2ac8013046a1cbc1f684e100a600343d188431b0e0d0c1ca87c310e51f46456839511051f0e1b380c503d60f241e38bad029a1e2415387d3181e0ff23d1c23513b2361a3c2c02f08751e0e39783ed02c1004e39783ed09c2004a1b0c36106c62e840188e248e870654171456b951a1b644a244b781b22fe2258c267119111b633286b0877b137c0998514862b12dc1de401380262e320f1c2ff128102de1a183951376318c1b14013802622e2035c343072a0d8a009c74303c6156c0b081eb078e0f2438c8053096215ac009808f029a0314334899504ae21ca009c0530e3205840f581e307920f1c2ad8743096215ac2ab83c507fa0ef418a87d50fb21f9c3cf806b028e05345dc80491af2004c2ba8125016e133c36384eb0b86109a035c0530ab61c641de87d70f0a1f543cf87ed0fb2155c18a854d001a036406584e900d61e8c2d380990ade15d4024846d0f051e8e2cf8091095e1ce40a5812517722a7433b84468ad71e3449187d7077a0ff2258c16109620c3461444b182c207ac029855b0e32078c1e483c70f1a1f5c1de83fd11ca2f1c3cf87e70a9a155c1e287a3028e05344c18a71096201042d3856b0aea170c53c812509c61e9605b86c68f47058414f87430a9a155c00680c501b2032c2748bfd04ca1e0e1be88ba8ed70d0c1ca891e89631e444028923009a12c20f1cbef0e86078c0b081eb030a014c1fc81eb07f6155c14f83150e7a1cec2bc82eb124628240a680c50fea1b542e5c25706cd12de3ea87d70f3e1dcc3bb8125067a172a18ac7190ea1078e0b081eb0e861c64029800d096e0fe41fd854d0ed621dc2ab83150ade15e42ba887b0f062824236814b0fea21fc08786d303c6274c4404783830a1c643c0c751180a248a3b5c16103d612dc2a683fb07f20614029800d08a614dc2ab83150ade15e42ba887b07f61c643a887f51a2a1cec36982eb0a2a248c0878a0902950c562ab873f0e7a0bac380870910522f9c18a887e8ea31c2438583bd0fb21ff225bc16103d6061438c8053127e0fec185830d0aae1d4425b857919c911b65f386d10da61b24236853711aa30f476744b78e32169c25884b710011d460b087510b3e01345cc8dc28ea3239439e474380a6222239ac2f10c0d1b3633a86aa80a7014c458465b9af2052a2b6c83509aa1b1a2b5cbdb000a04942ba89b11d42109a1f4c0390581091e3b988130ad5014e45a8053001a15b41f4884d11f2036c1ab87030d8a0ce419d85530ac60d6c5338e590042178c41a8ae50fee1ec431a82470e7631ac5e343e98bc2155c1f445e18ab2214a2b6c0530975143619d8e8a80a7014c45c4423829a33841fd405380a6108c45a4459811e005c69744238aae05841f4c1eb157e24fc5ae8a3914f60ff41e282a707d2108a0b0c00d1085014e0b088b5069a00342ab854d108621cc0f58abf01b600e42b688bb00a60dac1e28d45125a0ea41fd826d19bd108e36283390676299c00c810b15ca1e743f2842708b211542d38a9d1791014e0f580db14f62afc1f4869b06b208ec21183c917ba299c02985e11af21cd4363442381b60d6411d869b03d629ec55f8a0900a61af46e48bdc80a73a7c53380530bc21e04363870906bd0fa6362833906763a7c533842302161e043ce805300f22f7c6bc4161801a058444e83c51a8a32ac598827304de143436487110e1e22d445e848d07d220443d1450d84de09cc5f383e910923a8c6658ab3061a035c5ca43e98aae15341f4884f1cce07ac55f804117510586006834d053e0ebc42188b503d6036c55f8d1502c2370c5d680411166196c45d823f06b20cd441a86cd1b92143232dcbe71c96196c3688af909191cc638585730e791b361df83ef1921028600e880d015e0282346c30b130509a607c826906d1191e741800e89ff10c427f8a288c0310c456384ff9d0a13da236c62912890a2607d89b284f3012c6ae400d801a2302050c3f707f20284594405f87fa00fc02f422b8e060f14115880d09fe2ba2115c337078a) (ReplayFast.packedGroup 6 0x2da41118ae90e760fec2b7867509ce192c355856b0c460f9414d819f05aa0c1a2b5c4bf0d561ab431185b108f20ef422842239c8e1c0c1f7822305520abc2e280470ad51d4643986cb89c204ec743466182762ff230ac26317f915ae1e483c70f122f1c1e286e11a9e26543b981470b82133c3d244e794261fca251c73b0cf60bcc33c83730236289a111c6e10e06158c72384c107de128c15782a909ce011c3638bc704461dca260c553149617a46a985e489472fec72383c507920f1c1f881471c3a0dee64183238e3e306a118c6e10026367447c41f183e208c447c40dd876a0372118c1f1046225ac150862b10e50a864a3856b1812216a118c1f112d60a7c27083ed027609945fe80c510b630244a386291d0e22cc0e78a7083e31b840f88012842b128c3c2412d80f604b40f889dc825b22fc2b2812d0646210c118812d042a1c0c421807b13ba154c2b18a0b0542361c32586e10e06176c45b88270a4a18d439c856f077a2d7c5178a87089d0a8645986e10996143403d85db13ba167441386370d8e265c19c82a1061a2f1c59c8952854314341e383c9078a0ff44af8073047a2fc4419412d825a21ca10ac9dd1086085415043238e061b8444089dc85431b8457483f90ade073c5b2421590860854118cd8712ee222210ac5651086277403d86e10c5214bc38185db0aa6158c50582151b0e22dc413812f0dfe192c31986350e7215bc28a8b9f085a382a10ac3c9078a04b442189dd042a132c37083c9078a210c03d85db13ba209c3b286370e721b1c2b78b65039e0ff41868bc71cca254a10ac6e110aa1d9410187390ade2d92096c8bf042a1c0c2b2829f13ba1674096421580f6210c1df83c5113a0e7433289df042a015c0b94215873a18ac12d89df0d96017458441f18cc21d7c396412d8dc21f2a03ec3a30c5e268203dc8b5117627746ce807d025a0c8c03d884313ba25140f88215110621ac30a88f8842b07c4462887283e307c444186e110d6201430a889883e3167438186e115d21cec51983f681bb0ec444c407d825a0c8c03d884313ba21c403e885901ba279c45081f10429037645688710dc20fb43a88e5b06f501f62b28d9d115901ee4ee88431b3a251444e88bf0b3a1b8406e807d116614bc574856f117a0a8445b859d0dc2037403e88b315d215bc381873b0ac6132c2bf807b0b8619e40a786c718da2d94118878880fb1b84381873b0ac62ba420d8a070aa61b8439d807d00f715ec2bf8777193a20a43d7807b07f5037637080dc80fb289c03e88288647289419141f18ebe106c06781f10982106c53e83531a5907c62ce81f081bf037c4df41f187ee0fe46cc80930476090c57287ad0f8a07c403e83108e7b18bc3574323825a27742ce8a43064623fc51a8323108625dc44a43239486210c09689dd0b3a0c8c39e8a45117d28ce17581aa8e7b28cc45f432393ba1674191889911f21cf2522c6e10e060ecc3e5c73b07ee0fe4175809317b20c443e581f094670ecc5194a439086290c2b288fe9487022c5218323872e0c8a521c565113128d61d9873d8e061b8439e8750825b04b4512cd9d13b9279e3af89e6825b04b44eec6e10e5e0fb40068013109104b645d8a2511f228940968843116a361c45f83c9078a2224045885b04062d942b7808b10b61c0c37087210c9e1ce42a98a330eca21cc45b839d13b928ce11f87d98fb201624d0c063134104b645d8a2511f2361c45a8a25078e0f241df86e1108622cc45f888908361c0c06785530e42158c3268983146601640448a01116e21cc220812f073a04b44c94a338996106c55d80e114961b1c1a885e8944f0d7c5f2875c80b308fc02c4a259b0e22d44218977872e25da13dc37506ee09f413d8ab4943318d44134a1784ae0eb2508c563104d28360ee8174940b15d466a47ff9d421ffc2d340b5819202d40a3432d9416126429d832c940722ac27c49f98cc617ca4edc3b313b527a631a85c70c09273608d89cc80a7009c02949db9a66385406489529397272c27a49d9820206824e9c97d1c21273e45584fa939b35545564033806637324e5c0331bdd27163278d24936b12e43358c389357107c22f46558b9e1952144c4310c5a261c1448c68934b10e44d241e1861a07824d2c0fb09f51a762e6861d150e17cc34e8999806a003a4afc3c707922d844af83fc82431dd4090499788861e0c39b8604932b0f1c5ea498b89b23aec27d80fb001e23f42464279808a09e24bbc8bf0aca0d0c1b0885a86470c8c421496b876a22fa4afc073055d0c8e4a2832310b525162b288be927b193c2f24935872a1e02499c147029234b471c81e71d3924a6018800e920b0e544f44215910e0e8c10a41af920a210c1268872835b06bc0d689fb06ed24863b5888883570fe41fb8093035502861a980a088eb1bc423a46218dfa1882210c6f10841247e37c89f8920b0fb4482405f8762017a150c6ed0541055e3778156823304646b248c5876a2312115c6eb045500f61d1803c91ef1be476946218c4223da359c6b318e9244e37e8ac29223009c569490b8eb638aa3e1c34b0f851e0e377878292131bbc6f34905830a3072480c20b1c0d23f62e88a5a901b009c40648fb804e2ca2096c52502590ef637f83bc91f30fb447d48f38dee28d234ec6fd0d3923961a2895e9157128c45542fb85f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11344488af3112a106c4d885b7027a15bc61642318d0a1d642c6852311e630cc76241f183e2222406d84530ac62d7435f8339067628e44fe87210042178c666422388e61ac20f8c88909c204ec0f884fd0a661d640be83f9039e16dc2b7817b056a22f20f8c02702fa07c447788d516ba0fdc361833907f227fc0ea81e71b46107469741f182fa0fe40ea817d07f2079c0e783f70b1a1d6422786f9127616e425c819505ca04d428d86d309ba109c6be41958ef2276c49141918aa61aec2e085c714221c82084c1b30b0502de2c686f71afa1a241f1891b038613a2037c55100de21ac0be813b06d60d0c1b084e1044501be2a8817d0276139c08483f9039e01bc0c880b680df05f41fc81cf027601bc0c8c4e11d0d01be0c8875900dd06463b5885480df05f41fb830907f2073c03783e10b022bf41188589098a2c6c246406f82fa0fe40e783070df236f41a181f10e92020403784268213139c37c817d000e04ec08488eb10ca02dc0ca83f907ee31ac0ea8309061601946338bed0cca0b8c0368afd03210656432817d07f20fdc63581d506120c2c03288f517da19941718a5700da247447b40b7816e21f2084c34302fa138409d819510c616341fc83f7039e07540f383090eb21dac42a830b00ca219c3328265151a30cc16e82e3005601dc04e810901062c6c54741958eb20652118c48700dd088e50f8e86832b06541ef8231044516061ef822384462bf2118c58d116d065637c8dbd032a1d341188426832b1be46de8591060e1d240ca8683040e1234037c06f173915462a88615115a046c0be8c2d155a0dcc1fc83f7067a0b9c0ea81e703d6160418a46158aa205f400383f907ee154c0ea81e703d6185444e4639985614cc2db461582361f8c1b9858305ce20822b5c17d07f115460be8551123a24fc45b88b90b1a0fe40e78759186515460be83ed116e139c45c83f9039e1d646be855111260c144b845518dee1634274c7470d0630cc4f7848c89cf24fc0bec17d09cb001c46044e394de3642251c367142e0d8a0bec17d0ea6001c61143618fa20d820bec17d117d109e341848c87cb06a4608432b8aa624aa0bec00711822df41f2817d077e0c1e3ac86d50e261b2448e832b116e159442d82310ade1644616810f07222944183432b923a0cac5c343e582fa0efc3ac889d123a159442d832b116e1f8c2b7823086571d642c68231897208c2183c66b16d2390a118c74d0b721a2448d4223923624ea0bec00702fa23020c8c86506861384184819110fa0c34743806511ea2fb43a18a8c832321941a1839514ba24147198133001d05f65be81910df20efc0be822305ca0ba411883b510b61d640ca87491b7a01b4195868312820b56335848c84631be4118429b9d0e21ca118c4e102761d640ca88930e961d246de8081098a22dc2b786850d0625e40bd88bd091a0ff442d844300de073c4598e8700c221ca0bec3bf036206d4616817d116d088e0c886f9077e001c1b58a37011206520f8c6f90e9615bc2c88c2d010e043c65a41958eb21d2c3a485911da106465be8191077e227445b85650327216c3f1856f0eb21d2c3a686f50d1222f46a888b3123630aa0c8c3bf02fb1d644494061863a01820bdc6e519e1036607f855081570e541b440658aa634dc2b18982802739241fe4007800e004c45f4007800e1b8403283f903aa073c1fb809309c204ec381873b05d63a1c49140658026001c1e388bf01b2222406d8b5d13fa0194055883681b3004c45f80070ac6154c2b2885b1b0e0f1c1e484e10276036403281cf03ce3a1c4c188731a6e225a06cc013117e361c1a180070ac6154c38183c707920efc37080c50196036427484e5151a22ec69b8a4b10be1ff436388730ef6087449a89d5117902ae4038a3880cb001c2b18a0b07fa053404783c70792248c5e384b714e20a9c15287e70aa6260c69b86370c722f6c21387410449004e3708d9d0025001e37080131b3a25ac42d86e10026367445f86e1046207c400988bb00ca065412b8325000e02ac0c883068157095c6c483251b5212340be8171018a064c17182db0c960b2c71c808711661314030c061015505c61a285ca800f1b84118819504ae3624192829f00ca05c438181f11176158c1a680130b3a30241b483951b0e2274574873b017605ec68b82e305ca192c32c848d0aa606840bf81cf001e2334008877d1496138c2f386c7043a001a0bdc07100da003c0bf817b010e123432c8c36832b019437082310026138409d8873032a094474381f70322088a0cac6e103e222ec4398e4700ca158c1188013032a098c00780ad02fe05ec5b484c1082e1b2c0c8891b136a123432c8e26832b08c460483ed0cc10196370823100260194128834505360c941b382d5032a0c1e71f891a85ab1b841188251068a36241928da9091a0d9c0628539053e1c0c0f888bb0ac6004c2ce872f07da04ec0ce806d05aa361c44e83e515d21cec2b78be10cea128c273810f039a021c1658285060d139e3708ae917c21c7c49942d580160e5414382bd057e18bc033429b84a2138409d8873135a3a1c0fb81950447246c5b48e3e80cb08c4604806504ae3a5c638406584623024370870303e222ec2b180130e5e0fb409d88731c8e185400780ad0982105c20d88b3097e198411a8751039e081c0fb891b00ca) (ReplayFast.packedGroup 6 0x1b7225bc4b701e213fa0fcc96503f20c7a07cc26301f127360c9875093931b5c2fc49c58d0a1d1a4dfc6251ad51bee28f86fa937b25540b645958baa1bf41a486dc871b1654227897e8683326c37e834111de0e3401c8bc092cb26844b2840c936b2c3c3ac49a187362f3a202c3a5080a27040d3c12b070d02860d380a08377103c17b81bb1461267e13b8337004e0de459881b1147a39bc174808f1cf1266e37e8390932f111460045118a3e14424cac23b1c4122f637f8a81025e14944cd476f8ede22f23acc759117912de25b88bc92f3288c45e469d8d3a22f23c0c781117925de66188bc89ff13fc45e41df83be22f2113c2271179244e48988bc8223044445e4341868222f24b8ca6b117925ae57b88bc8c43188445e495f9b2622f24a8c9bd1179251e61e88bc9277287445e493993ae22f249acb83117924ce6c588bc92372a1c45e491795e622f20bcc179117924165e888bc91ef2d3445e48f5990222f2422ca2911791bee42288bc851b0a3445e4293852622f2343c6871179183e30788bc8d171a2c45e46818d0222f22eac5d511791bd637a88bc8c631bec45e46258c4a22f2313c627117917f62fe86308dfb1bf445e461f8c3e22f2311c623117923ce2fe8950853317f414c429d8bfa0a7230dc61b1179184e30988bc8c2f185c45e46118c2222f2342c685117917662fe85d88ba7174c45e45cd8b9a22f2228c5fd08a11a3e2fe868e889f17f422748ef922e22f230ec61d1179069e0d383f891d706240a548e18552023c15548db809a28ea403c04d175628ec40382aa8cb707a432d48cd942600842f248c581ae32c244bc11703ae051a449c0af0a0d01ce03983fc910326dc60a415592aa05544e844698a5a11a243ec0e113fa00841ad4865816e1fda06cc28701b1218e26b885f8a4213d22b6c0270ad91a8e3ad83290d4520ce1ab833906b607ac0a3814d07f20ff40d8808f002e3b2207cc0f906cd208631489f48d4710446c286890d521ab43a6856f09521a8c58f85a683b7076c71741d1822e07440a3480785ce255a402ccc506d1191e6d589a91c22191a277c415081e0f5c4e040a589b213bc05247f3873a049c1a586df123d190e18f808700da190c49c47d180e227623e5c0d3025b0edc497406f80de04b21f3ca2b09f21b4c60a41a987ce2d2a052c6d7014901ce1fb82a9055e06a4178807288b3077406988db06ae0ff41e483c706720d6c22c814c8ca315a4241c4830ca11ebe05b8d3288e31c0c6f280b71a61088e27a84f908e2088a3d6cd210bd512ae4ab82771c39055e37282770886055c1f185710c1615dc36185c90b8e397c1bc82f5023a12aa3d2c0c911c10cae286832a8f0b036c51c871f16d914f629e86c68edf1734534459580c614841ce86ff025e16522c3c04d157d137601384dd0a22161c2c9800c8ecb151454c47598c4a0d043c0475189be04a428b44ab9ca6260c3c484ab02160114230401b803602bc3b9412386f20dd40d881228e87009c37288908d6f10c469485f885470a8c35b47418ade358a365c0491abd198608d86e7047e2acc06480d706f209bc13b810b0fd6111c28486c10bce05142f4463984ee39cc210837905ea356230ac4c30d5d0cb638186e115d21cec19683f68b03347c27d457d8aea142a2b5c721093227a441345519c321c82299c5070a0a047c5da45238c5611b2276c9d3182d13a638183b503c215544e2872089cf37f40b544e5806a0d9a271c343072a37fa25bcbbd145111ce26d8d0e88971f0c007442793aa22ea12fc25f0c560b1a211c20d12aa00321f1c6e515550dee1a1839307110d860d48ecc864712542f243079c5a19fa17ec3c318810b9633186b0856b136424642a186962dba0e3c62f04b610c45aa417d9d7627e206cc24f057d032e3fb87071a8102de1218d96800f001c05b88c081831dac43940b7800e138c45f806f016e23e4270813b123a071c3b588731d1201bc05b88f90daa1c54389891d038e032c03a80d9174a1b240be83ed02760fec184866b14ae25041708c0d06ba020c04282fd14a2003c1838391042e03040cb41c780de032c5d283ed02760eb412b8d88816f01bc05b88bf01970ed442d40b7917e2df403788f9016e1be40e3887309c204ec74480ca838f0d0c12b839506d2031460482870b56071c087899f00720522065c06f11f202dc1a186f9030a05f4270813b07f60ad44398be306161d6417288b7054203140658a8d11760c8c37284b70216320c3f58789029630b457d857d054e0a94026856f088e13b43a38ab713910a86037817d07f60c2c25b8be311f229c40a388b306f622ec31482a085cb1d646be88930d120f8404382071d0d0ad60be8257072a0da40628c09050e108a05bc06f11f222fc03783ed027602dc1d68ba4816f02dc5be4193889622f205bc89d03260fb415a81cf113a329c270813b0eb202dc31c42b5913a064c12b817d07f60c2415a80711c76291a15ac97b113a0fb41b380c5028e046c45b80b78eb202da0c9c185056a1bdc0c988b6856b329c3ac874a80df139403781dd0ad508c619b889c80df01bc0be893f117107c637989cc80df001c3b788bf16fa185403781f10462036c5ae86bf147227f439082350bc6192c54388ba84631d640be8231097e398c590423182fa0fe4446875909c204ec0e782310a66)) (q (ReplayFast.packedGroup 6 0x19f2022c5750dce055c022895d121e1cfc4fd870b0e12047c08e837505e609e421f822588c61254414404589fa114c22681570aea1b9c1e283cd079601142838c2d0d8a1af426984d106f22de4136826f04f219d46b58225095e28c423182af092a008449587730ef618d43ea87e9102e10a4390823f0771089613c87871aba1f14189861d055e09044334045878a21741e583cd02ae15d408d811d06da0dc441d815103de1e343c3807f0f221de475087d70f8a20c46738b79146a19f436084cb0c6a18fc40b872118e601143b982251c2a0ee251ac95d079a0efc5bc86e10aea38c422984fd089a04ec1f68aff0a0a141c1b88a3510aa05440f787870b4e1f1422b8c7282a315d45188150946b19d41d2832f0c4a35ac1468955081528ce5bb820f082528c62ba82c294570f140504a29861a3112508c399065e28445bb840c94232ddc5084859910e2dfc42c40cb8aa219341aa8d9919da032a513c4b9087528963328970944708f406b892c932f046c08b8779156a1fb44cb48d798da235c1ba811304de042a50ec773149608e419e8b46943309045d34a01897e080c29785bc937718dc31a8cce92fb1bfc5818b071bd924661cf880592fa26ec48c880492672ddc5a447838886170420d878315f624243028a0103660bcc503830688ff18bc25f847e9203189464d89328f8703a409389008dbf049c07386df0f86021a50bc021003e0d6a50accbd1a761de418583c107ed26e63a484c515f9269e3418c930b2227e2134c3a11372269c134800e893717cc24d86a691df162447744678aea119a508cb03042213ba1cac257072a326c3128325057d0b862548cfa83c7078c170415b82b610524e2c9c5141927fe13b811b12b527f63708ae893f32da435641fd83fa084404349f5897e11f24f7c083098d1dbe317876e93a7009c05b85df06761b1c0598356939b126450c49c5876a34dc274476396ee08440fe8762831f19540c749b589b224323f7c7ef103926861088333082123be37a89c48a2318c426b851091732cec21247d181fa26b2164cc7b06122da41fb85910591129625286a1801a27aa252c4a5111119b625c85bc8a8725dc64d89370899129613286d113da19b42fa872d094a1a8417142558e221c3c3688ebb04aa2f0c2fc42558e1e1c4475d88b90da613e412a85430fa1095612a8dca8fa31c3c3888ebb0da613e4062823511120d6c3e8870c91731b4c01884f8820f061408347d181de28ba2a1c7110e1e30bc3b0872c83f307e44d0436f8d860dbc30445418a82150a2a3c5470a921b723e6c00710851e2e25c85b2896f116425b461f8c3e17344fa451183261442053c5b7014e16ca3b7c4bf0d611d9e370873888f711f423d849b09191d8e043831f0d0e1aba378c52f041e16f231cc6f10c711bce37689ee868318941a0427b8de209ea233c6e908cd14ce37985328ebf0fb4645475587da3a620bec48702f906b637681ac8ea70e944da4723874a23ba144c52d051107e61cd81f88dd71bbc57f457d8dd615f2030c08100c10586317816089db0e4c27646a58a4e2732277c39909dd1a5e22c8a148847020c21146178c562d02006c761001916762ce87668a63167429845378b3a14da10bc59d042d14d62ce8534898f167426345998b3a16622cbc59d0b2d16ee2dd88b88b6b16d445c45b98b7222e22dbc5b7117116ce2d988b88b7b16f445c420d841a22e2108c211117107de0fb88b883f707ec45c41fd83fa22e2107c20f1171147628e88b88b6316c445c45258a4a22e2297c52f117116a62d488b88b5f16bc45c44c5898a22e22d6c5ad117112fe25f88b88b1f163c45c45918b2222e22c5c58b117116262c488b88b1b163445c44b9897222e225ac4b51171080e10188b8840f081c45c452b8a5622e2306c75f117114a63aa88b88413082445c44718ec622e222cc529117100363a9875f00190ebe31881930c2d0c4612d876e8453046c2854161865e274a092c55d1a7d01e60f58027076620cc06b87a507fa24fc174855d0a9e032c3bb848512562adc699881d0f9a20c410d83110cfe01e404782c30c1a052c2818584801b0034458405387ca3722006c8b902c20034029886d0762034c4194053801a1c340b0800d08b2216a006c125117e230423880531172009c006816103d60d344f587f50da21b54364870f0e221c8c246807504520c2419286a116d21a5c35283fb075e184425383bf1b0e2d8c215844c88e3014c013800d13d61fd4368870f0e221c8c246807504520c9435086a510e605f425388bb082e08fc213422980ea2a5417089410452020c04282170fa237bc0d04161804e0582092c027001a210c45c88b103d6009c1d987a507fa24fc17480071066035c4608703078a0f2472c84710a9e15740ca88270586023c31b85750296283c09283390f3a1e2c363486590ca209a4f7c73b0e720f2c5a749e981261f2441b831293cf275451d84551765168e1d085a284171d6c10549b592aa0a2c53089d091df26d447749dd8c96282a050c337004e35c41ab80a106ed261e3178dc4921718a44c3420b9216103410589e485ef0bdc14b490186860e5c4e8890112aa2c0c564816493b31b54709446985ea19fa144c431051211a4127826108a2003c26b80eb09ed275e2e8800e93a70e9457049658dea1a143a444ff8b9a) (ReplayFast.packedGroup 6 0xac60f2885a82db0a840b688b7039e070c0e5c20b18ad05b615088b7025e0e740b68db700c601740b9884f0516326c0e58086841b0a8445b86ff025e0e7429282b102e6213c1458c9b041a271c043831b0397072c2278b5e841b0174106816c856322dc29282a10dfe04bc1ce8db7085e08341c089c6854322dc37f812f073a29dc36d82a10a4a05cc28a8db70b1e08344c942a1916e04bc4b5838d073a0e1c14586ff054216ac158800f114e27c443042b197de229c00741c3817e22c20c0c39d025e137c36f80c31bd6070c2a2818084170e7437f812f0b56082c15980bf11160e7437f812f0b5602fc158870c85670a7c060839d0dfe04bc2d588890d2a0ac60b08d5a84b30034498420b972601aa0b2c2f30045037e1a580df123e23020b0c34b073a213c26f828b0dbd037e45986e300ba049c056839d053e05842118165018a03ac07388e910da0ec406f835710fa267419c876882c30174056829f0416031407580e702c21a542ed88b506b60d5c19c887d0ed1082e093834b073a1be41c583bf0fe6059434a8a1e82c3039c32988ba82ab0e741928153001e0a1c12582be82a7015c6eb40d9873a0c9406c40bf817e058415d839d0566054c0aa4161817e0e741058161025e1bfc49b83850b5624a20b0c161017e0e3c093840482c3082c12c84e102c214c4508420b817e0e7414582b112aa082c145895504b20e1427784ad0516255405f82b107da02f43b088be895b02fc018828711121f0c00741a787ae069a1c7c39d071d096645a8259095a003c12580be895b049c0758384880b12b412cc259017d0e3e4e889bc870b0e744e8895502c90ace05f839d056601745818386870718ac44a431b80c614bc0b640bf817e13bc18d8752858f110c15bc6e31929082e1c1840a82ab017416340bf817e05541458955073a082c0b6805d056e0b1e581840a841705541458955073a04ac1c189c1081505561ce8405057a01745818532817f2ddc2d2850102aa0e3c1ce832f06ca082c58183d700ba0af4163828707060e14315869f02ca1d3c0158991089e14c400780bf1bd622f424585d90a8116961ce832f130d0e3e1ce838f06420af43a98381081515f66d088e6871f1b3c2be82b7071d15f602e8b03073a14ce3a9840a8a03244c39140cb8aba1c8432680cb13a63502257cd1d1395125e10681fb010d111e00384e114de129403d43af8baa2a841d7437188b20db625f85bc855f1c8424b842884f30f141964225897e1a9a0a8c4a517cd01161b68561044a011441d804f8402216a022c6e70aea011419b8279044a04ec0a884e106da377c2b0855d0a9e0dc425d804f044a0efc1b284af10e60114373892d0aea111c1b68225027605442708561009e0f141e683cb0a6630843c387950f8a038c1898015055d12be02783bf044a0d9411a804510e612bc11f88bb09a3199448d444789a60474283437186aa0d5c505801d0c6a1ff43cd80e30166224a1b6c279117d05461128045066e1b9c13c804f07960f341e285751b06233c473855b185a21ac1b8820109960db41df85570a9a260c1b2815111050db638482d716f10d961d28816844b0114373804f07960f342ba82251bbe19d41b684471092046c32d83651222141c285807f0b4a09b436084410c061efc418829f09a235aa223c2790aea17821b6c84306da1b9c2ba82251bbe013c27e811b06ca141c22984c90a6a13d21b6c045044a1b9c2ba8ddf009e0314496884302360db410d891086db15d428384d30cb60d940a48c210086042a112c0450dce09e402783cb079a15d427e885302361f8c32d89110a0e142c473807f09921af43df8b7906ca180c229853509ea031449682a3029101162ba804504f205ec11288be808b1dfc444804504f222fc1b684471086046c112857c888f216c45a88b3154614b436d8e5712f50db62ba804f078a09e44448045117e1b9c6ef836511620e8442142258dce15d46ef804f06da1c0c3bf8889008a0f142ae854f0e16140436382250c7632b4223470b86f2180c22387eb0fa61c2c1af43658aea046c32d83650a151dfe13c87338ac222fa1b2c57506da0f2c1e68bb5087e180c1b2404584f222fc2b0885b008a1ccc55187fb18f91cce22984fd0a62011441d82790aea360c47387e3185a214c08782011099011641d82790aea0e841cf80450e6616942f0c7e30bc1011602288548b4b1b9c2ba804f06da0f3443c8849009a046c0a4814b0cb6141c1bc85a509a6118c00f8d5c8e67114c27e883b074214d43bf8279020622fc3738575009e0db439983cb0a9e157427a84c90dd61f94363483b809e0f144584817865e102a3bfc2790aea1b9c6ef88be8e1718d41dc872086370c6c4aa44af809e15d437384ae8cfb17342fa463f8c6a19f2299c575146234d2282c78718a11346140821b0cfa18d42f3861d0c4a21fa257c277087e0d941b6c6c506da141a1b2c36506f110fe2ba86c1044a14121b2ce7106c909e602783c50bb9089635d85ff16f1047e031852d02dd013e50285750dce243c4ae873f13f6047c08e86bd0e161c241ba850505e6180c21f82250f0e01fc2998ce70efe1efc24a846304f2013c0018280844b15d4373895d0e161cfc384890f023e27ec1ba82f30d7a1414301843f095e35e411244af8aea257439f86bd0e12141422387ed1056))) (q (q (ReplayFast.packedGroup 6 0x233c156812308d908061d0893282af2ddc67b865311b9048e0008c7b122a0f14483407b84ee1b9c091807b1a8e055c45b81fb99ee22ca0abc00102ae1cfc21088ca82af0004157860d0ca501ee09184210002183415782770dce1ad4397860d027623b444a8cf711b214bc25f815700f626342de4157897e14bc30680fd06e216cc4db81fb0b35048e000811d8c1a308a048c23f002a267a03fc6f71181000613b86e712b60ec430589150362172410083c10002055c08e850300fe0c341f987870ffd01fe60582ad0ee635e43bc4001922a08041d885c90d8609dc4ad81b10dce182c21082af027600041e083c5036209dc373807f01221e343c8881d0f421fc41a98123088a02bc22b892f07de0ab203fc6e707ea0fc46058a1506ae108c3b9400187820f1413b800107e607641548c0b0f660922000c27701221e3403f8791103a1e843db87f106a6048c222800108ae327a048ca290122012c1a987ef08890d4e76085a684d300e420242018bba080413443018742191a100c8bf060222c4593870d0cca24541df82af0dce0804351875f118201146ef856f116a22dc290847486031c341d885c70b921aec36185bf04ee245437382af027609a449783550846005470a810b0f3a048c0ab8d410dce24bc211879d024601141aa8235077e19941a98301119e2374351882110d62c5c473430196f60c044614353920e2dec468426991621c34157826911110abe42189ff055e1c3413b86e71cd2256c1d8860b122a045c2df85c90e4e0ba439a8445009a236c11a866506a630d46f1435385d2045c3918dc30a090abe421874f0e1a176c13b86e71cd2256c1d8860b122a1aec2e482770e4e0ba408b82af088a1fac3f8810b0f22010400a8c6e855f0ba408b827711b60abc391850507e629c2157c04d0126025c5388463002a1dec57287e90f62092406d8353055d1d3e38688bf0e7f183435a47358fd61fc40858791002a2eb2393c811181632ca391c13f027a005464282e915691c3621088ba8e170cdc13b8e0f06ae02bc1d880150b9206443c946f1884632e2078c34701e22a3236fc3451c6d1ace2ec877089372a2c5178d1d06961b720b6c9a9198d04460b681108717198c24d41bb83760e2a34fc7031baa0f1c196469588b22432236c30908d9196e3718aa68b7712fc2dd446b8c5611aa329c4bf0de118f65bb87630d6216e42c5831e81471abc24e84c71d6a020c051863b93c60a72088c1110f01188622186e70d761af459a83e28b77125c2dd43cf8ffa1f841e745438a86326c4a846038d0626e432c89a688532cec21440958092118404a814a8bc314744b6457390f620f44bf88788a13212428e884a89a7037c4bf887a85af0b5c1af42b38ae6335a0f6c53b0b4d07660ec81ed0f11008e37184430c0a0bcc15980230f7e134c03f850903662bfa2ecc2f50e691756178827e8b6b12fc51340a98152131a0b5c1691bf605aa2d5c6d30e1e1c4456c84f883af13e40eb84fa8b4b1bfc1c2458f81b638e20ebc4d70a6906961a980c90bce157452540b592561ff405d87ab016a06940bb41ad83ae0f340d6413989b6135c09c45818dce09dc2108bb31cd211143f588d7021631b417a823906f223844cb4533864a18bc354438f82160e3a298c9c9153d146e3818a0b0c9a193c1aa89d30bbe14f43fb4515892e16d2280c4d70a3a13d227fc45913690b5e31e82d689cb0f0433343f587ea0fcc05041b783ca0fe4504818d029906b608b81ad0af206da00cc425003e00640a644df800e01ea26ac6d30d2e129450144c38dce01145d783cb0ae61cec3fb82f30cf61fb4734837508920cf43b984190086117a151c53f054512de27c84a109ca10f2256c56f0dd5119638287070fed10be49e84c0802b005400e82aa88470cfc735440586120ab21d8c6e712dd0ebe19f87de871f3084627438d894a13fa0ddc1bb081905b664d862702d90e1e5bb876e870b0d245894381801a1c9a18dcc6b1a5d0be62e086071b460bc41fb42bb857619fa15ec51d19d10aee17a82eb07ed0ace302860905e609fa158c7a500460ce46b6414586aa36645b883390676285c0a241659212059466742a189321792130c2e9009a0c341b08a36806711642c08032841b19ec13a83c71baa1acc39f420b8c4e0eba0e5c4bf08b212dc228822c838702e408d84d483832ddc0fe841280c3130c03041818382152a0b6c39907ae2c0c4e08aea82c3151c2a540e98c5e03a204fc3970686027a097c35f1ac103a6031852f13e9037e1ce813b116e04bc37f85ab0416070c15083bf02da149c29080df089e326c3108937109e325c03d800f066a015c074889b116e04bc37f816d0a4e037c2278c9b073a16ac49b800f08ca0a82074c357018a336206fc8b702da14840e582a106960e7449b828b030203a40628c9b025e1bfc159851b0ade149c1df81c30416058410680df13f60d5a106c88f00de226a0b0c1cb116e0a841a5839d126e0a2c0c080e9193605840b685210a4e070c39780df116a0aec42b41cb916e04bc37f839d0b56003c45b812f041a070c1ce8261114e0ac40e54261916e015c0b685210542070c1ce813b05160f7c17c82bd04c201ec46041cb838622dc0e582a08577156c10642b3916e1b6c26f86ff073a04bc2d5800f109e0a2c453820d05420efc0e1820b07f2) (ReplayFast.packedGroup 6 0x283a009c3b30d7e1c8419c8d370f4a08fc12183510f5e202c29c853b0126230434f89fd00262f1a049c3b30d7e1c8432583371a6e1cbc63d80930dea1a141d882c90d5a12e4246460d8766009c69b87a5030a001c1aa88c50c1a1aec383899506461fe2306cd370e42193c2ef853d0ff118261978b77093d17765bb89a0815302a4353423d8db608f2278c4f5198208f222bc4d90a5613d20d0c1a110b50ef63468d3c8337066c42d43a1874226a217dcbff10b5070632e8a8a826304cc26b85470a82030c27883bc822b2ddc49c84390cfa1734343868103fa3aec26c863d098a1a64043858b0b6e14ac28e84f1089a045437e81730d3a04c42a380c2822b089c1d586c9022a070217bc2f708ae0a5a124c2fb0c9108ae2a789cd1cb1027e04f8e7f024e08ac12484f680eb01d442d45d78e062de22eacd9f11b9166e1cc897c8b1b17246b34581818a140226ec56511450b36166864882cb1ac435685fd0d0d035606a80d3111d04562c589728047110c48481650046045404a44ab916a137c458449f841e249a23ec875000e21e2146c687051911ee0138c24851b1b3c36c828d0c4a184a081c10310b5062621884ff031111de47788c08327149c031862f126a18c40c984dd08f5080e101885a88eb105c239c56108e313ec07bc0f710b509be257885a846f08dc137892d18be2442127c24f12c50eb618182c0841726dc246416f8c62082a0b4c49702de05a402e8a208523034c42d418b85220b2c5ba416d89460eb40b64139818a040c538818b10b501a6034808102710826104885a88db274c0a24013906e004a22aca0b0e061cec4fe853b13990c4e0ea819485eb135c37d420b84161a9400742a9864a1dba0abc23706720d5204ecb770ca5011e1ac8ecb1a55010607d84f4800302741b5829f118204ec3ad8329000234446ee83ab008e0f744f283db080201b460c8040808f1d6c4b286a30cd62472020c75b06520a7c102894f0c860eac4728e8680030ca4460875b07da000402380410551011e33a8277053e114c02688110bfa319417585050d5e127404484c680831b9c000832911821d6c0ab834d0cea09dc1f6804112920de41df81b105ea10443a68b37039e15bc023404184ee39a4361833d0c12010463282ad05d61cd4282844502363812020c2770d86182419e86c51cd201041538c4d0e4e046c2838e73036a18e2154c2770dce328415588e10552010418989971a921f1a0abc36b111222ec1188cf514ca1984202409d8dce0dac4608665013a11541f6875b065211b400082770cea1ab435484a90c5222cc026881118ca0bac28281e91c0a055c118888888db187447b445793de1aaa22ac8b11182027438c88890976276c50a409d86d60a7c09d894704ca000433a809d075a31f4688409d84ca19943ad83290d5a1aa4171849f013a18a426342bd8a3a0af42de841714d90666077819886830cbc1cc8340880b160413b8a1885cb12e417243f5865e18ac1cc89c303810f961748a71029a0f940248922845b116425f8629086208b427f8eb114361234228866312090fc63d287af07df37942ae8464833305fc0cc40318cca2d542f98e09006226ca032ce5f07860f04032431581be229217cc0d119050b1631d82c4816702cc3c74093847e08ec12185c1004e0cec41a810b0f9220ac3dd82f907ee0fe46d180931b1d0be623485d50c0d0aee01383b31a6e17046b88a1313aa0d6c1aa864f142e0ce40588835065620b4085882b0f26051415d8ccf05f2196c303831508aa0ac41fc814b06c231ac25543b187661a0c38987490c060efc050889c859f175c167864885af18ac32a42d188361302157c8b10742168c5674285903e08f427c4269820a098c6d2424984c6094468e423d935a11cc1b3402d86ba098c128802c84670d1c687422b84a226620fdc47113d507be29285b680d703f403541ab8bae2d9a05ac0db0d7a1c242758bf3004202d2097c1ab036a04ba0f6c5d7050a0b4411941cb8a42135c4b48dbe83530bcc17a88fa83231e6c071409184ee0244559418984a606a20abc11b06a607b440d88190aba15640e182d6811b07bc04680930559011e02382c31909017e157800100be149437383b108ea1aec2b7858d0e72230203dc58d1181017e38688b700020abc03d852f00bd01ee373827703f5017e02f88b700f6114400084bf0c52072c23b8417116a09dc37384cb076213ac00a84230aa6158c55b405f911201ec228805f00020abc09d82770dce2cc41d883bf0b92055c1d988c7041e2ddc4a64157866e0d54497823d0de1048e25f86290d61017e091815700bd00a6034802918922a2a02fc2af00021b9c13b8cf700be230c1078189194a2cc202fc9150786017a0c4cb7718f6230c11588de82af000415782770a5e12fc1168911166210840d883bf00be232c5bb815680bf0cdc157813b076632241e0870b0312017a0abc001055e232c4c6894c82470ec42e081570322048c4714157800209dc3738b7718f6383c1d8860b0d76140c39c88d102ae23a20c8c6e704ee33dc00082af0cca048c469852f097e18a423e82690d61048e3738b31077e0ec419b827719ee0004157892502ae048c107894c82af0ecc0c8412390ba2804461407b88a2000415782770dce01ec4788cf711ba14bc25f842111fe18a423e81570072)) (q (ReplayFast.packedGroup 6 0x4fc2ba87f50dc21c042d58e3110e603146638103028e2fec10c82f8827f04f43fa870f0e22123452988b6806704f429680fd135a39d4134823d0066003c65f8347082e0d9c11a889d008a109c09f88b68bc3040c27845dd818a200c0814187830e052a2cdc3350b3517266cf88be8b7701ec03f84828b5301ec03f85e08b3b017c42045999106017c456405d860a1244162805d0b21164e10484148b230f741ed80868b1318bc25f8b771309160e0498393090507e65bb81f88b030e4c1ec84808a37020c04083eb0bb90bd61d881c9875212320c0c1c9030109ae17a851b0a21065e1d2804f0829060e0cb82e304d6060a2b6c6230c2915a61cc832f0eb1157e6cf88ce870f135c28e807f00f60e1c41c419d80da06722a1c06d0341089631182248a7b22ac0d045398a5603dc27a4531859e183c0d5452981ee218a291c0ef0202003a28fc8b90bc9146e0e484928a1f01d417144e38b6e029c0fb8086863b0c7439e44df8cb227e2109c4590b521ab435885fd07e106160c2821280ef061403b4197832e216a0cec19d10b5067e0cf885a83ef07dc42d4207840e216a0f9c1f310b507d60fa885a80db01b442d407180e2216a079c0f310b50406080885a81ff03fc42d4205840a216a073c0e710b503be077885a81db03b442d40f581ea216a0bfc17f10b512be397859c87d71cbc1f544958e5e1c5a249c72f0b311246397868e89071d1c46044818e962302237c749118111ae3a688c088bb1644460445598f22302225c68b11810f761ee88c087b70f6c46043df87be23021f0c3e11181111e2c988c087b30f64460443f8d1223021fac68311810fc634288c087cb1d1446043bd8eae23021d9c6f511810ec638a88c087531c4c46043938df223021c3c51f12e9011e11f804686f71b8428d436f8dde1e0a19cc5c1119904c61a58130851f0f2c147432d817e0fd203cc0790a850c4e37289ba85771ba421f42b189b6262a153c6ef199d05a61ce816884ff14bc2dd426184a611ba12ac6b906dd062e129818a82230e6408840d98c56036210dc32f070d079e192852283ab34746e641c1817e270a0d3c5cf03810656332846a82fb0e6c0d34105820a138a0a1c6fd120104fe31886a4827b137c45a406f80de22d208cc2c91ae101e606f897709fa1132025c04b1451008e69b8cbd0575004e0098023117d004e0098007116a09543fa402380260b2401188330cca03142b0885b000e22d409d80791a660d5409283350c6604644af893b09a218742e6826704a605f449c8d1d001e12bc246853502fe18c406181310a1e089a08cc2c9004e1e94011883301ae01e41aa833902161eec74d87f10026176c2a7893f184e34cc35f8721139a1b0c3ee8d7105d215ac303827f027a098415283d30232111203cc2c900461e9441980d7002608d426880790d7617242e387731a8101e61648023004e1e942a7883301ae004c11a84d1184e24fc2ed813f061a0b0c3b4821b0c0e273439b87210e0a01e209fc2c90046009c41980d7002608d42688c27127e0ba42ed8195027e0f0c1b082a7056201e430387050c6a1c82011c027000e22d400985db0592008c644835b125e1b0c11a84d106260ff41fb81e703aa17640a18a368627009c00388b50026008c64482c906b608d426886c31b460cb40f38312865b0b240098007116a008c19683e507f10cb619688b286a31624460432d8592001c45a801308b2243475286d7018a1adc644864b0cad004e45d80130d4222fa09fc2c9027a1a7c09f83c912450c6e3e688b485931a845f442c78a52230215dc55d0a9e0ef20ddc393068606ec1bd4291891205f212cc6191112096445a42878d42222212cc44704b1087e1ba82e703b106d647982de806f0d6c01b835483330c94312815282871c0c3908499027e0f243c38195101e208c1fe82bb03ba15a209fc6e108a904f634f8c6b13b620dc5e383f881930134538814b015e3872049cc7b1181008e06980c901ae03140138007045a1604226813f039e079c0ea8143027a06d41488351050e276c3b980930432087c21c800f0592008c0cc87070a7906663b982190872347410d8911043e216c43286330e0a3aec2b681990ad20b1c036881511421e342258b848047124c01142c9845a034c1d980070e421c1c38287f90922008e01188b2850f075401380130766001c40d88370d3e0a1c39086bd0e0e11942c184950922141c23188d4850f2094409828685771204241429180260ecc00383551a661afc40988250e420a1e24c8650836b0ecc2688917046a23046998bc7065904fe013822d0b0211341d983fd07f20ba409f814b011e06541e481b51182157c48b413f87660fe409d83ed069a08b42c083fd05d20c24069885b018a06c409f8195011231ac04b86650126105c21c806705220aec315825b13be0b042fa83a905160a1c36b844b010d0aee43d887708861172148c93b10e5024e30b88728047199406b83b31a6620d411a8463082e14c2009c01307660fc2009c013191218341484013876634dc00386bf0d860ce419b87210c96193c009835b01a61fe429c853b0046230415d8c7b0dea1a1416486ad0972247424686030461008e01383b306b6035c390869f13fa1ce41e4831b004e0ecc34f835b01ae1e9400387af1a5e20ac41b863f07fa023c0a2814b0046) (ReplayFast.packedGroup 6 0xb461da856703c2155469b884303ba0ff418583691139026e22c84bf013616ca0a1c3df07c2021c262821306a2050a04fc18105a2027a097c12f09190b4607e852b09e1027e45d809f002a367c0458898813f0604458801511760e5c049852b013e227407e83b503c2155469b835d05a20c2c2b3836986d2260a168c3b51a6e2e44168409f81fa0e4c04f4397802a0e1e45d836d811622221b4c1d3078605d2168c1e107fa0fdc0e983bf078211bc183805f0765060645a801503020b1c4a24181830206fe61188be830322d42b2801481370dc425f81bf030a0d4404d821307ea123456c866b094d029e03d838709ae14743c58283091a0ec40c085b7014e0612141c3a907ea16ea109c4df1da9050e2c1846b07620ea41f0814283ef11741a88b691012084a0dcc0fd09e104be2e981b8802b07dc43a8015107a004c437812f08f9081e22681b883ef005445887cd116a04bc45d87cd006f00dc444412f812604ba01bc2c9047e004c52f8036825f040c2788283068a08f44d68bfd0b5e07dc1038233025d0a0e0498371097e11640fb82070b66021c1a8814f887e137c0a1c2d513f104be25b8142802b005408e88be802b005445a80b18406024c1b8813e80e7024c1b640658ac61c14195401590e622c41018093002a14bc1b64015917602c407a8015046a09041b4839700ca177c44e88b30dce193c38d83af05a1019644e80931176103c4594015816203d409d88bb029e19343278065002a39d445040158c9e193409d841b1c0629e42a985e90b8a0d7c38f87eb0f762004039830b061a0a0c259801508b60df4224812f015e30b2032c8bb1166024c20d85e90aa60d7c400842700e60c3403284b3054a118a0a7ca7d116502c604988bb040610a4327842f047e178c2ef8241111a053c2608ab901621c6c363874303df01ec0f7442f91120b243ec4429917610a411f888888531c6447c85511111103e1ae85530ac6103a213c35d0aa6158c38f840e829f1b04267814f085d103e373841b14fa38e455885e5046a09041d986c31496312c057851908dd0fa624e819e86330e6c519427f86322da422e827e87ab01ec5af422b8456175a1e3c40f07ba0c7a09fc52b01ee04fa1dec6730a1d065e190819687470d442c04389877a308a1b1c3e50b710ab66ae828f055904e60d680450272192c1b18285018a29cc081428f851e14121b1c04d082e22ac6f1845f05c608d440341399416158409c853d05090d7633a805f07e10d1608185e1050a116429e434380ea0682196c6e707a90c8e5e781f5040a341217cc205010d05961ef83888287021c5b4816480b322c409e802d0026050c42188bb1cb2126438180270c660164295854f16561d720a1c935091222c409e801309ae210c2908ca880b30b2404580f709f6105c02c82c910e628ac0a1889c812f22346cf88990e061b8422187670afe15ec66e865b0c0a182c3d1811b112a171c17883bf110e0cb4437804d18c21e9c24784291306025c5fa42d989722c92114c887045220fa155c20912990a865a7864f06450a361ec839308dd0a1e2e782530935067e1d9859105ea067a138c0f506d109761fe82c31245085e3148431135d045e0268113022e046c1558807135635720f2c07b090106ee02a834507da001c45a8cc702760d1c40f899903760a7c5fe41bb80aa21cc00388b5068a0d1c0078cc71c7a22ec40f84331156266420b8325068a0b8c68b864b150a0a320dcc3b308960ea4124861a836f18442dd844c835f0ccc5ac8412833f0fc45ac846e831b0f6422a841281e701c407981a082e30e4c1ec81ba82db273c0d0402d805a22fa0a2c013059208fc52f8b61006f00dc6fa8144805b00b4143413f8a7a11c2068c0f71101016e42180558026222201ac2c9145500ce444887305920152016c8bf006600b402d813d006a040c09f816d0e5208f427c84f5115603420b6c6d50da612da09fc72b0e5a2e4426a80d18b62068201ac13d0206034442180350e561b543698b91026f0d8c27c81630a7900d609e803509b2197a01ac10309f213d425088ab087a068401a816306d103460f5813b027a040c1f683fb06120a1445581a1033e06e410b80830cd21cac3878940818f281c3c887fd05b2255c2ff82a08183227402288b680b700b401988bf027a016c45980c9047a367c0f283f90182210c73a889d008a217c45b40c183ca0634538405b9b3e079437083f907f603040d7889d036e06b41478922805b00cc45f805b1b0e00b409e88b310e6031c064c0fd0bba210a063c343077e0d9c73a82351086077402680d118062eac538814b04da0c34063810f13362f1c1388772805b0f141e483c7027a040c6c383431cea0d8c1b38843046a22cc4398d9f175607ac016830d0a6a13f4064405b8ed6361a019c0330ed622fc019805b1b3e04f437088bb0b8220141d1884303d6361c1fd8da3026e040c2d587f4826f20141d18843053e22740d681eb07f606dc491405b9b3e04f43b5805b026e210a02dcd8703d6189c1fd8309100a016c0628cc706ba053455083e880b707ac1fd83090276189c37083ed00b605c400783470945016e02d825d05820d9c136833506ea2272019c8bf027e04f434b872b0c96116445d803307da13c41348cc7191a25ec279816d082e2a142ca413f917e00cc421813d03d6)))) (q (q (q (ReplayFast.packedGroup 6 0x18609d8061053e08fc1d587850112073c0fa82050812021c1ec8393087e22d4235828d0daa0ec41d4810f0b2e123452988b281130ca41ec8b5a80c32d6403081cf03ea08142008087087e11ac2b785a7095202241cc8872811308140fa8087087e0ca45ac86ad0cd6137c200846b027622741d5848d020a0c742238451116606fc45b406186522d6420883bf07b21644439889d0462022403688c500c209ec45981650952064c0a041058c4a056200fc17d000e005400f8561020a210a08fcb59022f0ca408f410596b2079200fc84311760db4444800716b222ec0ff801502fa001c1cd889d047e08c41ac804f020a17ac00f8559194a0632082c8bb03fe08fc1ac80c5000e0a7c325894d000e16441ed83ff030601b42458940812308fc0484085820a045c042828d025611aa0ffc38703fd084e21f86a883ff001c1098b5903fd084e4218007074a21ca0ffc1e5023e0c8441e41f7820607fa0f2c11f009e0f1a0d7ca4b0bcd050619b88c5125a225c0a081491222203436582f10545050611d811b022602dc085881b0fd60d4c224814108c1064e06281a083230ecc2e9844b0c25063647d8513101902464f3809082fb05f445f4183800e0f742c8831f00da060a0bec389000d05c60b8889c82c707d417c415987e22d640fa8205063e0fa2095c6d5076229dc2cb411f881a10541028590822f10fc082c39b07b20e4c4aa81af0256021a071c0f7023d02be4fb82c48143207c2e540278b82284c2f28235082e38d2011c1171185001e6ca88bf116200540138007116a06ec009813b004615840824027917e22c401180151176186442180270ac2028427088a911120b2438d846d07dd028642184e102b20b242a88721048615742a786bb0e0a147a013c8430ac222a401380cb1111009e42185611152138444482c9147e179420b84730a4234dc16480270e421afc1ab86bd0aa2090c2ae854f053e1fdc3fe87970fc2028407180af062a141c2d0857707fa0fe417483d281431b9c2a7848510621ddc40e87f70f7a1e5c1af82c90aa224bc11d83371a7a32f451f824301c602840b1842305d211a412e8281054e16120b1c3f3043d05662b0813791522222065c71f0e36032a097cb71034a2db208bc193118d008e6ca802310e5043e02688691805008e45f802301cb158400a4023804622c400388b5002a06ec45d813b00aa040c0c28367072608d408781eb000e0394326864f022e0ff41fc8c6b0a9e0c2c5e28d7f1305045e00381eb0e3e0392087c1bb06ce08d445d81eb009a300c0a5826d021e0e441df83f90e3e1e6414240e58a9e17ac2f3855d0b862cec00c407183d6001c009804d14e2052c089811704820392011c873117e210c0c880231d1a05f2011c843032222c40be8015117601c41da802280e322ec00a8071004503e63e880fd047a13c427c852d115603e40d0823302c609c207cc0fd09e214b411e81368047008c44e407181fa2e9407c897b00e213c40b181a081f322743e880fd047a22ec00a836701f208d400780ad03ca192c09788b30a5a32fc4db8417085612342f483a9031904be45d845313ce259c0b1852102b20d0c226898f02fe04ba0f2c5e7183617ac2a784f50b86106429688b2832322c40be80151176138444482c9047e1544326864f12860d6c6cc854f0676007c3fe856103210676416888a831b16fc2e083b30db905f630c8014804734ec011415f80fe07920a7c32101cd005600a845502be053c235843f03fa25320a7c45508ba0d4418f841103fa16b40a741698aca22d20afc01508aa0f742c88211028713142dc84c506a20f94109412b825605f414c83491c25047622a8871107a026e1c983d90736083c04d40e784121042053c06d03420674073815f0eca138a04fc11b11d62b8a04dc18d063e117409589d90b0101ce1948b50802b047404d88b1013e01cc00a81430276015404980a70276095c055889c828722c404f81bb002604ec0398015020b2224058c76b0309026e45f88b1013e01cc00a813b020a02c4049809a820b04ec14f80b1076a077450682fd07fa0f0445989230126029c024876c81630dac0dd801302760614444409f908600540fb809f111201cc45d80b1115a022c1ce852b01ee05a46608104816322c403988bb028602c204fc8bf111222c445d809f016201ca0c2c103094501ce08e807282cb0fc431286ae80e701cc06fc31b116101ce45d8015116222fc0398093116a1594292807b040616da039c093116a001c42188b5049a22fc2b288a911120b2403980df02ca192c0c2836f1165093612688be80e7080c2978072849b159445488890592143469b855302ca192c32782a9030a0a2c1b7824d11410a2e452824d90ca04620b2c50d16e21c842b180b708c904161c981648157041405583931302372a0fbc24d002905961458164837f009c19b8aad065a046c1df826d08d61d044df418587e225c20c0c027069e1c743634015802a21ca0a1c3b50e49027e1da892f0ace046406680b70aaa34dc3fb4015802a027c16388be813f06fc00ac09311760054458809f05a20e4c0c286e307e2050c0c041859162027c45d8015076a0b4442181dd07fa0c3418583930ace0fe41df85551a6e060433a83f10b82181c4c182a506c1060604f8181002a11bc23582f508ba07dc33684bd0309) (ReplayFast.packedGroup 6 0xcc19b88c5035a0114370803706f6007c045854f0aba1c7c0978a4b047602dc01e408b8066001c002811301ca0f2c406401f866e001c45d837b006623140d6854f0aba1c7c0d2812f0476007a023c89d000e1b8401188bb0066011402382770842101450c8e69180619dc11c854f0aba24aa023c0470116040c444408b8046011c0038033035a011444488b706520a1456884171166013409c845f1bc607d41028b8512ad011e01188bb006608fc6c0889d162a288c2a7855d0e3e06ba01ec7751a4d007e0198007007a044c0a3880d029207a400f403d806e22ec525810d0bc9008e4218023009e0e6c023809e8047210c04f8023113a001c019804f01ee011405d80e310e5008e04f802301ee0fb401e88bb01222272011c023013e210c030c04f0736011e07b832902ca102a011c023013e210c02780f70342011c45583e6808f03dc29685ab01a1008e4218047113a001c0198045004622dc02780f7006601840034023804600ca023c843011600cc0038037009e011c47388f101ee0186290806102d9011e045889d013e011c06dc0f91111011e04f80f7009e011c22980bb916e14840b6404791762c5419b80bb0e3e011a05dc52d0a42235204fc0371169022e0198007008a227201bc00709c204f44588b7b006e22fa01ec2af111100de2ac8033806622d4003803d006d012613180ff06cd00f62e4808b04121d7c0458209007a0804444403d807a022c10480331d0d00f60038033027a22c4024808b041200f43af8888809300f40248d9f1106022c5bb8329093e210c06d820909de104400388bb013e163c2ea84bf0b12086c2dc83051012162c1f5409f9b3e192c24c821b11ba106c57684eb0476090c26684cf048d00f601e808b020a21ca045c033116a159403e803c80b319d44fc40499b3e226201ec007006f12ac019c08b006e03e401e88bb013e0a7c270813f08a600ca01bc0370176116404f80070092210c0dd803d00b222ec14f808b0e32040c0c2823d17fa0a1411a8263082e27542f4843d0dfa16fc2438489092a1b7205dc08b0bc200de45d803d0116027c27080368117016401e808b0a5602ea045c059007a012408780071176022c0dc819d1416159c3268c8703c2155445d8007130613a40e98174821f00f402c80bb800e210c45d89c5013f0124458405b80b6222a045c8bb076a06e40ce4059813e012602c8049013a04fa02cc049174614ac44485a307420752024c08b0176012402c88bb01160db405d404981160124074c4ed11110126421889d021e147401e807d01d222cc45b804d0092046c0c340e9821e147401e83ed18620744074811b149a22ca074c0e911a9043e1c3803d07da13c40628c3103a222cc074c8bb000e1b841478c43009a293408982ac817722241048344811722ec045810f1176022c07488430652082401e88b301762ddc06280e702cb06840368b0281d322ec01e829f01160ca4104834d07562ddc20a40bb917608fc1ac88bb047e1b0c5d58c0314e237d4173883513d1027e0038095805a22c203ec1fb117d016622c8269021e2ddc194837103aa07f4108825105960b6c16e866b00ed012602c811b1176001c37087031a6e159c2aa809f06be1d740248b4f0de63084179837280b3046c45d80070dc217042218909054e0254285827d0cee0a8201ec873000e22ec19280bb0dc20594295803d0c5e018c074847f0882105c215843302de077c00780eb00fa0164105407d82ca00f403e888882df17044ea823514b20b0201ec1650a56172401e8889117620b409fc203027d059600380bb108617240b2816f116206ec058c0b11162361c5064165817605920b7c1591111059649081599086004c45840bb8c1202ea067c6590d0225c205dc0bb1232222205dc5c9108602ec508889c8177001c3708b770f96053c10483bf15d235a42b785b70a3a22da05ac00711760cdc46286e10b820dec2a7855d0e3e284c0d285e5047622e40868677022629fc6ef4023916a156445a8007027a008c05a888316f621d205acc8f064a233c445866904ae156c1de89ed0e55008e0118872815f15bc3b340238046001c09e80af0ab622741cc8165064502be35088ce8047001c09e88bb066e1a6c011841b0ab6252c067823b015e1dcc3ea8843077635ca057c55b116205940cb4023866e22ec003869b027a1b84011884301b6156c5ae81ad125a155c2a6823b077602ec05a87d50b860ebc05b4023800e011409e80af00460e945bd819911e205bc46e40af800e01141928159074a0dac19288b300c618bc057840d02cb003445f41599176170400386e1027a233c46188c70cd20034031862f0a4e14cc33a865b0c0e110413682950581050617f8490807b00f407e8cc081c70e94071412b8dda308457440e3809e038a087cb7704120dc2082cb77073e0cbc2c940bb8eee24ac3d48177017502e605c814681cb39a408982810d9614fa06bc6e1066e08dc511838e80c309ac0728510803f0f2c4b0401581de003a003c007003e00545ac8170802b018400a80d702fa000400340e58a8a066a06bc17d002a158400a800702fa007c06b855903ee21e456b80ed01fe240a06bc39f10e501860be8015003e001c42185590b4625ec55288b4803f222400f80e502f9007e003811f002a05f400f88bb00c2001a044c0d7025d)) (q (ReplayFast.packedGroup 6 0xa074cebb00050396758800281c72e0400140db91fa000a068c005104d033e544800281972d5400140c793be000a05dc005131102e632e8002816f17dc00140b58bda000a059c6290005028621a8002813f19c40014099886e000a04ac5ef0005024621c8002811f17cc001408b8bea000a044c5f9000501e62fd800280e31744001406b8b9e000a02dc6650005014e315800280a310b4001404b8862000a023c62d0005010e1988002807b0714249403b80061bf42e6861d0522257c332844d15161a740b9897901d6049c4c78547091900de22a83b1074500ce0018111073201e200cc0fd003100b613c88b0804f000c1d985cd0c3a19941f884d105220bdc309402387620d4426c81608043000c132810317f9007e444801b928e000a00bc0030206005a00cc003002f1b7c0788a8d1c7a003a006c003045a2ddc30e86650652045435440078006173430e829107660fc45ac819f05ea184c308848301060ccc2b68297089a111c0c740058bb6000e0028033000e000c2b0802c800b22c45bd88bf00661584001c017000e000c38c80948007005c00380210006001472c8018800b001401b80db1169001600c8003117600dc45a884303762224081823d06ce08d43d64003802e008401d80170042006400d8003006e22d400680170042001400c80070e06000c1b588431baa22ec019800703d6193c326854f0e3e1fdc6138b2f1c2e1e7c0478a311c3d001600c80170042001400dc71f000e22ec0198c871a762cbc70b400d90e601ac4444005800622241ca8872800700dc00b88b5000e000c38c802d13d60034334888b0e5603e436a8184800700cc0038037002e22d445d80210006006c00288b1004639642ae884301f2221c21086770079001600d88bb0006170400b80210066001c01b88b5000a007c72c8843113e011446385e50a4211d2002c005108604dc43940058006006c01380170042001c3708037116a04ec0dd8185110e0f1400286770f45009e45d8017006e22d44458103004d006e45d8003002e0084326864f003622c444e803d800e083401988bb078a2ecc7068baf009632ba011c017117600dc0038033028a22d409d81bb030a221c0228d4b0809006e00b80210076001c00b801b1086008445d864f0c9a000c38180330dc221cc00c88a9110e0f143988dd506be076438f83f8803722ec00b80210c9a000c01b88b50276007c00c81bb030a00144434019802e22c2001c007002e008438180330dc222ec01b88b5000622c400c8c1b1cb2153c011884301f2221c1e280450f4627f4448856f0af21684290801b07f611cc185830d082e031a011c8bb002e001c0198037116a04ec0dd8185110e0f140228bbf17c615bc038801a8033005c00188b10042227445d864f0c9a001c3708033078a1e8c3988c9d10521fdc272827305de0cfc6058a1c8007006400b80031086008c01088b11cb2001a011c007002e008438180330dc222ec01b88b510e622a44458887078a011444885210a9e15742398bbf082e16843d1877d05d60fea001c017004200dc45a813b003e000c0dd81850276016a001c017003e000c44f4019802e00840038033095e192c00c88430076005c0108007006612bc370887312e222a433a888b1346221a010c007005a233a00cc64b002e22ec326864f003e006443988bb000e1c0c01986e112e219d43d185d70ece0acc3fb87ed089237842618d25113d007e009801f113d00663258873000e1b8401b88b50066033c19289710cea175c6ef856f0036040c11e80a1044622ac0f1401796f622fc01b88b50046005c00c8021117600cc11f854f0076022460f402185f6222200dc8910a22223200cc0170032006c01183ed06d622ec00380330b821b84381854f0aba00ec3908a130672069411d818100a600843b38ae91c6219dc1e7403b806615742a780070e0600dc45d864d01961c7c23687f68037008c00b801b10e500860198007006e15d42d080b900a1006e1cc83230ad20d045818407018a150a00cc0e9002f027c45f8047007a005c42c8871073e221a00bc023008e00f41f6803b000a22ec2e080070e061b843268d370cee190450983390c0e088412283b90f6a1f5a002c0330aba153c45d85c1000e011438186e1006e1ddc3fb835f0fce1fb400280210d8e0cf419f8773002e107c021801b13a9005e45d80070066011401b8445003209544ea8017029500ee1f68023008e00f40014021838602cc0a340058066001c0f485a10255000e019854f0aba001c45d80450e061b8401b80210c9a1c7c3ae87f70b3e16843f387ed0892000c00c8de10985000e3fe87cf0f821ee43fb80070dc21c0c45d875d000a000c36185e9002e006e00e814c8007001c37080030796199c3d140038006001c01988bb035a1b8470b8281061e00ec1bc809900360532002c007006622ec38186e1006e022c1228005043a20ba045c00711761b842f4837d0d8617140898e6905020f2c1bb4021800e00cc0d680450dc2282c1dc87d50fae1f4c01087ed0eee11246f0878d184219e43d14021806e22ec3ea87d70fce1ddc2e18c990bce0084212403d8046227400fc00700661c0c37088bb006e01140d68337118a007c2e080b50d8e0dec2a7855d0196284c0d2823b00a2044c73481470d9609f42d089830cee1d9a00fc8bb000e) (ReplayFast.packedGroup 6 0x1c00d88890066237445688530b32220c11b8a230cf62cc47078277156a1cdc16188108067222444e83ed0065027604e88b4803f0694029801e813b1ccc04e8889065e014c02783a5113a0d941df88fb04da069415f409d8e66014c012c007065e006c02d8111034a0b8c04882dd00da23cc03382c08037054445f801b013e027200dc02502d2006a012c09f08b20094025c0a101f1009600380e508a2027c00d845902da012c0c3813f09b6041c0128479096a069c24640a18312331a018c52d009602cc018409f917e158400dc01b016602d203cc31f0426021a024c0cb0db201c4024800e808f016c05980fd00f1006e5c6801a8067210c01988728037006c45a402d834a011c04f802c8067001c3718a23046e09dc02f8b311c1e39a40d481b102161dcc3ed81250cee0f4200dc0330a46006a028c0070dc60aec3598a408037012c00d403380e206340a4402980d6123200dc4f90dae136468e8199034e0b52003c151003600a452780290036001c18d80cf116100a60288007005200cc05b409582f6042457d4051812a00a6014805100361ccc0fc402980a2006c44488bf009e00a4079839b07da1bf405e8317064e05e46e38db2811f156c442405180a2023c45f4051800e0c6c02888b080f3003c013c0a1035a01e200dc0271b3e006a065c34701da0682047c5650051006e00d8889011e22fc065800709b9032e1db8b170051007e02d801e817336bc096408f804e023c05bc0b9027202da05cc3f10126016c112408f800e023c01380b9005222fc104875e8183107407089b0817311ec01388990e06082409c8b770652016c2088b050d5101ce1048b7700e5023e047800700de222a05acb77097e0ca402d86b080a3009c0288209000e0a6a028c02700a202d205bc0b7028e0fc4049817105e902de1d9814707e2024c0db40b587e2024c0b7405180a2025600388b100df23e4037408f916201a6164806e80a3009c104888900521d5445f403384b222c2016c05100f1009e0a880268053001c45a4027800e186200fc0cb00270854171400d821a13d4273806902d5001e0a8800700520ecc0a383f10272074402d817711ea184417a819903a6004c0074007803e00a40068147000e009c29584bb026e00cc118885106ae08d406284570059009e0148137027a009a01dc3510b6d00ce006852d0c460514060818d035a136400780eb030900a6014800d007605dc0c681ca801b025400681750066036c1a48293031a06ac15a85948067051c0cf81990dfa3474007834b03010036006884280271bf40a3817d011e02dc226400d803e004c01988b1069a0032019c843003e004c4588033117d00f61a584d7017204cc6f5803d018500ce02d80328153024408081d68067158405a8095006614d422686fd028e04e40e88979025e123407789b68067025405a8033015102e600780ef0262075a054c6fd028e04e40e881770152023c0c68681133202de09880e88067051c0cc817300661bf409c8177011e08d40c6899910e604cc4598c0304da100a05ac8bf028a06b40c6817d0172027c06b409582a2025445f400796b20fc40b78006812b1c640bb80950052051c09c81d10126030417a8476812b227400f8337005205dc11a892d06aa06340d680c5076e02d405b80c1012a075a060c1a5028e202404780e90752112c1248190816f34741d889b7001e14d40bf84470a9502d60d6818d1a3a012c27c402d816e051c27d84f501d202d426b82068053007c014802d115a00d4467402d8226007c0148129097600b411880c0805b00b444f814703be02440ac8a0b16c2192c0cd887082b314ac0a380f70a72115c36d86d31a3a041405b88090a6104a60148113003e04a444f85610a52001445241298052007c45882c904f1044e00f8159005300a445f40c1846a06340d68d1d163a14e2022c045010102de05b811301d1020607b8863116d003609b800c8053030400f889d069a051c09e805b02ee04dc0cc818d001a003c2b08045009e22dc07585210c6204a458589b702ce124c040802883bf277404440d79a3a012c246800f02da158407784f88183007c1a68137001a035c31880c081af05dc0c68139028e016c0478999015a0d3409b800d027a089c220889d108621cc4598e5301ad03260648bfc8007350c00141d993ae000a0eac2170005074e1438002800b001411541d18522000a0e3ca2d0005069e0d38002838b08b400141c38b4a000a0dfc2d7000500c6018800283730b9400141898312000a0d7c24f0005062e0c58002805300a400141ad84ce000a0d2c25b000506865468002833f19bc001419d84ca000a0cac1950005066e18880028247048c00141999516000a0c9c8af0005063e1308002831b094c00141878d2a000a0a8c151000506166fc800283070e1400140d981b2000a0c0c38d000505f630f800282ef13440014175894a000a0b8c38b000505be512800282db13fc0014165800a27320b0c0050705052e14480028293242c00141478b9a000a052c0a5000505164228002827f3a94001413d92be000a09cc61d000504de49d8002825f1a74001412b800a15aa093c25f0005046e0f38002822b2d2c00141138caa000a088c6170005043e0e38002821b269400141058562000a07fc4b1000503f6176800281f3180400140f19192))) (q (q (ReplayFast.packedGroup 6 0xa41ee81430b2100a601b83b70036083c22a8039007e2284194803b0cea010c2b7807b00522292021c565114614ac2db403b80b611ac356835108ba00ea01fc00700be19d4235835108ba20244fc803b898a12e404382f5091a01ac1664039803e083c09d8455023a016c58b88790a5600ec336848d07ea0ea40d382cf12d2003a01bc20f08aa045c01f859107b6029a00fc20f08aa014c1d2801f15e100ce00386e308860adc12a837507c60efc36084ad08d50056001807d0006002c00a8033006e010c003801b07260f6422a844f1166210c00383b701a61e94026835b06ae00e435f85550e4222dc2b3831310c9010e005803300060f6401fc455055500de0058003006600dc1c983d9002a20fc003801b111a013422a844f10120ca407380391122110c63084a90d5a19d421f802903fa15bc2dc40398b5201ec0af80d50da62e5a019c01b0006002c00a829f08aa0eac01c8007003611542278117076e08c4428835701a603346d78847108200cc2d482770b8e0f8c45b4039800e223441f888704ee355c1ae8811112216ec18482d905e9007e19784550b2213141b186ae802b000c005887300b61154029811b032a0694262859100f2117424086d10115002e001807d002a002c001801f11120edc2b285550ace001c50587030dc60ca40688633007208c41ab88b5018a14ac08284f48073010c18c401f800e1c0c3718889000e2ddc194803901ce08c4580889c802b0054001807c802b001c00a801b003e002c38186e3008a0edc5058555093203440958165062618dc3d18739108e176401f857f0a06076c3bc4045800e002c14f87030dc6000c039803996ee0ca402180e6802b001c00d801f00161b8c001888d107e110c00a8c610952001c5bb87030036016c194804301ce1ab42b28675012d007e01c88890016000c028800700361c0c371844f16ee0ca402180e7076e15942aa88b71416007c0b2850910921ce42b78e6c803f01340698a71039e007a021c05b16ee0efc1eb8b030e76131402c403980a222240058003000e2ddc1948039077e039c20883b70aaa073c5058ec302ca167201cc0071662227200fc2bd1d0d002e001800b0c1221ca00ac00700361b8c446883f110e110c6a881f104521cdc04b400b800e000c00d801f0016010c02783b7002a21dc50583130aaa159c06840158652016c0018b770036014c088811b034a284435484c5002a02e426e4015800e02440df8067075a1242005c01b111a21bc0058014803f001c0018b7700b60ca401c820f008a21ec02981a5017e0e94354801f082501161078b770a4a21cc003832900b6006c2278053032a069405f83a50d52054c3a8804508260afc02e800f09ae191411740399112010c001801b00722354005887a809f367c00d88dd0016220a01cc0070086000c6cf801b089e013c0058883107a1c0c1db856514161f2c2aa887910e2059428e80af1cd9002e003832900b62ddc02981110236069435481b9082e12a426284630072031c160839911e60c0c14e82df001601da027cb771b3e006c46e884710ee0edc069811b025a0d5c262859b1141010e0018025802a21ca00fc1bf00b900565bb811b098a014c0cb814f16060092001c003002a0e22001c0150006007c00383d9073602fc5ac8084803f00540018733003d00ce0038e1500be20ac0d4867e803f2224003889d0462013c5ac801f065210441df894910e5007e0038b5900360e94029832f0826028c1fa805c8007006c00a800309c214dc019801f008622246dd8565011a334c4294043800e0e4c1ec801b089e2d6402d8329082208140fa8163087e0a34356846b0daa1b4c1d884c70b2e062c28b8075026603fc00740338006138404780608007006c019801500062224046888516b2010c038408d8ac22372021c05b00360e6402981a50236010c0c984c68067005400183d916b2016c1948411039e058c21f86ad05c211aa001c01b002a00cc030888506fe2d64194800300e336ec66988428007016c02981a50236064c354808b098e10fc001895880c3005408f83ab00a60096012801e8067006c46988dd108e22842b0800110ee02ec012401582a200540198889117e0fb42b0804f19150116003801b074a014c19781a50222016c15f8215036900ce444801509c2007c02884e10536210c43981cf0b0d007e00d801e8053001c37586c1054d00560a888b500660054003801b0736113c4bf80610ac2237423388f0802b0114444801b013e00cc0228873002a00a2036c0e30919014600d88b28053006c29a805b06520dac054826f00e20d240c680db01c6062c4a08089091a01b420b89b7010e03140d18843000e006c1f68bad00522374478804d0f4d00a602888b6802b005437f84d700b60ca40464015803602a400a8028811b01c41a4818d0386038c0c582e3092a058c03685490a822c0c0438135039900f6038818d011500a600386ff09ae113c05481d7001e02640b9803d026637ac01485450185011600d8045003f0cbc00f4045803600cc05f839900a60cbc0e08007034a0444063805b037e0244033849116e500ce0a88733000e00cc09d809d00360fb4444804511ce234c4518879166209dc02f8737079a0f2c33b854f0aba02346f48982808b011444e4033813a00ca04fc56111ba214c66988828067) (ReplayFast.packedGroup 6 0x240498015015a21cc459815710fa158c3b9846500520caa00bc003000e002c12c800d00120094049801d089e005400c8017006e22b200bc00700060014006800b04b2009400e844f00320024049801511120b24371855310e6007c45088a5002e03040ab80648033004c292807f0ea1005600181110b6a046a006c00300020034008c1751b3e19a400c400d8006001c00280110016096400680c50dc6008c4448069059200742278027002a220c2ea88f10996110c375853b012a254c40d4015804600ac43940118016003400882c9018a24bc44e401180060034008800b04b2221c4378025003d00460298013000e016c0d2832502ba23cc16e400d8006000402d8021000e001400d800d00460dac37180150016004410c802511120b2400e844f10e6009c01585d511e2132c22186eb15f61434016c0c1005900ae00282c913c200aa00ec0130126016c13f81228023001c002801b00160034011801506d61b8c0078011003a113c012802711120b24439802b0baa23c4265844302ae1bac57d850d005b06cc090402b800a001c164850d0aa622cc0ab877b0ee6158c3fe846500531c8418988b6804f004c29283d4804b000c03740238026014c0aa400d8006000402d800d004305d46cf801984b20e04445400d801a005400c8873003e227200cc003002a01bc0008005000e004c1d3888b0abe21d444f80191632383c1018b3c803f001c049803f077e2cc4444401d80b602cc01340198026000400385250a5e222c43a889f1186231c19b8e50802b000c30c400d8006016c02981a5064a04440068015001e16d408d86ab0126006400e802d00d900760018007042a10ec16f84890281006600180070026121c245843b0922018c0d740158026001c0d28057005e06d4160400d800a000400182591be1001645a800380260064009800700060714227800b000a031407b80fb01d600346cf80dd11122d842d4801503b21b8c2958357066a1afc1ad8235014a071c007801d003e22b42aa8016803f004c001852b038e0e4c01181c90305005e00380171149007645082f507261b7200ac001002622240018d9f037a0012006c0031b3e0004009801b000e001407b800b01ba03ac07d80c50dc6000c27081c5089e003400a888310ee0d5c0de86bf10e215542b98017888604aa00ac013000a03dc00580dd01d6031427080150afa036449788ac802b004c029800501ee002c06e80eb01f6076406283570d7e1c841ad864b046a022a006c86f02c2003c02d803c800b004c00181c5001a0a7c22b852b12d204345c884fb198227cc00780e9000a004c32c80030a56062c0c782cf092e1a4434985bc800b00041d38004801b21cc00680070026052c459800308ae14ac4b4810d0a0213ec27a8cc1001e0c5420b80e90992092c221845b0dd607b4254856f0a2900360058889023208d40038013066e000c22b86e30a5625a408684fb1982003c07481ed092e0ae40d540058026000c29589690a020032001c01f0006158400b40038026000c2b080f6800715840018005000e1b8c01084430ae2394c005801d196e001c22186e30256005435e85770dd5007600386e30ae21c0c2eb820d148215d40958677079231fa002c0810025000e2b0800b0006006c00380050e32138437188b70042110c2b8802510de17c409586bf19120d5400e8d6f0b1a1e4a012c0070886016c02983250222069420b808b08b616fc25486cd054d008600980311165001600380130062113c02d807f09ae14840208751136e13dc00780e907ea0ea4167400380021c642578021000e004c0188003089e21bc01a800509a621c2010c001000621d200dc13b0027002c009831a802b001c22186e302561aec38282a707c609d418340139086054445f80250026006c0ce800b0376005445988730bba0d9a00ac0070016008401280150026006c506844f0b52067405588b3000e0ed42aa86e3116e22742218621025500960a887330043004c081800b034206ec421401f82a222fa00dc4590095005600080df0002002c4218015038a006c009802103ba007c062814d10e60134459401f8376068200dc0150b920004421800b0376004c3b580b0802b0004009801b003e00540ce81d502a223740648882802b00040a88014803f000400d8151119d006e00080130ac200840008719002b12bc001401390860154005c0011161000e003805300b6046c08881a5064a043c04c81bf0d52131c04184908003000c06780130002002c6644001913a001c005801500be09dc33a800108aa0144019800b1086001c46d8235003622da000c01500160004421401580160054439401b80b60ca416e82e3000e2d6400d844f0b520a0c10a811501120b4c36883db02bd00565ac832f00060e7c0938003073e006c0ad8ad68017323c44e800b000e007c02f8675002a000c0ce8b770a36016c19486ad05c612e403b802f0056022436c81a0803f007c4398003073e2b5c4d48003198e05a200fc025002b1584005c0030092067400d801700b60ca400540138602000a005c0130111000e001800b002a007c22a809a803f000c00a820f00161154014801f007607bc01c403b801600a41c488ac8073115400d8389006f001c46e8599110623c433a82770065007e001800b003e0052014c003002a002c444820f08aa)) (q (ReplayFast.packedGroup 2 0x32c4d6805b008e0224001800f01e2001c0798012801303d4009400783e6004a001c003042900162b280048003000c00080110006001c002801b002e0dac0058259001a02b400486e3004a024c00e8015089e222401382c90032220c2ea88f10996110c3758157005a2bea00cc007000a0b2400e844f004e) (ReplayFast.packedGroup 0 0xa888bf000a00040ce80090092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480233 : (runProg 6 (evenMask 217) (s2480233,get4 s2480233 0) p2480233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h29 h44 h46 h52 h58 h60 h64 h93 h94 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480233 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,Z796,Z1638,Z2607⟩,⟨⟨(R u71 Z320 71),Z3994,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z940 u3 3),(R u37 Z1875 37),(R u120 Z2833 120)⟩,⟨⟨Z484,Z4157,Z484,Z484⟩,(R u71 Z1172 71),Z2185,Z3105⟩,⟨(R (R Z649 u69 69) u93 93),Z1378,(R Z2404 u39 39),Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1729,Z2677⟩,⟨⟨(R u71 Z366 71),Z4038,(R u71 Z366 71),(R u71 Z366 71)⟩,Z971,(R u101 Z1937 101),(R u120 Z2903 120)⟩,⟨(R Z514 u3 3),(R u86 Z1219 86),Z2253,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z704 u94 94) u110 110),Z1432,(R u46 Z2439 46),Z3427⟩⟩,⟨⟨⟨Z155,Z3943,Z155,Z155⟩,Z880,Z1765,(R Z2722 u181 181)⟩,⟨⟨(R u65 Z424 65),(R (R Z4064 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1019,Z2055,(R u57 Z2926 57)⟩,⟨Z551,(R Z1256 u29 29),(R u101 Z2313 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z742 71),Z1558,(R u57 Z2490 57),Z3506⟩⟩,⟨⟨⟨Z186,Z3971,Z186,Z186⟩,Z906,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2790 120)⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,(R (R u86 Z1126 86) u94 94),Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z589,(R (R Z1336 u94 94) u122 122),(R u46 Z2345 46),(R u120 Z3305 120)⟩,⟨Z772,Z1598,Z2551,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,Z800,Z1651,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨Z334,(R (R Z4018 u29 29) u93 93),Z334,Z334⟩,Z947,(R u101 Z1892 101),(R u120 Z2841 120)⟩,⟨Z488,Z1182,(R (R Z2194 u44 44) u171 171),(R u57 Z3116 57)⟩,⟨(R u46 Z665 46),Z1389,Z2411,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),(R Z1737 u33 33),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z370 71),Z4044,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2011,(R u120 Z2907 120)⟩,⟨Z523,(R u120 (R u86 Z1223 86) 120),Z2260,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u7 Z713 7),(R Z1443 u124 124),Z2466,Z3446⟩⟩,⟨⟨⟨Z159,Z3951,Z159,Z159⟩,(R Z889 u22 22),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2748⟩,⟨⟨Z443,Z4072,Z443,Z443⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2064,(R u121 Z2935 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u121 Z1276 121),(R u101 Z2322 101),Z3259⟩,⟨(R u71 Z749 71),Z1563,(R u57 Z2503 57),Z3547⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3975,(R Z190 u67 67),(R Z190 u67 67)⟩,Z910,Z1848,(R u120 (R u86 Z2794 86) 120)⟩,⟨⟨Z469,Z4139,Z469,Z469⟩,(R u7 Z1137 7),(R u46 Z2135 46),(R u57 Z3010 57)⟩,⟨Z595,(R (R Z1340 u94 94) u122 122),(R u46 Z2351 46),Z3317⟩,⟨Z776,(R Z1603 u93 93),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3743,Z35,Z35⟩,Z804,(R Z1656 u94 94),Z2641⟩,⟨⟨(R u7 Z341 7),Z4026,(R u7 Z341 7),(R u7 Z341 7)⟩,Z954,(R u46 (R u37 Z1907 37) 46),(R u120 Z2890 120)⟩,⟨Z494,(R (R Z1205 u22 22) u56 56),Z2217,(R u121 Z3137 121)⟩,⟨Z680,Z1393,Z2418,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),Z1752,(R Z2697 u124 124)⟩,⟨⟨(R u1 Z395 1),(R (R Z4050 u29 29) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,Z997,(R (R Z2034 u39 39) u56 56),(R u120 Z2911 120)⟩,⟨Z531,(R u120 Z1227 120),(R Z2270 u124 124),Z3225⟩,⟨(R u7 Z722 7),Z1512,Z2480,Z3488⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3955,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u86 Z895 86),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z451,Z4078,Z451,Z451⟩,Z1062,(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨Z576,Z1296,(R u46 Z2333 46),Z3263⟩,⟨Z759,(R Z1577 u29 29),(R u121 Z2523 121),Z3557⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3982,(R u86 Z290 86),(R u86 Z290 86)⟩,Z921,Z1855,(R u86 Z2798 86)⟩,⟨⟨Z476,Z4145,Z476,Z476⟩,(R u7 Z1146 7),Z2158,(R u57 Z3014 57)⟩,⟨Z599,Z1358,Z2383,Z3321⟩,⟨Z780,Z1609,Z2586,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1724,Z2645⟩,⟨⟨(R Z360 u136 136),Z4032,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z966 u67 67),(R u46 (R u37 Z1913 37) 46),(R u120 Z2895 120)⟩,⟨Z500,(R u120 (R u86 Z1212 86) 120),Z2221,Z3158⟩,⟨(R Z700 u110 110),Z1425,(R Z2432 u103 103),Z3417⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z868,Z1758,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z402 1),(R (R Z4058 u29 29) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1004,(R u120 Z2051 120),(R u57 Z2922 57)⟩,⟨(R Z545 u67 67),(R u57 Z1244 57),Z2276,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z733 71),(R (R Z1521 u22 22) u29 29),(R Z2485 u110 110),Z3496⟩⟩,⟨⟨⟨Z182,Z3963,Z182,Z182⟩,(R u86 Z902 86),Z1831,(R u120 (R u86 Z2783 86) 120)⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,(R u86 Z1121 86),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨Z582,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 Z2341 46),(R u120 Z3298 120)⟩,⟨Z768,Z1586,(R Z2537 u97 97),Z3604⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3990,(R u7 Z304 7),(R u7 Z304 7)⟩,Z928,Z1866,Z2821⟩,⟨⟨Z480,Z4151,Z480,Z480⟩,(R u71 Z1163 71),(R (R Z2168 u110 110) u122 122),(R u121 Z3038 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1365 u28 28) u155 155),Z2392,Z3325⟩,⟨Z790,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,Z797,Z1639,Z2613⟩,⟨⟨(R u71 Z321 71),Z3997,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z943 u3 3),(R u37 Z1885 37),(R u120 Z2834 120)⟩,⟨⟨Z485,Z4160,Z485,Z485⟩,(R u71 Z1174 71),Z2188,(R u57 Z3106 57)⟩,⟨(R (R Z651 u69 69) u93 93),Z1384,(R Z2406 u39 39),Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z825 1),Z1732,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z367 71),Z4041,(R u71 Z367 71),(R u71 Z367 71)⟩,Z973,(R u101 Z1938 101),(R u120 Z2904 120)⟩,⟨(R Z515 u3 3),(R u86 Z1220 86),Z2254,Z3186⟩,⟨Z705,Z1434,Z2444,Z3430⟩⟩,⟨⟨⟨Z156,(R (R Z3944 u29 29) u93 93),Z156,Z156⟩,Z884,Z1773,(R u101 Z2736 101)⟩,⟨⟨Z436,Z4067,Z436,Z436⟩,Z1020,(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨Z557,(R u121 Z1265 121),(R u101 Z2316 101),Z3253⟩,⟨(R u71 Z745 71),Z1559,(R u57 Z2493 57),Z3519⟩⟩,⟨⟨⟨Z187,Z3972,Z187,Z187⟩,(R u86 Z907 86),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2791 120)⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,(R (R u86 Z1128 86) u94 94),(R u46 Z2122 46),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z591,(R (R Z1337 u94 94) u122 122),(R u46 Z2346 46),Z3306⟩,⟨Z773,(R Z1600 u93 93),Z2560,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,Z801,(R Z1653 u94 94),(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u7 Z337 7),Z4019,(R u7 Z337 7),(R u7 Z337 7)⟩,Z948,(R u101 Z1901 101),Z2843⟩,⟨Z490,Z1187,(R (R Z2195 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R u46 Z668 46),Z1390,Z2412,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z845 65),Z1749,(R u120 Z2686 120)⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2022,(R u120 Z2908 120)⟩,⟨Z525,(R u120 (R u86 Z1224 86) 120),Z2262,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R u7 Z714 7),(R Z1444 u124 124),Z2467,Z3449⟩⟩,⟨⟨⟨Z160,Z3952,Z160,Z160⟩,(R u86 Z891 86),Z1799,Z2753⟩,⟨⟨Z444,Z4073,Z444,Z444⟩,(R u86 Z1050 86),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 Z1277 121),(R Z2325 u110 110),Z3260⟩,⟨(R u71 Z751 71),Z1571,(R u57 Z2506 57),Z3548⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3978,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,Z914,Z1851,(R u120 (R u86 Z2795 86) 120)⟩,⟨⟨Z470,Z4140,Z470,Z470⟩,(R u7 Z1139 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨Z596,Z1341,(R u46 Z2353 46),Z3318⟩,⟨Z777,(R Z1605 u93 93),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3745,(R u1 Z36 1),(R u1 Z36 1)⟩,Z805,Z1657,Z2642⟩,⟨⟨(R u7 Z342 7),Z4027,(R u7 Z342 7),(R u7 Z342 7)⟩,Z958,(R u37 Z1908 37),(R u120 Z2891 120)⟩,⟨Z496,(R (R Z1206 u22 22) u56 56),Z2218,(R u121 Z3142 121)⟩,⟨Z683,Z1421,Z2420,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,Z859,Z1753,Z2700⟩,⟨⟨(R u1 Z396 1),(R (R Z4053 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,Z999,(R (R Z2035 u39 39) u56 56),(R u57 Z2919 57)⟩,⟨Z535,(R u120 Z1228 120),(R Z2273 u124 124),Z3226⟩,⟨(R u7 Z723 7),Z1513,(R Z2482 u110 110),Z3489⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3958,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u86 Z897 86),Z1818,(R (R Z2777 u22 22) u56 56)⟩,⟨⟨Z452,Z4105,Z452,Z452⟩,(R (R Z1075 u69 69) u93 93),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨Z577,Z1305,(R u46 Z2335 46),(R u120 Z3292 120)⟩,⟨Z761,(R Z1579 u29 29),(R u121 Z2525 121),Z3599⟩⟩,⟨⟨⟨Z291,(R (R Z3983 u29 29) u93 93),Z291,Z291⟩,Z922,Z1858,(R u86 Z2799 86)⟩,⟨⟨Z477,Z4146,Z477,Z477⟩,(R u7 Z1148 7),(R (R Z2164 u110 110) u122 122),(R u57 Z3015 57)⟩,⟨(R (R Z620 u5 5) u29 29),(R (R Z1362 u28 28) u155 155),Z2385,Z3322⟩,⟨Z785,Z1614,(R Z2588 u122 122),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3753,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z814 1),Z1726,Z2646⟩,⟨⟨(R u71 Z362 71),Z4033,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z967 u67 67),(R u101 Z1932 101),(R u120 Z2896 120)⟩,⟨Z503,Z1213,Z2222,(R u46 Z3166 46)⟩,⟨(R (R Z701 u94 94) u110 110),Z1426,(R Z2434 u103 103),Z3420⟩⟩,⟨⟨⟨Z152,Z3939,Z152,Z152⟩,Z873,(R Z1760 u97 97),(R u37 Z2712 37)⟩,⟨⟨(R Z410 u137 137),(R (R Z4059 u29 29) u93 93),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1008,Z2052,(R u57 Z2923 57)⟩,⟨Z546,(R u57 Z1245 57),(R u46 (R u37 Z2278 37) 46),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z736 71),(R (R Z1524 u22 22) u29 29),Z2486,Z3500⟩⟩,⟨⟨⟨Z183,(R (R Z3964 u29 29) u93 93),Z183,Z183⟩,(R u86 Z903 86),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2784⟩,⟨⟨Z456,Z4109,Z456,Z456⟩,(R (R u86 Z1123 86) u94 94),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨Z583,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u46 Z2342 46),(R u120 Z3299 120)⟩,⟨Z769,Z1588,Z2541,Z3608⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3991,(R u7 Z305 7),(R u7 Z305 7)⟩,Z932,Z1868,Z2824⟩,⟨⟨Z481,Z4152,Z481,Z481⟩,(R u71 Z1167 71),(R (R Z2169 u110 110) u122 122),(R u121 Z3039 121)⟩,⟨Z626,(R (R Z1366 u28 28) u155 155),Z2394,Z3327⟩,⟨Z791,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,Z798,Z1641,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R u71 Z330 71),Z3998,(R u71 Z330 71),(R u71 Z330 71)⟩,Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2837 120)⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u171 171),(R u57 Z3110 57)⟩,⟨Z652,Z1385,(R Z2408 u39 39),Z3376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z833 u145 145),(R Z1734 u33 33),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,Z976,(R u101 Z1941 101),(R u120 Z2905 120)⟩,⟨(R Z519 u3 3),(R u120 (R u86 Z1221 86) 120),Z2256,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u7 Z707 7),Z1437,(R u46 Z2450 46),Z3443⟩⟩,⟨⟨⟨Z157,Z3945,Z157,Z157⟩,(R Z885 u22 22),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2740 101)⟩,⟨⟨Z440,Z4070,Z440,Z440⟩,Z1021,(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1270 121),(R u101 Z2317 101),Z3257⟩,⟨(R u71 Z746 71),Z1560,(R u57 Z2497 57),Z3545⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3973,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u86 Z908 86),Z1846,(R u120 (R u86 Z2792 86) 120)⟩,⟨⟨Z465,Z4135,Z465,Z465⟩,Z1129,(R u46 Z2124 46),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z593,(R Z1338 u122 122),(R u46 Z2348 46),(R u120 Z3310 120)⟩,⟨Z774,(R Z1601 u93 93),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,Z802,(R Z1654 u94 94),(R Z2620 u179 179)⟩,⟨⟨(R u7 Z339 7),Z4022,(R u7 Z339 7),(R u7 Z339 7)⟩,Z950,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2850⟩,⟨Z491,Z1199,Z2198,(R u121 Z3132 121)⟩,⟨(R u46 Z671 46),Z1391,Z2414,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),Z1750,Z2689⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2026,(R u120 Z2909 120)⟩,⟨Z526,Z1225,Z2264,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u7 Z716 7),(R Z1445 u124 124),Z2470,Z3469⟩⟩,⟨⟨⟨Z161,Z3953,Z161,Z161⟩,Z892,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2758⟩,⟨⟨Z446,Z4074,Z446,Z446⟩,(R u86 Z1053 86),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1288,(R u46 Z2330 46),Z3261⟩,⟨Z754,Z1572,(R u121 Z2516 121),Z3550⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3979,(R u86 Z287 86),(R u86 Z287 86)⟩,Z917,Z1853,Z2796⟩,⟨⟨Z472,Z4141,Z472,Z472⟩,(R u7 Z1143 7),Z2145,(R u57 Z3012 57)⟩,⟨Z597,Z1353,(R u46 Z2354 46),Z3319⟩,⟨Z778,Z1606,Z2579,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3746,(R u1 Z37 1),(R u1 Z37 1)⟩,Z808,(R Z1658 u94 94),Z2643⟩,⟨⟨(R u7 Z343 7),Z4028,(R u7 Z343 7),(R u7 Z343 7)⟩,Z961,(R u46 (R u37 Z1910 37) 46),(R u120 Z2892 120)⟩,⟨Z497,(R u86 Z1209 86),Z2219,(R u121 Z3143 121)⟩,⟨Z689,Z1422,Z2427,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,Z1754,(R u37 Z2703 37)⟩,⟨⟨(R u1 Z398 1),(R (R Z4056 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1000,Z2048,(R u57 Z2920 57)⟩,⟨Z538,Z1235,(R Z2274 u124 124),Z3227⟩,⟨(R u7 Z725 7),Z1516,(R Z2483 u110 110),Z3493⟩⟩,⟨⟨⟨Z179,Z3960,Z179,Z179⟩,Z899,Z1822,(R u120 Z2780 120)⟩,⟨⟨Z453,Z4106,Z453,Z453⟩,(R u86 Z1108 86),(R Z2086 u33 33),(R u121 Z2941 121)⟩,⟨Z579,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u46 Z2339 46),Z3293⟩,⟨Z764,Z1584,(R u121 Z2529 121),Z3601⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3984,(R u86 Z293 86),(R u86 Z293 86)⟩,Z924,Z1860,Z2806⟩,⟨⟨Z478,Z4147,Z478,Z478⟩,(R u7 Z1149 7),(R (R Z2166 u110 110) u122 122),(R u121 Z3036 121)⟩,⟨(R Z621 u5 5),(R (R Z1363 u28 28) u155 155),Z2388,Z3323⟩,⟨Z787,Z1620,(R Z2589 u122 122),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z819 1),Z1727,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z364 71),(R (R Z4034 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z969 u67 67),(R u101 Z1934 101),(R u120 Z2899 120)⟩,⟨Z509,(R u120 Z1215 120),Z2250,(R u46 Z3168 46)⟩,⟨(R (R Z702 u94 94) u110 110),Z1428,Z2435,Z3424⟩⟩,⟨⟨⟨Z153,Z3940,Z153,Z153⟩,Z878,(R Z1761 u97 97),(R u37 Z2714 37)⟩,⟨⟨(R u65 Z418 65),(R (R Z4060 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1017,(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨Z547,(R u57 Z1250 57),(R u46 (R u37 Z2281 37) 46),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z739 71),(R (R Z1525 u22 22) u29 29),(R Z2487 u110 110),Z3501⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,Z904,(R (R Z1840 u44 44) u164 164),(R u86 Z2786 86)⟩,⟨⟨Z457,Z4112,Z457,Z457⟩,(R (R u86 Z1124 86) u94 94),(R u121 Z2102 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z586,Z1328,(R u46 Z2343 46),Z3300⟩,⟨Z770,Z1589,Z2547,Z3609⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3992,(R u7 Z314 7),(R u7 Z314 7)⟩,Z935,Z1869,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z482,Z4153,Z482,Z482⟩,(R u71 Z1169 71),Z2170,(R u121 Z3040 121)⟩,⟨Z629,Z1368,Z2395,Z3328⟩,⟨Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3699,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z799,Z1642,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4017,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z945,(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨⟨Z487,Z4167,Z487,Z487⟩,Z1177,(R (R Z2193 u44 44) u171 171),(R u57 Z3111 57)⟩,⟨Z664,Z1388,Z2409,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),(R Z1735 u33 33),Z2683⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,Z982,(R Z1957 u110 110),(R u120 Z2906 120)⟩,⟨Z522,(R u86 Z1222 86),Z2258,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u7 Z710 7),(R Z1442 u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,(R Z887 u22 22),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2746 101)⟩,⟨⟨Z441,Z4071,Z441,Z441⟩,Z1022,(R Z2059 u103 103),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z1271 121),(R u101 Z2320 101),Z3258⟩,⟨(R u71 Z748 71),Z1562,(R u57 Z2499 57),Z3546⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3974,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u86 Z909 86),Z1847,(R u120 Z2793 120)⟩,⟨⟨Z467,Z4138,Z467,Z467⟩,(R u7 Z1135 7),Z2126,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z594,(R (R Z1339 u94 94) u122 122),(R u46 Z2349 46),(R Z3313 u124 124)⟩,⟨Z775,(R Z1602 u93 93),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3742,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z803,(R Z1655 u94 94),Z2627⟩,⟨⟨(R u7 Z340 7),Z4025,(R u7 Z340 7),(R u7 Z340 7)⟩,Z952,(R u37 Z1906 37),(R Z2858 u103 103)⟩,⟨Z493,(R (R Z1204 u22 22) u56 56),Z2205,(R u121 Z3136 121)⟩,⟨(R Z673 u142 142),Z1392,Z2415,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z851 65),Z1751,(R u120 Z2692 120)⟩,⟨⟨(R u1 Z389 1),Z4049,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2029,(R u120 Z2910 120)⟩,⟨Z529,(R u120 Z1226 120),Z2267,Z3211⟩,⟨(R u7 Z720 7),(R Z1446 u124 124),Z2479,Z3472⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3954,(R Z162 u3 3),(R Z162 u3 3)⟩,Z894,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2770⟩,⟨⟨Z450,Z4077,Z450,Z450⟩,(R u86 Z1056 86),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨Z575,Z1293,(R u46 Z2332 46),Z3262⟩,⟨Z758,(R Z1574 u29 29),(R u121 Z2519 121),Z3551⟩⟩,⟨⟨⟨Z288,Z3981,Z288,Z288⟩,Z919,Z1854,(R u86 Z2797 86)⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,(R u7 Z1145 7),Z2152,(R u57 Z3013 57)⟩,⟨Z598,Z1355,Z2382,Z3320⟩,⟨Z779,Z1608,Z2583,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3749,(R u1 Z38 1),(R u1 Z38 1)⟩,Z809,Z1712,Z2644⟩,⟨⟨(R u7 Z344 7),Z4029,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z964 u67 67),(R u37 Z1911 37),(R u120 Z2894 120)⟩,⟨Z499,(R u86 Z1210 86),Z2220,(R Z3155 u93 93)⟩,⟨(R Z699 u94 94),Z1423,(R Z2430 u103 103),Z3415⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,Z866,Z1755,(R u37 Z2706 37)⟩,⟨⟨(R u1 Z401 1),(R (R Z4057 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1002,(R u120 Z2049 120),(R u57 Z2921 57)⟩,⟨(R Z541 u67 67),(R u57 Z1239 57),(R Z2275 u124 124),Z3231⟩,⟨(R Z728 u143 143),Z1519,(R Z2484 u110 110),Z3495⟩⟩,⟨⟨⟨Z181,Z3962,Z181,Z181⟩,(R u86 Z901 86),Z1825,(R u120 Z2781 120)⟩,⟨⟨Z454,Z4107,Z454,Z454⟩,(R u86 Z1114 86),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨Z581,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 Z2340 46),Z3294⟩,⟨Z765,Z1585,(R u121 Z2532 121),Z3602⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3987,(R Z295 u69 69),(R Z295 u69 69)⟩,Z926,Z1865,Z2817⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R u71 Z1161 71),(R Z2167 u122 122),(R u121 Z3037 121)⟩,⟨(R (R Z623 u5 5) u29 29),(R (R Z1364 u28 28) u155 155),Z2389,Z3324⟩,⟨Z788,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z821 1),Z1728,Z2676⟩,⟨⟨(R u71 Z365 71),Z4035,(R u71 Z365 71),(R u71 Z365 71)⟩,Z970,(R u101 Z1935 101),(R u120 Z2902 120)⟩,⟨Z512,(R u120 Z1217 120),Z2251,(R u46 Z3178 46)⟩,⟨(R (R Z703 u94 94) u110 110),Z1431,(R u46 Z2437 46),Z3425⟩⟩,⟨⟨⟨Z154,Z3942,Z154,Z154⟩,Z879,(R Z1763 u97 97),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z422 65),(R (R Z4063 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1018,(R u120 Z2054 120),(R u57 Z2925 57)⟩,⟨Z548,(R u57 Z1251 57),(R u46 (R u37 Z2285 37) 46),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z740 71),Z1553,Z2488,Z3505⟩⟩,⟨⟨⟨Z185,Z3968,Z185,Z185⟩,Z905,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u86 Z2788 86)⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R u86 Z1125 86),(R u121 Z2106 121),Z2999⟩,⟨Z588,(R Z1335 u94 94),(R u46 Z2344 46),(R u120 Z3304 120)⟩,⟨Z771,Z1597,Z2548,Z3610⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3993,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z938 u3 3),Z1870,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z483,Z4156,Z483,Z483⟩,(R u71 Z1171 71),Z2183,(R u121 Z3041 121)⟩,⟨Z632,Z1372,Z2401,Z3351⟩,⟨Z795,Z1637,Z2606,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480233 ok2480233)
