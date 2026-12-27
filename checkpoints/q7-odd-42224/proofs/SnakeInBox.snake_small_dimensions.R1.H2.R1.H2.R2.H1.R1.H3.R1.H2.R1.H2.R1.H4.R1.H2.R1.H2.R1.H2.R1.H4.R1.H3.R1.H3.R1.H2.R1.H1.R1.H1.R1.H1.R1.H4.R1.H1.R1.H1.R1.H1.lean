import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2429313 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 69823350956063) (lf 130857723101360) (lf 141839281831940)) (node (lf 119307817394327) (lf 15101206733) (lf 16980599005) (lf 119307817394327)) (node (lf 1368103) (lf 139103053766869) (lf 1245208) (lf 1368103)) (node (lf 106114751733905) (lf 1908841) (lf 126458065109076) (lf 106114751733905))) (node (node (lf 9887797112474236461060) (lf 140200551833759) (lf 2056371) (lf 9887797112474236461060)) (node (lf 2214846491) (lf 9003002018649834406084) (lf 3285391) (lf 2214846491)) (node (lf 26391030841352) (lf 140202833862815) (lf 138548935098396) (lf 26391030841352)) (node (lf 531458844581576726) (lf 136904835915945) (lf 136354743648356) (lf 531458844581576726))) (node (node (lf 14027071633) (lf 6778691653) (lf 66528373178456) (lf 14027071633)) (node (lf 53330676293663) (lf 136354476007636) (lf 3326247) (lf 53330676293663)) (node (lf 26941055131661) (lf 1013430876934635680) (lf 116559775957036) (lf 26941055131661)) (node (lf 136902151184553) (lf 68726792429613) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 1252017190694215698) (lf 1925325) (lf 8523833403) (lf 1252017190694215698)) (node (lf 123708011454617) (lf 68725718605909) (lf 3342687) (lf 123708011454617)) (node (lf 16040583343) (lf 9003074085041039229124) (lf 139650191573046) (lf 16040583343)) (node (lf 16980123821) (lf 16040943847) (lf 16980123821) (lf 16980123821)))) (node (node (node (lf 4630585349) (lf 69823216705583) (lf 974947) (lf 4630585349)) (node (lf 119307817394313) (lf 6107603027) (lf 572024230805094462) (lf 119307817394313)) (node (lf 56628540137507) (lf 139103322218701) (lf 136349643374616) (lf 56628540137507)) (node (lf 450611) (lf 8121032807) (lf 1835104) (lf 450611))) (node (node (lf 1433745) (lf 35738356162593) (lf 16712114405) (lf 1433745)) (node (lf 6375596055) (lf 53332287332377) (lf 3211535) (lf 6375596055)) (node (lf 11879653543) (lf 3579091739248066953248) (lf 102265856147496) (lf 11879653543)) (node (lf 855785096552530086) (lf 16712016041) (lf 138555109113976) (lf 855785096552530086))) (node (node (lf 1812127763) (lf 125908377247941) (lf 8121024600) (lf 1812127763)) (node (lf 53330676293661) (lf 1794139) (lf 3195211) (lf 53330676293661)) (node (lf 1450157) (lf 6778806307) (lf 126455380754476) (lf 1450157)) (node (lf 1531963) (lf 15906726117) (lf 1531963) (lf 1531963))) (node (node (lf 86871620378770) (lf 6241755205) (lf 16980599019) (lf 86871620378770)) (node (lf 1335331) (lf 68725987057749) (lf 3285391) (lf 1335331)) (node (lf 35737416605737) (lf 57731273252903) (lf 125356808634426) (lf 35737416605737)) (node (lf 138551351525548) (lf 17114718383) (lf 138551351525548) (lf 138551351525548)))) (node (node (node (lf 22541666230281) (lf 106115691372703) (lf 811091) (lf 22541666230281)) (node (lf 50031738724379) (lf 1744981) (lf 140203773386943) (lf 50031738724379)) (node (lf 100617059377319) (lf 139103053717661) (lf 94568469331996) (lf 100617059377319)) (node (lf 3959873587) (lf 66527500738601) (lf 2064508) (lf 3959873587))) (node (node (lf 1140957193) (lf 4362469408) (lf 16443547861) (lf 1140957193)) (node (lf 14966595743) (lf 8120967257) (lf 3326223) (lf 14966595743)) (node (lf 15637815465) (lf 123710025212113) (lf 123156577386536) (lf 15637815465)) (node (lf 855784546461073558) (lf 7315742763) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 14295474323) (lf 7047012361) (lf 136905573990584) (lf 14295474323)) (node (lf 87046200935750735069642768) (lf 6376087579) (lf 3342667) (lf 87046200935750735069642768)) (node (lf 3154468903) (lf 15772475619) (lf 105565330604086) (lf 3154468903)) (node (lf 12819325083) (lf 15906676941) (lf 12819325083) (lf 12819325083))) (node (node (lf 17593863946248) (lf 15906513101) (lf 17114816731) (lf 17593863946248)) (node (lf 1368227) (lf 68725718556749) (lf 3219847) (lf 1368227)) (node (lf 11215841098488869093392) (lf 4353927054535982596134) (lf 123158187999296) (lf 11215841098488869093392)) (node (lf 35738356244535) (lf 16040960233) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 92919001391241) (lf 140200551866551) (lf 2007251) (lf 92919001391241)) (node (lf 18143888236557) (lf 50583239802948) (lf 140203706269886) (lf 18143888236557)) (node (lf 819750800968704162) (lf 69825498701855) (lf 123155772080156) (lf 819750800968704162)) (node (lf 1499191) (lf 136904835916005) (lf 136354475212896) (lf 1499191))) (node (node (lf 5436219409) (lf 12953526433) (lf 8523800679) (lf 5436219409)) (node (lf 14966841503) (lf 136904298930389) (lf 3195163) (lf 14966841503)) (node (lf 58827831877675) (lf 1013431976714764496) (lf 138549740404776) (lf 58827831877675)) (node (lf 101717107875993) (lf 1941613) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 14228357266) (lf 468422745127436296) (lf 8523849851) (lf 14228357266)) (node (lf 123708011454623) (lf 9224371956933029675162) (lf 3342685) (lf 123708011454623)) (node (lf 16040468655) (lf 59380608049250) (lf 125356540198966) (lf 16040468655)) (node (lf 12550774941) (lf 139104127590605) (lf 12550774941) (lf 12550774941))) (node (node (lf 48380659310600) (lf 14832738445) (lf 8389607532) (lf 48380659310600)) (node (lf 15369347241) (lf 105181121531399715726917660) (lf 100065759117336) (lf 15369347241)) (node (lf 12953460911) (lf 1071984270166999206) (lf 138551351017536) (lf 12953460911)) (node (lf 35738356211759) (lf 15906709713) (lf 35738356211759) (lf 35738356211759))))) (node (node (node (node (lf 1335443) (lf 34638576148527) (lf 130857454665904) (lf 1335443)) (node (lf 119307280507017) (lf 15101206673) (lf 1139548161054703836) (lf 119307280507017)) (node (lf 30239321546787) (lf 139103053766813) (lf 123155503644696) (lf 30239321546787)) (node (lf 12953460905) (lf 66527500755045) (lf 136353669906516) (lf 12953460905))) (node (node (lf 112161730035853) (lf 7084410014100092207262) (lf 1859763) (lf 112161730035853)) (node (lf 2214846487) (lf 1777753) (lf 3350935) (lf 2214846487)) (node (lf 57177826205734) (lf 123160269373598) (lf 139648446742556) (lf 57177826205734)) (node (lf 531454995955236886) (lf 16712016101) (lf 138553766936676) (lf 531454995955236886))) (node (node (lf 14027202705) (lf 5704818693) (lf 8121139304) (lf 14027202705)) (node (lf 35736342732825) (lf 123159866671256) (lf 3244331) (lf 35736342732825)) (node (lf 59926672416811) (lf 1859683) (lf 1409068) (lf 59926672416811)) (node (lf 136902151184537) (lf 59930162339885) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 1252030385236402194) (lf 1925339) (lf 8255266875) (lf 1252030385236402194)) (node (lf 123708011454609) (lf 51133398294557) (lf 3309933) (lf 123708011454609)) (node (lf 1450033) (lf 1892455) (lf 116560715481146) (lf 1450033)) (node (lf 16980123805) (lf 17114718443) (lf 16980123805) (lf 16980123805)))) (node (node (node (lf 37384200716293) (lf 69823216705567) (lf 974931) (lf 37384200716293)) (node (lf 7969822190145161576584) (lf 5704933395) (lf 572024230804963390) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 123709890863261) (lf 138548666662936) (lf 56628540203047)) (node (lf 483379) (lf 66527500754985) (lf 1867876) (lf 483379))) (node (node (lf 1433759) (lf 35738289045536) (lf 16712114389) (lf 1433759)) (node (lf 6375858207) (lf 8120901717) (lf 3244303) (lf 6375858207)) (node (lf 12416524455) (lf 436900847076180000) (lf 105564391079976) (lf 12416524455)) (node (lf 855785096552530070) (lf 1117020816129425576) (lf 139654620758136) (lf 855785096552530070))) (node (node (lf 1237139) (lf 14228750533) (lf 136904835801273) (lf 1237139)) (node (lf 35736342700049) (lf 6376104027) (lf 3244363) (lf 35736342700049)) (node (lf 1417357) (lf 6913024035) (lf 136350985551916) (lf 1417357)) (node (lf 549473243359494186) (lf 16980484331) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 1253401) (lf 7315628109) (lf 16980599003) (lf 1253401)) (node (lf 2886000675) (lf 53332555767837) (lf 3309935) (lf 2886000675)) (node (lf 26941055115281) (lf 61029808365607) (lf 136351925076026) (lf 26941055115281)) (node (lf 138550948757660) (lf 140203773485287) (lf 138550948757660) (lf 138550948757660)))) (node (node (node (lf 1677860873) (lf 140200686117047) (lf 549504032302579762) (lf 1677860873)) (node (lf 10404368998033204142098) (lf 51132995625029) (lf 140204511707358) (lf 10404368998033204142098)) (node (lf 127005338443943) (lf 139103053652125) (lf 100066027552796) (lf 127005338443943)) (node (lf 12550856883) (lf 7047258153) (lf 2080894) (lf 12550856883))) (node (node (lf 3288473609) (lf 12953575609) (lf 8523817079) (lf 3288473609)) (node (lf 12819095707) (lf 6510288921) (lf 3211543) (lf 12819095707)) (node (lf 8560118009301034123400) (lf 123710025179345) (lf 125355600674856) (lf 8560118009301034123400)) (node (lf 106115288719529) (lf 7449960491) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14295474329) (lf 5973254153) (lf 1121530463204868280) (lf 14295474329)) (node (lf 123705863954589) (lf 4501428942933745877018) (lf 3178833) (lf 123705863954589)) (node (lf 7449468971) (lf 15504007331) (lf 116560447045686) (lf 7449468971)) (node (lf 12953542829) (lf 15906676909) (lf 12953542829) (lf 12953542829))) (node (node (lf 48380659310614) (lf 14832738501) (lf 17114816699) (lf 48380659310614)) (node (lf 1400995) (lf 68725718556701) (lf 85772107743256) (lf 1400995)) (node (lf 11879702701) (lf 4353900032388126785574) (lf 125357211287616) (lf 11879702701)) (node (lf 35738356244527) (lf 16040960209) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 11275468937) (lf 140200551866543) (lf 2007219) (lf 11275468937)) (node (lf 17594132414476) (lf 50583441154116) (lf 3195139) (lf 17594132414476)) (node (lf 1035923583082487970) (lf 1576312652513886238) (lf 125354795368476) (lf 1035923583082487970)) (node (lf 34638307581975) (lf 128108608659625) (lf 138553498501216) (lf 34638307581975))) (node (node (lf 10805715085) (lf 869299194036617376) (lf 8523800631) (lf 10805715085)) (node (lf 1318945) (lf 123709622493337) (lf 3277083) (lf 1318945)) (node (lf 10994736874783114616866) (lf 1013431976714764448) (lf 139649252048936) (lf 10994736874783114616866)) (node (lf 136901614297257) (lf 68726792478821) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1237015) (lf 468422745127419912) (lf 8389615723) (lf 1237015)) (node (lf 123705863938193) (lf 1810525) (lf 3244383) (lf 123705863938193)) (node (lf 12819226795) (lf 57181383442500) (lf 126456051843126) (lf 12819226795)) (node (lf 16980074669) (lf 1957999) (lf 16980074669) (lf 16980074669))) (node (node (lf 10268893321) (lf 8707854109071898083468) (lf 8389607516) (lf 10268893321)) (node (lf 11544101026) (lf 123709890978005) (lf 102264782405656) (lf 11544101026)) (node (lf 11879686313) (lf 127558852821158) (lf 1736788) (lf 11879686313)) (node (lf 35738356211743) (lf 15638077617) (lf 35738356211743) (lf 35738356211743))))) (node (node (node (node (lf 1327250) (lf 34638576148511) (lf 129757943038128) (lf 1327250)) (node (lf 12416458905) (lf 123159329734800) (lf 2089087) (lf 12416458905)) (node (lf 30239724216359) (lf 123709890928845) (lf 125354526933016) (lf 30239724216359)) (node (lf 11879653521) (lf 7047274597) (lf 138552693194836) (lf 11879653521))) (node (node (lf 148437157003280) (lf 9371806279240076607646) (lf 1728691) (lf 148437157003280)) (node (lf 2080595991) (lf 6510288981) (lf 3178765) (lf 2080595991)) (node (lf 57177356419080) (lf 139652943790238) (lf 94569274638376) (lf 57177356419080)) (node (lf 105015777091751) (lf 15638241449) (lf 139653278580836) (lf 105015777091751))) (node (node (lf 7674638256168252833928) (lf 6778560517) (lf 8121139288) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 136354006204568) (lf 3178801) (lf 53328528777241)) (node (lf 59926672416781) (lf 6913040483) (lf 123156845821996) (lf 59926672416781)) (node (lf 136901614182553) (lf 68726792233005) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 100615582834835) (lf 15705260236) (lf 8255135803) (lf 100615582834835)) (node (lf 7084274890716363292816) (lf 68725718605853) (lf 3211631) (lf 7084274890716363292816)) (node (lf 35737416622125) (lf 61029942616163) (lf 1523770) (lf 35737416622125)) (node (lf 16979959965) (lf 17114718439) (lf 16979959965) (lf 16979959965)))) (node (node (node (lf 22541666164741) (lf 106115691405495) (lf 1007715) (lf 22541666164741)) (node (lf 32437673631771) (lf 1522266157712302098) (lf 4686022498755334094910) (lf 32437673631771)) (node (lf 10847144907794660253730) (lf 139103322218653) (lf 139648178307096) (lf 10847144907794660253730)) (node (lf 417827) (lf 7047274537) (lf 1884262) (lf 417827))) (node (node (lf 11678236816) (lf 4362584112) (lf 16980549861) (lf 11678236816)) (node (lf 10805829783) (lf 5973385241) (lf 3260687) (lf 10805829783)) (node (lf 11342766217) (lf 436899747296051232) (lf 116559507521576) (lf 11342766217)) (node (lf 828762948696850582) (lf 7449976939) (lf 139654889193596) (lf 828762948696850582))) (node (node (lf 10537345171) (lf 15302492357) (lf 136905574121688) (lf 10537345171)) (node (lf 53330676293657) (lf 6241869907) (lf 3260747) (lf 53330676293657)) (node (lf 4228259887) (lf 15504023779) (lf 138550008840236) (lf 4228259887)) (node (lf 549473243359494170) (lf 15906726061) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 18143619768329) (lf 14027432133) (lf 16980598971) (lf 18143619768329)) (node (lf 6644097059) (lf 68725987057741) (lf 3252619) (lf 6644097059)) (node (lf 35737416605713) (lf 61029808136231) (lf 116561118134336) (lf 35737416605713)) (node (lf 138551351410844) (lf 140203773452463) (lf 138551351410844) (lf 138551351410844)))) (node (node (node (lf 2751602697) (lf 140200686117039) (lf 2056437) (lf 2751602697)) (node (lf 10404369013426501148690) (lf 50583441154130) (lf 140204511707326) (lf 10404369013426501148690)) (node (lf 127005875314855) (lf 9298154428528259072156) (lf 116558702215196) (lf 127005875314855)) (node (lf 12282388643) (lf 8121032745) (lf 125359358771296) (lf 12282388643))) (node (node (lf 5435957257) (lf 12953575601) (lf 8121147495) (lf 5435957257)) (node (lf 12819095703) (lf 66526963769369) (lf 3227927) (lf 12819095703)) (node (lf 32438747504683) (lf 123709890961617) (lf 126455112319016) (lf 32438747504683)) (node (lf 106115288719513) (lf 16040960235) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10470228114) (lf 396360752371892232) (lf 136904768684216) (lf 10470228114)) (node (lf 106113677910169) (lf 14967087323) (lf 3227987) (lf 106113677910169)) (node (lf 7449468967) (lf 1876069) (lf 1490998) (lf 7449468967)) (node (lf 12953542813) (lf 16980484301) (lf 12953542813) (lf 12953542813))) (node (node (lf 48380189523976) (lf 15906480325) (lf 2072701) (lf 48380189523976)) (node (lf 11611218083) (lf 68725718491165) (lf 92369177608216) (lf 11611218083)) (node (lf 106114751783081) (lf 4353927053985891008550) (lf 126456722931776) (lf 106114751783081)) (node (lf 35738356244511) (lf 16040927441) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 24740957921293) (lf 140200551866527) (lf 2056419) (lf 24740957921293)) (node (lf 1319069) (lf 121510599237829) (lf 3227907) (lf 1319069)) (node (lf 1035927981531652258) (lf 140202833862875) (lf 126454307012636) (lf 1035927981531652258)) (node (lf 65424633159703) (lf 16712016103) (lf 139653010145376) (lf 65424633159703))) (node (node (lf 14026940553) (lf 1613893) (lf 7986798647) (lf 14026940553)) (node (lf 35736342749213) (lf 136903762026649) (lf 3326235) (lf 35736342749213)) (node (lf 837765199746654370) (lf 1013431976714698912) (lf 100067101294636) (lf 837765199746654370)) (node (lf 136901614297241) (lf 68726792478765) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 30238247673875) (lf 181426532859980) (lf 8389615707) (lf 30238247673875)) (node (lf 106113677861009) (lf 53332555817045) (lf 3277151) (lf 106113677861009)) (node (lf 12819226791) (lf 59380406698052) (lf 136351656640566) (lf 12819226791)) (node (lf 16980074653) (lf 69826438324327) (lf 16980074653) (lf 16980074653))) (node (node (lf 12416393367) (lf 1712209) (lf 8389492828) (lf 12416393367)) (node (lf 15302230178) (lf 139103322218715) (lf 105563317338136) (lf 15302230178)) (node (lf 12953460909) (lf 130857454854310) (lf 123159530176596) (lf 12953460909)) (node (lf 69823350956087) (lf 130857723298000) (lf 69823350956087) (lf 69823350956087))))) (node (node (node (node (lf 872488965) (lf 69823216705591) (lf 1007735) (lf 872488965)) (node (lf 14564139161) (lf 1728595) (lf 572024230805094494) (lf 14564139161)) (node (lf 56628540153895) (lf 139103322218709) (lf 126454038577176) (lf 56628540153895)) (node (lf 12953460881) (lf 57731273498665) (lf 139652204838996) (lf 12953460881))) (node (node (lf 1302673) (lf 1581121) (lf 16980582645) (lf 1302673)) (node (lf 4228112407) (lf 66526963769429) (lf 3162383) (lf 4228112407)) (node (lf 57177826205704) (lf 1843297) (lf 100066832859176) (lf 57177826205704)) (node (lf 105015642742935) (lf 136904835899561) (lf 136354877866086) (lf 105015642742935))) (node (node (lf 1204243) (lf 55531042086981) (lf 66528373178456) (lf 1204243)) (node (lf 35736342732817) (lf 136354476007576) (lf 3350935) (lf 35736342732817)) (node (lf 59376849494028) (lf 7181475939) (lf 125355869110316) (lf 59376849494028)) (node (lf 864792845495894168) (lf 13429720636300764741676) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 100615985504407) (lf 1679437) (lf 17114833147) (lf 100615985504407)) (node (lf 8264866511433774596240) (lf 53332555767885) (lf 3260783) (lf 8264866511433774596240)) (node (lf 35737416622121) (lf 61029942616103) (lf 123157785346106) (lf 35737416622121)) (node (lf 105565599924380) (lf 16040911023) (lf 105565599924380) (lf 105565599924380)))) (node (node (node (lf 1677795333) (lf 106115691372719) (lf 1007699) (lf 1677795333)) (node (lf 32437539397651) (lf 14698586323) (lf 140204578824415) (lf 32437539397651)) (node (lf 100616656707747) (lf 139103053717709) (lf 92369446043676) (lf 100616656707747)) (node (lf 417811) (lf 8121032805) (lf 2031736) (lf 417811))) (node (node (lf 1187857) (lf 4362584096) (lf 16980549845) (lf 1187857)) (node (lf 12819112095) (lf 66526426865689) (lf 3293455) (lf 12819112095)) (node (lf 15637749927) (lf 123710025212121) (lf 1376296) (lf 15637749927)) (node (lf 855785096552431766) (lf 7315742819) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 14295441555) (lf 4765294601) (lf 136905574121656) (lf 14295441555)) (node (lf 53330676293649) (lf 6241869851) (lf 3293515) (lf 53330676293649)) (node (lf 7449485359) (lf 15772459235) (lf 102266795671606) (lf 7449485359)) (node (lf 12819325099) (lf 16980484325) (lf 12819325099) (lf 12819325099))) (node (node (lf 48930482233367) (lf 14832771277) (lf 17114816747) (lf 48930482233367)) (node (lf 441380254091886627) (lf 68725987057693) (lf 3187075) (lf 441380254091886627)) (node (lf 35737416572945) (lf 65427854647335) (lf 1572928) (lf 35737416572945)) (node (lf 1564735) (lf 1144045712696983726) (lf 1564735) (lf 1564735)))) (node (node (node (lf 2751668233) (lf 140200686117023) (lf 2007267) (lf 2751668233)) (node (lf 1286173) (lf 48384216547396) (lf 140204511576254) (lf 1286173)) (node (lf 127005875298467) (lf 1826911) (lf 1277980) (lf 127005875298467)) (node (lf 12282388627) (lf 15638257893) (lf 126458870415456) (lf 12282388627))) (node (node (lf 3288604689) (lf 12953526449) (lf 8121147447) (lf 3288604689)) (node (lf 14966579351) (lf 8120901657) (lf 3277079) (lf 14966579351)) (node (lf 32438613270563) (lf 123709622460577) (lf 136350717116456) (lf 32438613270563)) (node (lf 136902151184567) (lf 9224444023324234498218) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 14228324498) (lf 468422744456331272) (lf 2056315) (lf 14228324498)) (node (lf 123705863954585) (lf 16846135515) (lf 3277149) (lf 123705863954585)) (node (lf 12819243183) (lf 486445941139456068) (lf 123157516910646) (lf 12819243183)) (node (lf 16980123835) (lf 16980484269) (lf 16980123835) (lf 16980123835))) (node (node (lf 396334361072549896) (lf 15906611405) (lf 68727664902236) (lf 396334361072549896)) (node (lf 15369314467) (lf 105180088500219139439820828) (lf 94568200896536) (lf 15369314467)) (node (lf 11879702697) (lf 130857454854370) (lf 136352327729216) (lf 11879702697)) (node (lf 69823350956091) (lf 16040927409) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 24740957888517) (lf 140200551833775) (lf 2056403) (lf 24740957888517)) (node (lf 1286285) (lf 14564368581) (lf 3252619) (lf 1286285)) (node (lf 1384489) (lf 123710025195679) (lf 136349911810076) (lf 1384489)) (node (lf 531458844581576742) (lf 15638257833) (lf 126459138850916) (lf 531458844581576742))) (node (node (lf 11879587985) (lf 6778626117) (lf 2039929) (lf 11879587985)) (node (lf 35736342749209) (lf 136904298930329) (lf 3178785) (lf 35736342749209)) (node (lf 1417261) (lf 1013431976446263456) (lf 105564659515436) (lf 1417261)) (node (lf 106115288604825) (lf 68726792429645) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 30238650343447) (lf 1794253) (lf 8389615675) (lf 30238650343447)) (node (lf 123705863905425) (lf 68725987057755) (lf 3318163) (lf 123705863905425)) (node (lf 16040452263) (lf 59380608049220) (lf 138550679928886) (lf 16040452263)) (node (lf 12953428125) (lf 1648378493627318318) (lf 12953428125) (lf 12953428125))) (node (node (lf 14563877015) (lf 1513262256791060496) (lf 16980599021) (lf 14563877015)) (node (lf 15302230184) (lf 123709890977949) (lf 116558433779736) (lf 15302230184)) (node (lf 11879686289) (lf 130857387704486) (lf 125358553464916) (lf 11879686289)) (node (lf 69823350956079) (lf 130857723297968) (lf 69823350956079) (lf 69823350956079))))))
set_option maxRecDepth 524288 in
private def p2429313 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3619d83170915002e2b2858f0a0e109c280800d03de081c32684830772002c2c38495079e0f942bf85bd0b01002e103820303de15bc0f08543084e1934241801f084e193424183b9003a064404c843d020e068c0058137069603ba04cc64d0b2618042c6401f83c60ee43268427079e146c2de83de801b109c0c88575001a193400f85870b9e15ac2c0401f884e193424183b903c607840c885cf0a8613bc1ef8099080e137c26a8103001600760b5801d028d002e02f805d0016007c33d4099839a072c046808f026e02640b58141001712ac00b849d0486002a04cc3b90132051a1efc5230ad6147204cc0990c9500362bd84610876078424584890a8610ec26a81050c2e017c02e81910b9e11842428621039a04e41ef84b505a2137425d831b01260aa419380c5001915d621381910332071c22785cf073a15d235fc28b052915ae1ce83e5089e08cc24a45078a0e16a4284856b03e2198434d851f03ca152a283c5910aca141c0f8869b0a85141e0cc8227038e141c0f281f10cc2145a283c1f1084e06242e786bd0a0d13ae1d98025804a13ac1ef46bd873a113a259c0930966018234dc1690459003603c8073001a004435f82eb0d7a1a6c0cf46bf8b3a13c435ec105020619ea340c4270b730e7422644f18876067a277c191020a04d40cf8407039513b6141834089d30a0c20243eb87d60d441db44e7856e14320c7c2b70a0106360c6818f0939137e0c481a089ab06240cf44cf842a16e2263c46b0d0112f626384bc84bb137c12e402589be009225ac4e909cd0a36276828c895f13b425a421d89e20872253c4ef094d0a3626a828c84bb133c12e4025895e0092253c4a7004912ae25580248c1f06e430745bd870e16f2340c28f0d011aae1c185bc8c2f064430b45ef836617ba33cc1c10cf11a56355857a8bc310a42f044c189821a5235dc34506e11ae6109823a8d2b0aac34a8516895b12b401244c183be15ba251c25d0946130234ac2f30d29184e155863289cb0abc309417f82fe05cc01644c984ba0f7c26484f109c91ade157850085af0b5c16a84968d6b0fa4200427787c61252137c26f04ee1002359c28308011ac61c784468d5f0f941ff44bf804a129c27784be844b00a40138224895b13a4256462d87ca18b431b46638866198a356c2a7055e140a355c2a70b1110de21b85548d53189c23d460f835606a4033860e8d4f011413c80228d4b0aac1ca869b088d083e108820f00591a5e1cb86968d470e541c485348d430aac34fc395088d17b60c085ec843f087c110802c8d3b0aac222404580320112131c26104c51a6e20582948d33116423d4697869a18da34ac445080e11ea349c34d069e0fba348c4170c5d1a3e22c848a8d1b0f5424145f1836617c22fcc2410bf11a2e1d484548d13117c343c2ef08f51346268825c8d0b0aa403c4683820206c2340c30105b119fe0f781b08cfb0ba414a467b80be0174000435784820d5a33cc4150935179608785e48cef0ae4228464f8566193a33ac0b1064912a625480248ce70acc324467184da10122e4c1c30b9119be150866d847a0d6a335c1c50b9119a615184488ccf04540d4466588120d6a331c4370ac1132e265825c8cc3030c117465f802e049a1abc34506ad197612082968cb70aa406680728cb305a4118465784820d6c20882968cab07c4117465385d60a94120829a8ca30334324464f818a1922326c4670b25192e1568649802e01e2323c1bd057e1142322c24106b5190e21a82ab0712111a266c4d70943097425084cc8b7f10b420e834f0b7e120a320c2b7089118fe1588446881b0d6420684788c7b041c1c681248c7710a41d1844e8c7303740c081bf047518de1f283768c6b0f8c1e583fc8c6710cc222417782ee00b2318c367091118be08a837a8c5b107424a462b88ce18020c3c18702f200b2314c433088511de23b8627881e0a52312c2b10891188e22c84788c4311840e5461f889211141c784330b491876206835a8c370e5422445f985d217e230cc15f02b204ca30bc43b040e068210ec4c904b9086e10d821d0059128e25184d08c2b11a423582648c2710dc2224217842a085c016461181e204ca307c11100591836213844c8c1705dc0994609886e110a303c34d06c1181611081aa84eb09d413984828c07119c241460187ca1252229c42908a517fe0f8822a8bfb11641e084788bf7117c23d45f98532103c23d45f7821e06540d645f5842612522f9c34507060d6a2f8c111041e06ba2f7c175022204ca2f6c175005912e609980f101f912ce25984f1097117ae02780048bd3119c249436b86d612222f3c02504ba12a427884c88bcb06a40d680b500d1178e1d1844c8bc30e6422745df83fa08b22eec2bd08a5176e17580c90655176606182308baf041c1b845d587e60cf22e9c2f308f517460c485ce8b73084c2dc44b1804a128c25845b9837e085c0c1802d003216e22e7c43d020e067a2e6c0cd045d172e0de85c9857a10ac22845c785060cf224fc1690455126e1d4844e80030004012849b09e212a224ec001093e12722e2c3010b870c3c13245c1842608640f345bf85fa0c2413245bd868a0d622ddc3070905098e13183148b7304cc078811c8b6f0a0c0c284028b6b00940b884a709de13122d9c0db01a600b22d8c39f022a04ca2d7c2b10b11) (q (ReplayFast.packedGroup 6 0xefc1ce81630d9e0ffc20282c907c218023a2c40b055a0a5c311823d0e891e1e21c858c8f0b164421c87810b1a1e1432886810b120ae42bd801d0e56162a3c2c651047a1a04151840b0b120ae414b857a8f070dcc2b247818866163a3bfc55f0aa60c44289477d83821c423bdc2b708811de615784448eef0b6c34c404b809606aa3bac1db0ac9031606280788ee70e8c1fe477182c6049a3b7c16d0bcd13c60c481fd09e11db621a81b08ed30a8c22241b18712110a0c8c1910ed101f608b81b100fa06a23b5c5590b3e173c2b94769840e13c22fdc2e90bf51d9e210873e84e3100c13883fe8ecb0a9c22047638556186a13bc46f04ed1d8615a8632896f12b425b80628ebf1164397862308f60efc0a6c2df0bcd04661be8377083a0d4c2fa814d023112fe1e883c904c9034625f80d08ebb07642b2475b82da19ea3acc2bf038a1a2a3abc44d08a20ea40e347558c9a10bc180848282b30f44214815885a71194169400b823e002a1abc38506ad1c0e1ce87028e570f3c39543eb88de0faa3a9c2d506491d4607b8004878f07c41e34245848a0d6a3a7c345070a0d62375c115073506b637181ac87370e6c375474d8b46078c28d45e5800617923a5c51303be14f23a4c0b906451c4621487108bcb06542f24747889e105424b474587720d823a1c18b08251d060ec84f68e7f08541f484948e7b00b410b823b0162125a39dc2a90b111ce625684bb0bce024c23181cc8e6f003c03c4735863a11c424b401b8036022a399c4590d0d1cc61ea83cb04c91cbe22d83bb08f10e0e1c184468e5b06fc0bac18102ea083c016871980ce06ba196c2e50e3105361f68215092902ae0dc8067011500e60a6832d065600e405584aa8b7710bc2dd467f80b619fa395c39709a30d341bcc42d06c10d461f0835106f113161f28493017212521c5c4350716110a23ec06d045d0f16215849a82e307e40fd84b1094e13141e282df05da13440b883bd88b60ef423c43c5894e131423d847d08b611742f383c502e11ca6215872785721c8a33bc42b0ced1c9617482a90d511c8e1d4844c8e4308f4150471f873a1c761f2862d0c6e0df41a9815d02311c6e21d837b02021352381c7030c6d177621585dc8e33117423d44538732114a38bc0c300f11c560dd849a87ef084c0c383f70c0b17d424c8421016e1812389c42903761c461d3844e8e1f06ec1d086910df106360c684128e1b0ba434c470b83fe08042f3470983de1732383c1ef045d1c161d0837c8363065408b81b08e07105c2264701868a1b72328c2b30ca1129612583608043129c25280208dff07f42e646fd88220d720acc3a306c209b420283fd02b20fba0b5c39d069a05ac1bd46fb868a0e1432246f98742113a37bc05303cd1bd621384508de70ae422646f1857e1132377c427089d173e0c481fd0b9d1bb60ca81a88dd70d341bd46e98c9a13ba373c0c1045d1a16066868482bf05740af8494801301e40048296830b10ec3734177830a05da373c18903fa0682372c30505020d02371c195032e0012370c1b70a8e106c0d546df802e18f236ec3c106b10ec60e68049039607341d88093097a134236dc2e108f505061cc834d06f60ddc1f681408db3064410385ce8daf0bcc34c46d585d211ea367c4cd0d9d02860fa822f01420732369c14f099108160c8805f04091b461f1846f09251b3e36685e7017e080411746cd82ce07fc116456985561122271c16f0bcd0f1e0c885ce84bb0f1c12e84e2899b05bc2b442f7899a0bda365c21303551b2605281cc8d8b002c2974569819608c2005c00b072a15a235bc0cb095515a600585690a161b142c24205840a06822b4c00b0ad20e5432084fe8ad3002c2b483950c52193435b844907221414277c42d09dd1b1e1ea82648d8b0abc22446c380b606aa265c18d09951a0e0f786828023004406580788cbf1ab42224657819208ba2b5c4a105b9135e0fb869a89430a54134829685bb128426b82f885a70a2404882e305ba0b4a2b4c00b055e186a283c16703e608b218cc2af0c650b7614482cb0529015e230831900ad002e005852e84170c9c16141438cba14ca005c5910016163a077c28905ba0a5202bc20b0915002e005842700ae158c27f8553031603bc2b6854703c206dc1c085410c760e742bf8581002e0d14093835902c60ee40a1823b090607bc22b81ca81df158c27f842701de15040b4869b046207bc0fb80cd0c9a161c2be8483092e0f2c1ea831d04c903be1eb81e5090614541ef864c80af1404077850701f6000c02b4547836e113a283c1e10add03be0778507074615a40b48547003b0ab400e45698702197a283c3a30c960e0406181e50a360ab432b40ef884e141c2b4816302d215ac2a380ef089915ae213864b07ae120c0f2846908d615aa300c28104c915a628386010ad21b0600b85748c0308b40f781f70c9a005c093838d0726167c30085a48aeb0e4c0934507884e141c0b183cf080a120c20e846908d60d8413682648ad7068c132851d85021012283c565084e08b40fb864d09df0f3c24144dd819a08c225ac1ff040212aa1efc0c306e707dc117420380b601d2025c04b00d1068e06680c30a3105ae1bb815f028303c408c4103868a1912077c2a30039026616e82e709a1002e0058590803f10f40838387068a0dca00ec3930cad) (ReplayFast.packedGroup 6 0x1ccc21d85a88593032432c415f87260f0420641258d920ec208bc353022d01d603a843f0c6e04940af8075086e14ba092c1250841094e2388264824b0494164857a824b01d40af839b0b160e4433283e50892094c0278125000a04041a9837e873701d40af843507350b263b1807482bf01d4219859282830ac430d4115822a1cb206ec0dd01aa00b203ac58f02be0cac1f682c900ea14040e281410df10fb60af83ed0591101e21485e287db1c7c19541ad88ce12520afc2c90816057c03a85090c6e06e40d6806707da00640bb85b0835b18dc08a81b903590fb608a860f005a108c1f6837e85d30ff4021c04307fd057e2058537059218dc33e85a102be16a417485990ca214dc03a850908120aec1c986650dba0d6411e854b0772101c20a841f08de11c4150830504c9101e1f284c5092a05fc359821e85d301d4284840705d1057e29b867d0b42119c2e0859902be19422e0c4670a6e19f42d0863700ea142419383e50c56131424983230ca212143aa83d700a6170233ec6970c6d0ba6343847b0a3e0ba40298582822f045c1bd460f843e183a205c40b00ea14040de82bf0b96114422a857b08520e0436a440b8eae16442c4840b0f0215ec379867c8f03162403a85010d0e1dd602985168eaf01d428081bd084e172c227857b07020e8c36ac6d50b151c260d2844e8de70a942bd42c985921e142c946d584821992341c70d0a150b26164858e824308b434181208d23013400246518b06102432846498aca1676064837288770324118837302d210ea164c59d0d22108415f82c908a9167636a84210b96101c324859c8dab109c348844f05930e74164469180ea06f4280400b801602ec1b9459d8b0e167436a85ac8ca309041c9835a8c9316442c4870d0af5108603a850085931e1c2c9407580ea18dc16486910842170e08a839f0b85014602880048c6f163c21a858c8c5f108c3174437873e0f9421b811506f90b2621b82c884930924132444b87c60992212c431061e0f6430144218a5e0b2415b861b05910e6e34b858c859301d42c7415f881216ec1dc839306b105361c7844880eb01d4215842908160e6a0a1c3e90059050620b80a7873a18da03ac14108a20b240a681430b26029c2b7832b033a15ec10982a3081619742c587110a5e005c03a805b035606bc210815e87eb165400e857c829b05040a6849b0a5d05360a68591014e15bc0a084510546113c1c08409002e031428b81df0a861b741f8c63b0b1505360a0849b0299057e0ca815f023505360a6814108a20a8c2978017018a078c28b414d8ade029e0a0840b014e06740a6839b8af619742c5427d8afa19742ca419d8cee1622093c57d061a1452053c14109360534066814108a20a8c22783810812101c297858b002e1c5c28b81270c9205bc0b3854303ca01dc1ad823f0b2211ec39780a7045d05360a0863a82871af40a0c141037609f420583f10cba1634095858a828314bc0a181410de5050e0a0814307ea0a8c0a685530afe005c1c9819c828301ac0a181c7044e05041cd436f8b2e10f42ab41418286050434842598466125a0a1c3f505460534205825906de050c296436f84b21bcc13e42598a5e10941fa839b08960a8c348840b04fa0a5414b823d06de0ba412c865102c605a42a183d306c21014274841d066619fe10f84968ca3005c093838d0b1909662cb838d002e19242a283d304b2049a1b7c27d08160a8c14a82db05921ba42c8427d829a15ea12cc163080a09f41c6825906de0492324c169024d10961fa844b034a1a420cec075033a04921fac52f089a05341d18744829b05341fa81c10add0fd60a6869107ea112c297839b002e10942c58393024a04042e1c3e506f9109634b839a87eb16e40a6839b8ade06dc195c3f10b190536348832b08960e6c0dd877507e21634384862c814f029c0a6439b86560a8c15c8589019a1924297432b844e01ac19581bb0ead0cae113806b038e14bc2f1844d06561a441c08409080e162c1ad847b047a0b6c1508425083e005c32881250b1204041cd80bb09da0d041fa821f09290e6e117867f00e104ae095839a853b0a741b0834f04c90cae113869100d60cac0dd875708960fc42c6862d03de17343c443f1887a1552195c59106561e2434882c908ce11341f8849503de08bc11680bb0f020fe41e583d70b8a150c1a081690a61069631683e5034a0df2195c0cd0d22170c151844b0f16119c118822f03de125c18b832b05b6120c1dc862d07ae150c0b485330e9e14d23c5c2a3019a1a441648467045e07bc24b831706560b6c37445c385921a4423380cd045e07bc24a83f1889a119c1f183f109061d542e147758f12155421e87748f130ae42c44781890616ec18881a28eeb11341d0858c8d0f101c34346918b260b2621982c90b1d10ee3ba854a88730a8413a824c859310ec2aa84390b1a0b241d08691059206ec37c42c9859214ba367c03d008604ca32ec2ad0cb90b26219858f0f020b2421d8439085615bc367858c8f0b10ec2aa4781859215bc21d85550f0206dc31d87458af61bce00e858a8d9f15541ce8546859310cc2c784390b1a0e74164842b0de61806328858885931e143288787059215f400e86010b290b263c387850592162c2bd860188520d341cc874485931e1c00b87850726103409383b90776))) (q (ReplayFast.packedGroup 6 0xe74050842908b208742ac81450dae057c01b875d0a79087620b81fd0e3502861ce8039064e028428286d7006e17f427987410ac9026e04d85550b9e163204dc0390a02026c050c2bf037a115204dc1c9070210a401c8327014210ec04b8037013615920e4c039039214042aa82bf0b9e080e2dc858c839300e43238500828b174c2894137837a1142090c0bf0d6d03ae05e80eb0452192a075c69905c208040ff80eb0462032c25884e108b200e4193831b090d03b6101812081d71a6417883dd08b208c406586db0e15028636b851681371b5c04ac1d90a2d023e201840507960fba02bc42d074a0f3c2df8360807312141488227007100862b58626800f001c01040398ade01f402b803909fe15f42c285cd03ee15940ff820109ba1ccc34c851505da0b7c05083bd0edd01c614684128073015c01c808f012a166c04d81fd0aae07dc2b2819303de03ac06584cd046214c401981bb0d8601c2075c69905e61464170862304d607dc2b281ff0402179c1de842081371164244822f045a188c34c814f0196026a05ec459091208bc36684cd0c461a6404dc0bf095209ac1d682e10439025601c8057011e1c9406683730aca17340f781fd0abe064c04a8539037606ac02d865a812b08040fe87250552025429080bd0816196a04ac725019a19642a683730eb9023e03e86830a05015e01c807d00ae13fc2be80cd0f0615f4066842703b6150432c852d0e2a1bfc2a940578072109c03e80570a0602540f281db07ae14640d1856708c207dc0c58621039a08ac0468091011e058c04d853107521c541ff855707b6067c24680eb0636136c226849d05461cda04dc64b0a05025628184270a8a04dc28c81a303ce0724236809503fa155c38a86590a610256213849f0a620ea438a85570312137c226819f04560594151805f00ba01e439b80130cf612b408480ed0976165c102859504fa0904144835d012a051404d420589de102439541378a06025c0ee82cf0ace11840fb818b0c42073409b81350516155c26f82050b5e0a8c14a80cb0cf612b412184bb01260a5a14ac5ff0e6e1d6a145c475084e1c542d78531054605a4008822b017e091e25884ad09b212ec04982470529024e144828b01250b3e04b81dd0ace07dc23085030b2a109c167801d0a610b3e0c585950e2a155c26f827d04821044144835d07860492123c4a1059e0be2031c1a3045d015e01c842700ae0aa406683730aca091c0fe820103b60774118865b00f200cc25a84af00c6144c28886590e2a143a205c4af00c70bac03142478b9a015a064c2470535015e01c807d00ae07f427c81f70aca076c0ee84f709e6032432c82b509e9015e02b807d03ca076c279859d09f5015e01c807d09ee195c27981dd09f6135c27a84270e2a015c27c42b58376170201cc07d007213fc2be87610b0500e601c807d056a197c2cc42b58d061c9415484450b5100e603e82b50a1216642c180cd06e6159401c82eb03ba147a01cc07d056a14242cc85830552033420585cd0462196c0fe8039095e018e35f8062856b01f415a865f0af90ad603e82b5088909a61348452856b0ad435684fe80fb01f42c9436b831207f4209836b09e10a9e0fe863109e1030607b85ea80fb162403e82a70cd6030403e80530a0d01f62bd86490ade01f40fe865700fa01ac02b84230ac9015e230818903fa06140e680570916012416884b280fb01f42aa45af884e178a2b8c3010491041e08386ba82ab05540cf42a78b1215bc153850780fa145c32b84eb83fa1552153c0530b1214bc2b78507054d117e351838d0b4d114e135835e828307f40fb854e80ff117c3a1407d8b2601fc03e81b90d1605021a9c3a90cf90a9e324857a828305042c7407d86a615c4153859b0a6201f40de807f09d6114c2ca8451085615f42d7806b012e17f42a281d9006e159a2d7c6d70a3113ae1a9859700fa13ac214842b0b2a1bec2be44eb80fa06f403f8450887716442c6858b0e02150a1a9c07d0b960d4a211c1dd0a2d0d4e2bd82a70c910b2638685a2854f01f40de807f0de905062d7863280fb01f42cc8531019f0e54221407d80fa03062bb82b1088a15da03ec1410a6e01f4029835280fb05042c18637028214dc16485a70876147c02686e3000a01f40f7869b0a9607642b2846103160dcc06080cf0912072c36684ea828305041648535054e14b4029804f0a1e001406481950e0e01f2164c2c90b320e2c29840bd8d9a02f4117842304610b2632886650592186c1c5852e8593199402986870cca014c164852e8d2f076c2a14695868a0e1c36e46878b221ccc28b42a7854e18ca332c58f0d2a18ca328c52b071615da30dc56503ee014c32b851e80ff01fc2c945c187521bba03fc5890ca2186c0dc807f0bee1a4428b85c10e6619922e0c3a70b82162a33ec1770265170621f85c10ca6145a332c6ef0b21194632887690b81194614882c08c3715bc2c487690c36164c2e086498e1a164231bc70d0b51186e2c9852f0a0e145c32482c983b60b222e0c58f057a15ea283c1dd0aca135c0f28542814307642a0403788c2062c1b98507014203440fb8037045910de15186328593145c1648542884705bc25a40bd817a031c255442183b21512205c2010dcd102613983ed84961caa1d8c13f01f50e6e21386bc8723045c07d43538a3e) (q (ReplayFast.packedGroup 6 0xfd20a7c15900ea1de40a781ef0356115c23c83b90ba60a440a1c46f08e210542c782650a2e1c54140814302be123c3b941ab829e07bc025c06b0b1e012c0d0c49507c61cd4132828107ca1634148852f02be005c1c683a307a21dc4202404b892e0c840dd87150836012a0a7c14f033f0abc063414f829e064e0f88554801301d403c8073033601740c6841106960024000418d86ea09441b841858e4a155a0a7c14f02b31c942c4414f8aca11cc0ac845b08ba07bc24a873507c615540c281ef03f207ec0a785e6830b099c132416f82ee0ea42024159844e01ac0ac81c70b1e0a4431d815f8e8a14ba0acc1ef0aca11cc03582910ba611ec23c82db0772125c190812702ee056427483a90a3d056624a83e9092e0c8409381770b6613a427683a90589053e0178126829305fc200414385020c2c24c833d07d216ca09dc5b30616171a093c497092a0c840a140eb86320032068c0330b69033e28e84a48137033c29c40958556031a03ec6130019018e00680630c2615fa03bc38f0885018e006838f0c520032030c19f0342042c084867a806f03dc02840258e4a1662006c58f0017026c01280950276002c0a480368017026c01b80250016025421384850019005620f846908d601f2006c07700c1002e04d8037004a018c2b2852f00160dcc06681a303ca135c2a2400b864e01d400a846100c6002c15c8307001a08ba005c47500d60f7c093800a80c704ec06881dd00c5034623682b901a1026e012803703ee15940fe80eb084e026a0a4c4270e4d045e15a855281d71a5c29781690bb2108a01bc0370b1d01fe25384d304fd00de01b802500fe045c38980ea822f01fc01286010a5d041611381ec80ff04ec01b842900ef0ae42f140378b22162c01b813b004a01dc03f80eb89d6025203fc07f0cc20c9c22c82910aaa052434c858d01d60e14134811680ff0ae421581fd0e46149a03bc03700fe009404a802503ee15940c981ff040207bc0a0852f0b1206ec06681ab00b6137403b80130bfa16d203fc037027614bc0dd8676806f162c01b802500fe02562e6858880ff00942c480cd046205bc0ff82010ebd00de09d803702920094330839302be041419382910a86145c2c68117068a01fc3ae403783ee15940af8037012a150a01bc0370d31052621582b90b71051600b863d0aa905061598588826f01d40c64117881a1a641dd82cd05ed04161c9823f077e0d7a068c307006205142dd40bb872e045c002403783fe080417282f50e5e138c19680370bcd00962c785010276009424282270856021609585e280fb09241504025844e1214280812b004a01f42d180850a66071437a408580fa14042428227004a168c09580850d02167a042c5010276041403ec501026e140409d807d0109003605d800c810b089c242812b0856080a03ec0250a0204ec03a8485044e01f4215812b068a172c0688539028202142dd83d70ded0216234846b0cee099404286e482830c1c23685bb07720f541e58265051e1c841ae40d1844e0d1403a848500fa10ac095838702820e1c1a285d10abe052418385650cde118414380d0828310ac0fe81410293157c23683070b7619bc0a2c3d507960a3c13240258a02009409bc075090a089c3ac807c804b140409d8485044e10ac0958025026e16e42cf41378a6604162158227090a04ac1b181370ed50096280813b090a089c215812b020a16e42e58535004a156a082c52f068a1a541c385cf0a0204ec24282270b9610ac095853d0eee19bc143807f0aca0a1c0ec81050a25009622c81fd00ea1cbc01280a2827701d400a857a82570afc03a807c820f10ac39141058726116403a841306b20914196872f077e132a076c2ff04c901fe03a807e817b10f405e40eb80ea0daa068c0750e8500c62178438800f00c400340c780ea111205ec387020d02a6158858e814701d426f405780ea135201cc11f08bd00de06382308043103c0104015802a00dc02b80390b19015e09585e0807300dc00a8039090a0a441b180a3079e015a051c039002a1d6428080a30b220ab40fe84590d52137c23e836b054e13c4244829306da095a051c015006e10a404dc7150aa9015e02b85bf017900de2c58037084e00541d487150df6090404d82ad0aaa07f40c4819f0b1a04041bd829b0686107416d848307720d7204dc039002a109c2c6850107421bc201bc58b0b221bec00a80370092047c22c85fd0aaa07f42ef8185045e12240a7805f01350126387858c806f00e400a87590a0100562978015007200dc00b82ad003a0a442428061014601e405d806b08ea030c024851a8147077438b851a80930c343624015807200dc21384850522018428082bf0c8e1a0419380eb0b3e156c1c982410c3a07f40c4835b08220d241a3818509e20d7c08280150092152200ac24102d215d41e1822b002a028c06880a90bcd03ae2e7838d014b040c2ac4061884e0e8c1e785bf06c2092c130828102b210140b58149072101260ed85650396073409d80a50092130c257806081530b8c14c402589e204140fe822d091612240b780a9004900de01b8590817b092c050c26102b1026e06585b4806f14bc01b809b073a01ac113801d0142071c2f0844f043a1562050c0bd03ee15940c98017055a192c11480ec813703ac2c64037839210a401c83270136) (ReplayFast.packedGroup 6 0x45e0b083ee82170714388408181ba02042f841098366060c35c863901ba1d9c30740a981521102083c4290746151a082c183079e0e941ff842d00ca17c406e86b907de1a4c130804f094903fe0e185dc810f18ec043840680a30e5402840ed873e18bc33340eb83861154370808100ce061c11d40d1873a0f9408c40cf8b9215ea065c1690d81032624a815b076d031e215844e803f0e4c1a2801f0c7a093c1ad405580060152061c00d015b063c3194079801a161c000850c80e7073c0ad813c80b70e04028c075088500de03a84fd056e1ac2010c2090396054c2444013815a01a2008c0f10dd9003e15b80c6800f0004007858f000e0044296842708ce12141eb86030b761d54187826507c61b443a481ac8023001c007858f015e109c24283d7075205ec301875507fe0c3c22540078a5e163c057842b0e2a001c0088565001e04fc0a080130aae03340104013800e00442b28655019a1622003c0070b1d004600880af0b1e00dc15c82a30aaa068c03c85170b221624009866102e208c201bc58f020e02ba010c22f03ea07cc11880d100f100460ec800f8a5e163c008806f001d0046000858f001e14b40cc81170002163c007852d0a821c4c2bf80cb0041003e29780370b1e004428b8555015e0ea4028860d0546030c2c58075031201e4007801300e6016c11580c90326058c1dc86af0b19016e0f781f9033606b4315867b07b616341a4818c80a3109c1d3860d084a12141e780bf0eaa0a72025c05b014500de08280118002012c0088037056a14b418880bf01fd00de01b806b0002012c0088525037615042f28050806f14bc008804b000206ec01b8713078a032e2c283c10afd00de0258011006e01be0dd83c4806f004402580010e2615fc010c0010e1e1d3c2c04011809600dc000858300de0044188806b08ce10bc2418731051e0b1c01840118002160c23385bb08ce004439883cb00520c74010406f8002160c18880be806f152c2d480370b420f04037845708f101be02580370b42089c0f485a90a960f0410c806e806f00dc29b404b8002012c233858f084e11d404b82270196149c3bf81dd09060ee405f85590e9e156c31583e5098a088c0ae87048197012c2c780af062207742b280bf0a5e07c42338311084e120c1dc80c98b16015c3a781010b1a0f9438240bf88ce13ba025c5550a86012c2c880cd045e13740b68170815f00042bd4037800200dc2c1406f892a0f943a785a68097163c000822700d6012c2968531038e19da025c589000f0004394857a8003072403a87790002163c00384270b21000639285890b1e00040378007082e105405384290096004411082830522163402e815e80df001c214858a800300042c7406d803a149a02ec16f07720d5a01ac55d084e157a019c075055e0e0a010c5b3027603b42e34011843e049a004c3cb07d5001e00380c3047d001e003805d0012173428c4009801200cc0ee805d08ea0a4403580350aca07fc0f2873b000e00440668543093e14ba008c0070a8a14c4008849f017e008201ac05d006a087202ec05d0a2d00860c580210396073409a824680bb002402e80328043118c232802080bb0c3430183cb040209940f6821f063a036c2e340338a2e03ac004864d044e01b40198313060609941f186d10e921252019c227000e0024075806d03ba07942b2806f0e761ba42c480cd0d0a196c077822b0066001c2aa85430b16017c02e81650e7201fe17380c880db0c3430181dd04020f2c036826501a60c7439a822307d217a2037c1890316153a036c30d0c0608041e58265063a17542f44025815e088a004c591001201b40cf802505221c9438a853102b211341518725000e1aa4266822f045a0b8417880bf02c6059c09085e700fe116c23c83b9075e0ffc1f28597002e0e3412d829300dd01b6036800880df090c09b406d84521c5421f80070522057c297869b0a860f4c036817f0442050c0d0406d85221c540af83a309d2033c10f841d034101861ce87088013051c000c001029e089c38f83a907ca029c31687050b6e1074089821b098a088a000c00700c20614156800906de165c0c480a300be01740c9805700f2042408580cb0002090c1224061800e0cac0ed80bf019615541938189014601b4037858d00c2015c121810b048b0a6c178807f04b60da412a41db8656001c2aa81890b1a0ab40ed423f800e08ba0edc0790327004c0078060829f00242c441478b1e13942aa4035855e0aa42cc40098b9a001e0758593045207bc0a781ad084e001c066823f0b11001e11481930aca07d40f98009033203ac0f7814f0c9a125c18b8427052201ac0ed832705521a1432d803505b60bac173860307720f5c2a181ff000e14bc0b48146806b1afc1948035096d076e21f80eb0c9a012c2c441938012053c11481ef052201ac12581db048a150c0ff86590a5d002600481930ac900260a7824b00121552125c0c308450026156800883f709d41ec84d0801303ac0f7814f0c9a125c18b80090bb6108a004c24b046201e401981fb03f207bc0a781ad07b600243158596849707bc0a78229048b06b4213823f87c607b2114c21d055e163a10ec0c70b1d053e0a7859084030f54189860283ff06ec16186f483db1cd413283d50612180a0a7c14f039303ac2c941ab84821bf432e41598746)))) (q (q (ReplayFast.packedGroup 6 0x1102002c02f021e0194002402f805e06e408880dd01160a8c011802101ca10d4022804701f207841c185a2808f0084148810f037200bc3488059041a04a409780e5097204140f54045841a043c011847504ea1a440f5402f8372044406e8044804306e403385ef01ba02a40418005008e065c032808b0d96013428a8021015606ba010c58705460394011843503de083c106802f0ac6062c23081cd01220234244802108820d9403884aa815704a40dc823a815306e407881750c21027e10887188107008c07283890106066c21a863e8107013c2f780dd037202ac2f686110009019e2bd80670212164a033c04f01ca0e040118435087e001407a80f70a86162c2fe859103c602a40cd8066810303840e58191041d019e0708131037203d40e5820f04561a9c12340238b1e008c04f80830102019c0dc85ed06a6069c11d40b98df6162a03dc07b0045027e0dc868b0b1d008e0dc85f101ba045404585f101ba06e401181af008b04a411d4023817206e437186cb041e06042f880dd0372059c022814b013e008a05cc0b9037209a42fb85ea81730a8c15e80b902f504560dc812d0032083c0d740b9837217dc083857b0b8203f40ef85170b220bac3544023804609e405c40ed8ca61482072c11501d9035e06f80d70059027604e80e4804b124c24b821f0436058401240b984be085412880b90649072e070823a80631e242d6864d031e10bc1aa8031089a0fe424140318f12063c018824704960a3c33a414d855605320dfc6630885044e089860a837710bc0c78482834706b40c781a28363085413241a587c61b441118148832b04fc0f340db81b600b2071c1cf0d1d036606c80e3005903ee07d84ee832308ac12a411b835e065408d4167845608bc0f4415187ee1ae209cc47104ad03a610c8264814709ac1d6825c8143091410282648133002c0d24093804e07d202fc0e301b209f2005c42d08ea107422b846d08d211ac326800b08fe03ec21f800d0aca028407c877d074e09942b6853f06f21bbc0c58267047a06ec0e2844d0aa213f415181e7040e028c04b805f0396073414b829b02720a2404982dd097a0262050c46908d609940a8847f001603ec2368467083a10b423a80a104fe059c0e1837904e603a20a8c0fb087e1934086c00d0add03ee07d8011001615b42bb86130c9903ee326846908d60994133800b08da115c08681cf01f6062c0fb81cb039a122c244822d05a20ecc369410d8c9a00340e781b081f701f42b140118022163a074c2390d890046008846908d6099400584810c9a10cc35081dd0d3e13fc15182b1037d005610a82468023185400a853703c211b4294818b001614b40f1850f0a4a099c326845705560b4c07d80e9002211242938389040e06440e58151021a04e4251401188fe1074142838106f209b42028237046a0042142c00b0ad214b202ac00301f5005630a847f083a0e940c1867106f1002e005842d0c2a0c3c00a82a3050a0e0422482870c9a003402a857680170a1c326843f001601542b7428588d211ac1248284850f11a42358249083a0e9423f837880ab0a1c234846b04920a141d18054850f078c234846b04920a141d18381085a171400a82a300ea111c28f4055812e0154234846b04920a141c0828680ab10b40c7805503360052143c6250b1d01560f0805501f506fe10a81be850b11ac234841d06f20f641324283842a082412542818456085a020c24f0082092a13fc167089d09f6016818702da100a0dfc0e1048d04160df8104804311840104275844e1302076c1bf01d909a619382c081cf0c9c073425b864e0a1212bc3270645095619f858884a30cf42c4424f86761622125c3390b11091e1a0858881bf037c2c440e381c61622069c0d30b11035e06b858881b303642c4424585fa1622121c2fb0b1103860708588847f0ccc2c44231866a1622117c3370b1108ae141858884530cc42c442238642162210ec31f0b11086618e8588842b0a042c44209860a1622102c3090b11036e06d858884030cbc2c4419b857616220c7c3070b1105ee15f85888277066c0c7406180c205ea076c0ed027506a608d81a8814f072420b80a683ff1cfc01641fb80ea11643478489077a1a6431182cb04d613220a3c1c3089e105c0a341f580ce006a0f9c1410925056e0ad8183079605a41ff41f188ce05040ad81ed892a124c1ff82e90172086c0ab821f044503b60768019041d07a6107823a8213084c08441e5838618ea0eec3950c81076e1f48215093107661798476839f10cc006411786c6045a082c3630209072635e858c81db03b42c640d181a21632004c0090b1906ce2e1858c835b07ec2c6406180c21632053c0a70b19023e1b1808e817702ec2c641a5840a163201cc363007105ae0b5858c83470fb42c641a18736163208ac1150b19067e303858c833706942c641938dd616320c7c71d0b1906361a8858c830b1cac2c6417f898a16320bdc71f0b1905c6381858c81430d8c050416f86c61a8a089c1130b1905b61f3858c82d30f842c64167873216320b2c363099d056e1cf858c82b30d8c1d5411b86c6046a08ec3630239054e1bf858c829f0df42c6414786f616320a1c3770b1905061f2858c827b0d342c6413b8b62163209bc3970b1904d61ce858c824f07043454121816e006a08cc28f0061) (q (ReplayFast.packedGroup 6 0x8c00d85910bf6033a034c04b0046006c00381d5020a01a42bd806b0b4a16b403d852280d701ac164407b854a0f040ec406b8bfa03b2034c5c90045012e01185c90b16008c2bd81c3008b1bec0d04027800e164a00dc01b004715bc00ec007087e00342c9401b82f6005c0cc80070386038422a81350046072c2e4801b0456089412a824703aa075c16a8263062a045c137401b838605ec22a8023039607bc07080170096006a00bc01702f600740e1812708aa0e0409a80230396033c022801702f600740e180e1024e115401181cb004e001c11582550ea6091a022c20f0149009e01380b50035008e070818707f6035412a401f81c2024c0c38044803b001c21f856f025e00342b0801f00f6008a00bc007087e005c09a801d0ade04bc0068561037a06842ee85ad0bf2161a011c1bd0256115200ec017019e070c0e48135003a03ac1068565034201a200ec007087e15843868034802f005c035801d0ab2149c09382bd0189007621f8023003a033a035c43f002e001c2b7800d0ac20086010853a802f005c00fc007087e033c2b7800d0ac2172c2c34017871a040c2c54007803e162c00b86fb000e029c09a81c5027501a62fd8590803f021c00340178af6001c15e806b0af6001c2e58555000e005c21582bd003e080a00bc0070cd614ba009c64f0a2d001e28080130ade005c21f800680c312143aa813904c9001e0668673000d005e05c8407002e162a01dc467030206ea00bc01300c201a42b780170196140200bc01300c201a4041803b002e047c0e38221043e08ac05c80c50b7a0ee407e813f015e1244085828304c902e60098069017215ba041c061023e020c00b403b807601a4009856f00d602e63c48120807709dc0308387015e125424b83e90432088c016822b04ca16f41dc86fb0af61e241048345048e00ec336827a815f105420f8471070e0d1437d82650af61e24104866e80d3018400b80130ade06f40bd817100d202bc05c84730aca0f1c2aa40b9892a0f6c05e8554815f05ec035c4070b1501a60bd8171002e06f403081ef0ba21552030c017002615bc21f80070a020714297402b87460ea4299401d8df614ca00bc19d0af618ec00b80b902e1005e0ce80130ade02bc053819d0c76004c0bd81550249004e03a8013003a0704015858b08520e8c03580d1071a005c1e88271080a0f6c13683610686175c0c2401780d20f8c129806907c6099400e81c10026162c068806b0852070c11380610466125c16b8603002d0186035801d0382004c2c580d10386089c1e78259002f121410c859100c218f400b850080d300740e0802b0026162c1d1840708060ffc1e783c9022a08fc129849500d2164208ac253092501ae00e8067838214ba015c237003b0fc4009c02b023e034400985c90189004e2808067022a00ac08f806b003a15ec0ce80130aa9019e015811f00cd0456015811f01a2044600f81b70aa9017608d8132805714bc0c181c10cf2126c09383a9014e1cfc39e842b0af601740b2802a80bb009c105822b00b902de2ac86df0a0900ae0e1806d039600ac1f4811080db070c0ab4069890a089c03081ef01a217442974067803e0342030c56f00c206dc03685930426019c00983e901d603740a84013842606dc03380d107d2046408a801300d21ae405b83f70e8d045610981148233000c0cb81a8818b1bec2bd406d8ade01840378127000a082a030c18b0ade156403081c1093610ac2fc857a80c3062c2ac85610ade01b42bd85c909f20acc030406d80da13e40e186fb014d0186293856f0856172403084f9023216f406283c10e95062e2b78185820e1552033c2130c0a019a02dc05b0475052621683d9040a180a092c57f024a15ca09fc1490a8503f607e854280ab04fc02a4073827e01ca0b9c1730a8506061eb854280931bec024417f85e60a6a0bec57908ce1cc40dd4175887e03ec0c782db0d4a15b20b3c0d70029055e06e823a82ab1bec27f40e7805200ac07340c3818613f20a9c3a5094902fe05080be82970f4c2a14139885e0c3c301413181f606142b88098825f16940068572825b0e4c2d0405f80be1014128821d030d04a621884bf033e0634124412580021412090c0af0a0104762018271007b096c3678029007a046e308811c8233005c29340b7842600ac05b811582361b2a088c49902721252087c17d0a85042e10c8243008219fa084c30f0d1904160e9854281ab009c06a812081fb0f340d240f982ae125207ac1df0a8503960f0854281b71d342b940d38c2a06ea055c17f02820ffc0c381ec8153034c06d40438086096a04fc1e30add024610381250c2d02360fc81548117076c06c8250810704d409d408188561e24226407b8df604d2038c30108d60462033c2130bea04e424c40658206168202dc403080a0ed408b404d8432091412840478282054a017c13f01f90086017805b004100be01083a90b1d0086017858b037200841a283850eda163c2ee86450af500860d98020805f064c3b6810b0b1d0086002856f0b260034017858b03260e24010402f800a15bc2c9800d071e00863148592800b01ec00281b9013e17b409980e5004600840178381086a1d92017c02f000a06e404f85ed01c20424022c08103960c9416a820f0456091a017c2a3000a06e404f85ed02660e0401180e5086a) (ReplayFast.packedGroup 6 0x7c3b4824b0162027200fc01b002200143988009037611b402980d7032a05ca00dc001000a1cc4004818f01a6085412382a3002600560038633004100460008013000a1cc4004818f01a608540088007004210cc2028401070205b400a819b02cd00260008013000e0014010801b0012007a00dc011000e03ec21683cf027a04dc102818f094900460008013000e0014010801101f6063c050801b00fa0e2c013852c80370004009800701f602840c78021004e05d429540098026053400440118002004c00380050042004413280a107aa008c00f842f0376107c21b801a8047001400080130522008c00440118002004c13083cb01a6004400f40238002004c003814d0041007e031856c8023000400983cb04c2034c004800700460082004c0630ae5001600380050702002439880110306101410a82650c2a056c0dd8385004e1682008c0070012001429b801f025a00141c0800701f610b400881a2803f001c01c4009800a00240b780050012007c04c8009000a00941ca8532804b0e3c002401f800e063c07d8395071e14ca004c00902b61b1c004815b030600141c081b1080900261c4800583c6145c00480050a02000400984330ef500160f18517001200940da80050002004c21984470546007a012c6090aa9002600483cb08d206ec0038583004a14dc0ad8065004f0f2c130834f085a054a012c097079611a40dd811f01ca015402c40098012005e003858e80130004009843304ca002400ac77b0a01002610280e10cd20052000c009002e0f54074802b0002022c1408026802f00a400480a10002009400b8467000e13bc0458223030e00b420084050282124431c8158805700240504029800208ac10b84670051005e0008467002e08ac10b8029804e088c0ff40178002119c0dd8009004a03640508007002d00960bc86b48003119c0038001005206ec01282050292085400a802b01ae049409080370aed00ae1f480f9080100a61ea80258002002423382650432091412780410049000600082190e620a8c00084670402180c01481f101560e0420b8047020208fc0a0840102c6001c22481230a6d00a623381bb000e163c321857a800300242338001042a08ac118802709260fcc1f48603005a106405982d904c9009e23384968003119c24b800908ea00ac01480010142094406f80a9004e15b401d817d005e0652013c501000e15dc23381f3004e00cc2b94001805600240188001006a1402018c02b001200c401ac0df01420942018c009006201842bd4031805600a423381f30012001c1dc83cf07aa0604132804d0152065401785830d560492017c1d1098d00ae00480a108ce00941284027817e002623383e30012124a011c2410be5002623383cb07c6001c11180230c6a10040bb802700120edc1a78158804f088c1f183cb0046119c09f849501e601ca011c2230796119c114822b0c0600b420b80c8804300342bb400380b2000c017401d8d320bbc3ba4013803a004c03a80228027004c028853a802700842d2801303320e3c0df402180ea030434e858680270084009402389ce1112010c56100460082009c0130a19008e028801d800e16aa00cc62308b2122407182cb0145005e16282468027004c03a8007088a16aa009c007056e16aa003c023000e164c00c80f5002600d400c8227013e1642009c013036e155400b85010026070400e81b70dbe05aa00cc517003a006400b864f0a01007603380128033012c00e8013004606dc013801902d6001c08285650b261b642aa401980320114013802b0a5d006e00d82a08057005c0098023036e00ac05b802b00260444011401d802e001c21f801d007a01242b7812f001a00c403c4049802606dc2aa804b00921b7c00c404b804e14ba024c02b00320074022c02702bd00f600e80070b2600d62fe858a805710ac3c48202804f004c00b8007087e0ea40e0856f010201e200ec013003a15bc0db81c102d6004c00e856f0382009c297401d802e001c21f801d00f1009e00981b7028a006200ec3a30101006600b85008027005c2808027002600742b78019005617f408285650d12145c00e856f0026009c01585fd01e900ae00c8017005604d40e484550856082a015c01d0ade00ac083858a8057051401584550032005c063820a803300640ce857a8037093412f8215050619d4123401980260fc400c83c1035500661f88241055a004c00c817f0a2d004e2c886f507e2004c3c4857b008a1642009c013006a18ec00d85c10a65006e009801a806b004c31d85a28037007400b863b0a0a193c06d40138026006c2c8857b0a5e00742b7842b0392005c00383a9030619e403781e3021200f402d80e7011d006e00d8013004e00742b7843f008a14e41d4844f0096012401a404b84820aa40c4865d0ca603bc03f840f082214840ea856501220d7200dc013002e142c2e084f48027005c280801d0025006600e80f50add004e2c8809f0025005e00c8007002e10a4042401983ca005e00d83a9038a005c0cc8007087e009c006856f024e060c07f857b02f61c34025806d003206842c8401981ba060c02e805b0032096c130811704e1012e00d812702f6060c1d481c5002e0664025823b0112044c30c811c8097006c093817b03060ea40e28017033205740b0811d028d006e03485650096))) (q (q (ReplayFast.packedGroup 3 0x30a005c075002e01dc2c54009801a00243044005886603dc04d40018002002c00a83cf026e00440b48004802705040094015800e04c2008c42d0359003e003800f0b1d002622c800d086607f423d801908b2003421981fd0912062402b808d06ce07ea002c04307f9000e218819f02da05a406c82490486017c115802d043a0a7c1274001800e001412280fb0012039400081e300050006003858f00220a8c0038005048a03ec000861e8023001c002824501f601c2004c001002600241518014801300040098007000a091407d807100c615ba002c0010026001c002802108661cc4004818f01a60854008801b007e) (ReplayFast.packedGroup 2 0x2c00e801903360384008800f076203c400d814f0486000c1f98246801f013c00b400b815a163a002c00500150006000800a8013003c00440038006002a00dc1290015006609b800a802f1d4400540158016013c05d4013801604f409b80130285004600581370296043c00183fe801f0d54005400d801e)) (q (ReplayFast.packedGroup 1 0x600380010026000c00a80070016004a001c003021a003400480050bd500260068003021a0024027801700a2149a004c0090add003600680038b22) (ReplayFast.packedGroup 0 0x1c2c7876d000e163c00080950af5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429313 : (runProg 5 (evenMask 217) (s2429313,get4 s2429313 0) p2429313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h43 h56 h58 h64 h74 h82 h94 h100 h107 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u120 := (R (R (R Z4143 u43 43) u56 56) u107 107)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2429313 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1563,(R (R u120 Z2909 120) u128 128),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z579,(R u120 Z2051 120),(R u94 Z3194 94),Z579⟩,⟨Z917,Z2361,(R (R Z3952 u43 43) u107 107),Z917⟩,⟨Z1225,Z2647,Z4135,Z1225⟩⟩,⟨⟨(R Z269 u5 5),Z1598,(R u121 Z2941 121),(R Z269 u5 5)⟩,⟨(R u7 Z707 7),Z2164,Z3324,(R u7 Z707 7)⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2418,Z3978,(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1364 u28 28) u155 155),Z2682,Z4155,(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z369 71),(R u36 Z1726 36),(R (R (R Z3073 u58 58) u64 64) u188 188),(R u71 Z369 71)⟩,⟨Z768,(R (R Z2270 u100 100) u107 107),Z3506,Z768⟩,⟨Z1079,(R Z2487 u128 128),Z4008,Z1079⟩,⟨Z1438,Z2771,Z1438,Z1438⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R u101 Z1892 101),(R u57 Z3118 57),(R (R Z515 u3 3) u43 43)⟩,⟨Z803,Z2335,Z3757,Z803⟩,⟨(R u71 Z1175 71),Z2588,Z4049,(R u71 Z1175 71)⟩,⟨(R u94 Z1541 94),(R u120 Z2833 120),(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1568,(R u57 Z2920 57),(R u1 Z39 1)⟩,⟨Z590,(R u57 Z2070 57),(R (R Z3233 u64 64) u191 191),Z590⟩,⟨Z932,Z2369,Z3957,Z932⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u36 Z2655 36),(R (R Z4140 u43 43) u107 107),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1614,(R u121 Z2974 121),(R u71 Z321 71)⟩,⟨(R u7 Z723 7),Z2236,Z3384,(R u7 Z723 7)⟩,⟨(R u82 Z997 82),(R Z2457 u176 176),Z3983,(R u82 Z997 82)⟩,⟨(R Z1389 u123 123),(R u120 Z2691 120),Z4165,(R Z1389 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z1755,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R u1 Z398 1)⟩,⟨Z774,Z2276,Z3663,Z774⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u57 Z2497 57),Z4012,(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1447,(R u120 Z2780 120),Z1447,Z1447⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R u37 Z1910 37),(R u121 Z3136 121),(R (R Z541 u67 67) u107 107)⟩,⟨Z811,Z2341,Z3823,Z811⟩,⟨Z1193,Z2604,Z4059,Z1193⟩,⟨(R u94 (R Z1548 u90 90) 94),(R u120 Z2841 120),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩⟩⟩,⟨⟨⟨Z158,Z1585,(R u57 Z2926 57),Z158⟩,⟨Z609,Z2117,Z3257,Z609⟩,⟨Z948,Z2374,Z3961,Z948⟩,⟨(R u57 Z1248 57),Z2662,(R (R Z4145 u43 43) u107 107),(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2980 121),(R u7 Z335 7)⟩,⟨(R u71 Z740 71),(R u36 Z2240 36),Z3390,(R u71 Z740 71)⟩,⟨(R u82 Z1009 82),Z2463,Z3992,(R u82 Z1009 82)⟩,⟨(R Z1393 u123 123),(R u37 Z2710 37),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u74 Z473 74),(R u36 Z1828 36),(R (R Z3101 u123 123) u128 128),(R u74 Z473 74)⟩,⟨Z780,(R u37 Z2291 37),Z3670,Z780⟩,⟨(R u7 Z1141 7),(R u121 Z2525 121),Z4035,(R u7 Z1141 7)⟩,⟨(R u94 Z1476 94),(R u120 Z2791 120),(R u94 Z1476 94),(R u94 Z1476 94)⟩⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u101 Z1934 101),(R u121 Z3143 121),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2346,Z3868,(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1205 u56 56),(R Z2616 u179 179),Z4072,(R Z1205 u56 56)⟩,⟨Z1554,(R u120 Z2886 120),Z1554,Z1554⟩⟩⟩,⟨⟨⟨Z184,Z1592,(R u121 Z2933 121),Z184⟩,⟨Z654,(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R Z3262 u123 123) u128 128),Z654⟩,⟨(R Z964 u67 67),Z2392,Z3973,(R Z964 u67 67)⟩,⟨Z1341,Z2675,Z4150,Z1341⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1644 94),(R u57 Z3010 57),(R u7 Z344 7)⟩,⟨(R u71 Z751 71),Z2261,Z3443,(R u71 Z751 71)⟩,⟨Z1032,(R Z2482 u128 128),Z3997,Z1032⟩,⟨Z1428,Z2753,Z1428,Z1428⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u36 Z1843 36) u164 164),(R u57 Z3106 57),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z794,Z2325,Z3749,Z794⟩,⟨(R u71 Z1165 71),(R (R (R Z2563 u18 18) u58 58) u178 178),Z4044,(R u71 Z1165 71)⟩,⟨(R u94 Z1534 94),Z2796,(R u94 Z1534 94),(R u94 Z1534 94)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u101 Z1940 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u82 Z903 82),Z2353,Z3943,(R u82 Z903 82)⟩,⟨(R u120 Z1217 120),(R Z2642 u123 123),Z4077,(R u120 Z1217 120)⟩,⟨Z1558,(R u120 Z2897 120),Z1558,Z1558⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1564,(R (R u120 Z2910 120) u128 128),(R u65 Z31 65)⟩,⟨Z581,(R u120 Z2057 120),(R Z3205 u128 128),Z581⟩,⟨Z919,Z2365,Z3953,Z919⟩,⟨(R u120 Z1226 120),Z2649,Z4137,(R u120 Z1226 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1600,(R u121 Z2943 121),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z710 7),Z2223,Z3328,(R u7 Z710 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R (R Z2430 u103 103) u107 107),Z3979,(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R (R Z1365 u28 28) u155 155),(R u120 Z2684 120),Z4156,(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z370 71),(R u36 Z1727 36),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),(R u71 Z370 71)⟩,⟨Z770,(R (R Z2271 u100 100) u107 107),Z3521,Z770⟩,⟨Z1080,Z2488,(R (R Z4009 u43 43) u107 107),Z1080⟩,⟨Z1439,Z2772,Z1439,Z1439⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R u101 Z1901 101),(R u57 Z3123 57),(R (R Z519 u3 3) u43 43)⟩,⟨Z804,Z2336,Z3816,Z804⟩,⟨Z1182,Z2594,Z4056,Z1182⟩,⟨(R u94 Z1542 94),(R u120 Z2834 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z1569,(R u57 Z2921 57),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,⟨Z597,(R u57 Z2074 57),(R (R Z3234 u64 64) u191 191),Z597⟩,⟨Z935,Z2370,Z3958,Z935⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2656,(R (R Z4141 u43 43) u107 107),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2975 121),(R u71 Z330 71)⟩,⟨(R u7 Z725 7),(R u36 Z2237 36),Z3385,(R u7 Z725 7)⟩,⟨(R u82 Z998 82),(R (R Z2458 u64 64) u176 176),Z3984,(R u82 Z998 82)⟩,⟨(R Z1390 u123 123),(R Z2697 u100 100),Z4166,(R Z1390 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z1760 u66 66) u97 97) u100 100),Z3098,(R u74 (R u65 Z415 65) 74)⟩,⟨Z775,(R u37 Z2278 37),Z3665,Z775⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u57 Z2503 57),Z4014,(R u94 (R u82 Z1119 82) 94)⟩,⟨(R (R Z1469 u30 30) u157 157),(R u120 Z2781 120),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨Z546,(R u37 Z1913 37),(R u121 Z3137 121),Z546⟩,⟨(R u1 Z823 1),Z2342,Z3824,(R u1 Z823 1)⟩,⟨Z1194,Z2607,Z4062,Z1194⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2843,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z1586,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u36 Z159 36)⟩,⟨(R Z621 u5 5),Z2122,(R (R Z3258 u123 123) u128 128),(R Z621 u5 5)⟩,⟨Z950,Z2375,Z3963,Z950⟩,⟨(R u121 Z1274 121),(R u36 Z2663 36),(R (R Z4146 u43 43) u107 107),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1633 94),(R u57 Z3000 57),(R u7 Z340 7)⟩,⟨(R u71 Z745 71),(R u36 Z2241 36),Z3424,(R u71 Z745 71)⟩,⟨Z1021,Z2466,Z3993,Z1021⟩,⟨Z1425,(R u37 Z2716 37),Z1425,Z1425⟩⟩,⟨⟨(R u74 Z479 74),(R u36 Z1833 36),(R Z3102 u123 123),(R u74 Z479 74)⟩,⟨Z788,(R Z2299 u173 173),Z3689,Z788⟩,⟨(R u7 Z1145 7),(R u121 Z2529 121),Z4041,(R u7 Z1145 7)⟩,⟨(R u94 Z1528 94),(R u120 Z2792 120),(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u101 Z1936 101),(R u121 Z3144 121),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2348,Z3939,(R u82 (R u65 Z843 65) 82)⟩,⟨(R u120 Z1212 120),(R Z2618 u179 179),Z4073,(R u120 Z1212 120)⟩,⟨Z1555,(R u120 Z2888 120),Z1555,Z1555⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1594,(R u121 Z2934 121),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z2143 u10 10) u58 58) u170 170),Z3319,(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨(R Z966 u67 67),(R (R Z2404 u39 39) u43 43),Z3974,(R Z966 u67 67)⟩,⟨Z1358,Z2677,Z4151,Z1358⟩⟩,⟨⟨(R u71 Z362 71),(R Z1657 u128 128),(R u57 Z3012 57),(R u71 Z362 71)⟩,⟨Z758,Z2262,Z3446,Z758⟩,⟨(R Z1046 u5 5),(R Z2484 u128 128),Z3998,(R Z1046 u5 5)⟩,⟨Z1429,Z2758,Z1429,Z1429⟩⟩,⟨⟨Z493,(R (R u36 Z1844 36) u164 164),(R u57 Z3110 57),Z493⟩,⟨Z799,Z2329,Z3753,Z799⟩,⟨(R u71 Z1169 71),(R (R (R Z2565 u18 18) u58 58) u178 178),Z4045,(R u71 Z1169 71)⟩,⟨(R u94 Z1535 94),Z2806,(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩,⟨⟨(R u74 Z574 74),Z1957,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u74 Z574 74)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2356,Z3944,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u120 Z1221 120),(R (R Z2644 u99 99) u123 123),(R (R Z4132 u43 43) u107 107),(R u120 Z1221 120)⟩,⟨Z1559,(R u120 Z2904 120),Z1559,Z1559⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1565,(R (R u120 Z2911 120) u128 128),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R u74 Z584 74),(R (R Z2059 u100 100) u103 103),Z3211,(R u74 Z584 74)⟩,⟨Z922,Z2366,Z3954,Z922⟩,⟨(R u120 Z1227 120),(R u36 Z2650 36),Z4138,(R u120 Z1227 120)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1605,(R u121 Z2944 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z716 7),(R u36 Z2234 36),Z3372,(R u7 Z716 7)⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R (R Z2434 u103 103) u107 107),Z3980,(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨Z1372,(R u120 Z2686 120),Z4157,Z1372⟩⟩,⟨⟨Z386,(R u36 Z1728 36),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z386⟩,⟨Z771,(R (R Z2273 u100 100) u107 107),Z3545,Z771⟩,⟨Z1092,(R u57 Z2490 57),Z4010,Z1092⟩,⟨Z1440,Z2773,Z1440,Z1440⟩⟩,⟨⟨Z522,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3124 57),Z522⟩,⟨Z805,Z2339,Z3820,Z805⟩,⟨Z1184,Z2595,(R (R Z4057 u43 43) u107 107),Z1184⟩,⟨(R u94 Z1546 94),(R u120 Z2837 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩⟩,⟨⟨⟨Z155,Z1580,(R u57 Z2923 57),Z155⟩,⟨Z602,(R (R Z2086 u33 33) u43 43),(R Z3237 u191 191),Z602⟩,⟨(R Z940 u3 3),Z2371,Z3959,(R Z940 u3 3)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u36 Z2657 36),(R (R Z4142 u43 43) u107 107),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2977 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z736 71),(R u36 Z2238 36),Z3386,(R u71 Z736 71)⟩,⟨(R u82 Z999 82),(R (R Z2461 u64 64) u176 176),Z3990,(R u82 Z999 82)⟩,⟨(R Z1391 u123 123),(R u37 Z2703 37),Z4167,(R Z1391 u123 123)⟩⟩,⟨⟨(R u74 Z467 74),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z3099 u123 123) u128 128),(R u74 Z467 74)⟩,⟨Z777,(R u37 Z2281 37),Z3666,Z777⟩,⟨(R u7 Z1137 7),(R u121 Z2516 121),Z4015,(R u7 Z1137 7)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u120 Z2783 120),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z551,(R u101 Z1932 101),(R u121 Z3138 121),Z551⟩,⟨(R u1 Z827 1),Z2343,Z3854,(R u1 Z827 1)⟩,⟨Z1196,Z2613,Z4070,Z1196⟩,⟨(R u94 (R Z1552 u90 90) 94),Z2850,(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z1588,(R u121 Z2931 121),(R u36 Z160 36)⟩,⟨(R Z625 u5 5),(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R Z3259 u123 123) u128 128),(R Z625 u5 5)⟩,⟨Z952,Z2380,Z3971,Z952⟩,⟨(R u121 Z1276 121),(R u36 Z2667 36),Z4147,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1634 94),(R u57 Z3001 57),(R u7 Z341 7)⟩,⟨(R u71 Z748 71),Z2242,Z3425,(R u71 Z748 71)⟩,⟨Z1025,Z2472,Z3994,Z1025⟩,⟨Z1426,(R u101 Z2729 101),Z1426,Z1426⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u36 Z1840 36) u164 164),(R (R Z3103 u123 123) u128 128),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z790,(R u101 Z2304 101),Z3701,Z790⟩,⟨(R u7 Z1148 7),Z2541,(R (R Z4042 u43 43) u107 107),(R u7 Z1148 7)⟩,⟨(R u94 Z1529 94),(R u120 Z2793 120),(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u101 Z1937 101),Z3158,(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨(R u82 Z891 82),Z2349,Z3940,(R u82 Z891 82)⟩,⟨Z1213,(R Z2620 u179 179),Z4074,Z1213⟩,⟨Z1556,(R u120 Z2891 120),Z1556,Z1556⟩⟩⟩,⟨⟨⟨Z261,Z1595,(R u121 Z2939 121),Z261⟩,⟨(R u94 (R u74 Z690 74) 94),Z2154,Z3321,(R u94 (R u74 Z690 74) 94)⟩,⟨(R Z969 u67 67),Z2411,Z3975,(R Z969 u67 67)⟩,⟨Z1361,(R u120 Z2678 120),Z4152,Z1361⟩⟩,⟨⟨(R u71 Z367 71),Z1712,(R u57 Z3014 57),(R u71 Z367 71)⟩,⟨Z761,Z2265,Z3449,Z761⟩,⟨(R Z1070 u69 69),(R Z2485 u128 128),Z4000,(R Z1070 u69 69)⟩,⟨Z1430,Z2762,Z1430,Z1430⟩⟩,⟨⟨Z496,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3111 57),Z496⟩,⟨Z801,Z2330,Z3754,Z801⟩,⟨(R u71 Z1172 71),(R (R (R Z2566 u18 18) u58 58) u178 178),Z4047,(R u71 Z1172 71)⟩,⟨(R u94 Z1536 94),Z2817,(R u94 Z1536 94),(R u94 Z1536 94)⟩⟩,⟨⟨(R u74 Z575 74),Z2011,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u74 Z575 74)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2358,Z3945,(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨(R u120 Z1223 120),(R (R Z2645 u99 99) u123 123),Z4133,(R u120 Z1223 120)⟩,⟨Z1560,(R (R u120 Z2906 120) u128 128),Z1560,Z1560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1566,(R u57 Z2919 57),(R u1 Z36 1)⟩,⟨(R u74 Z588 74),Z2064,(R (R Z3232 u64 64) u191 191),(R u74 Z588 74)⟩,⟨Z926,Z2367,Z3955,Z926⟩,⟨(R u120 Z1228 120),Z2651,Z4139,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z320 71),Z1606,(R u121 Z2973 121),(R u71 Z320 71)⟩,⟨(R u7 Z722 7),Z2235,Z3382,(R u7 Z722 7)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2435,Z3982,(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨Z1384,Z2688,Z4159,Z1384⟩⟩,⟨⟨Z387,Z1729,(R (R (R Z3076 u28 28) u58 58) u188 188),Z387⟩,⟨Z772,(R (R Z2274 u100 100) u107 107),Z3613,Z772⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R u57 Z2493 57),Z4011,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨(R Z1441 u90 90),(R Z2776 u56 56),(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨Z525,Z1905,(R u121 Z3132 121),Z525⟩,⟨Z806,Z2340,Z3822,Z806⟩,⟨Z1187,Z2601,Z4058,Z1187⟩,⟨(R u94 (R Z1547 u90 90) 94),(R u120 Z2839 120),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1584,(R u57 Z2924 57),(R u36 Z156 36)⟩,⟨Z605,(R u121 Z2096 121),Z3251,Z605⟩,⟨Z945,Z2372,Z3960,Z945⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u36 Z2661 36),(R (R Z4144 u43 43) u107 107),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨Z334,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2978 121),Z334⟩,⟨(R u71 Z739 71),Z2239,Z3388,(R u71 Z739 71)⟩,⟨(R u82 Z1000 82),Z2462,(R (R Z3991 u43 43) u107 107),(R u82 Z1000 82)⟩,⟨(R Z1392 u123 123),(R u37 Z2706 37),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨(R u74 Z470 74),(R u36 Z1822 36),(R (R Z3100 u123 123) u128 128),(R u74 Z470 74)⟩,⟨Z778,(R u37 Z2285 37),Z3668,Z778⟩,⟨(R u7 Z1139 7),(R u121 Z2519 121),Z4034,(R u7 Z1139 7)⟩,⟨(R u94 Z1475 94),(R u120 Z2790 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩,⟨⟨Z553,(R u101 Z1933 101),(R u121 Z3142 121),Z553⟩,⟨(R (R Z833 u18 18) u145 145),Z2345,Z3866,(R (R Z833 u18 18) u145 145)⟩,⟨Z1199,Z2614,(R (R Z4071 u43 43) u107 107),Z1199⟩,⟨Z1553,(R Z2858 u103 103),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z1589,(R u121 Z2932 121),(R u36 Z161 36)⟩,⟨Z652,(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R Z3260 u123 123) u128 128),Z652⟩,⟨Z958,Z2382,(R (R Z3972 u43 43) u107 107),Z958⟩,⟨(R u121 Z1277 121),(R u120 Z2674 120),Z4148,(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1643 94),(R u57 Z3003 57),(R u7 Z342 7)⟩,⟨(R u71 Z749 71),(R u36 Z2243 36),Z3427,(R u71 Z749 71)⟩,⟨Z1028,Z2479,Z3996,Z1028⟩,⟨Z1427,Z2748,Z1427,Z1427⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u36 Z1842 36) u164 164),Z3105,(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,⟨Z791,(R u101 Z2310 101),Z3746,Z791⟩,⟨(R u71 Z1163 71),(R (R Z2562 u58 58) u178 178),Z4043,(R u71 Z1163 71)⟩,⟨(R u94 Z1530 94),(R u120 Z2794 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R u101 Z1939 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z571 u28 28) u140 140)⟩,⟨(R u82 Z894 82),Z2351,Z3941,(R u82 Z894 82)⟩,⟨(R u120 Z1215 120),(R (R Z2641 u99 99) u123 123),Z4076,(R u120 Z1215 120)⟩,⟨Z1557,(R u120 Z2892 120),Z1557,Z1557⟩⟩⟩,⟨⟨⟨Z264,Z1597,(R u121 Z2940 121),Z264⟩,⟨(R u94 (R u74 Z695 74) 94),(R u74 Z2158 74),Z3322,(R u94 (R u74 Z695 74) 94)⟩,⟨Z970,Z2412,Z3977,Z970⟩,⟨(R (R Z1363 u28 28) u155 155),(R u120 Z2680 120),Z4153,(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z368 71),(R u36 Z1724 36),Z3052,(R u71 Z368 71)⟩,⟨Z764,Z2268,Z3469,Z764⟩,⟨Z1076,(R Z2486 u128 128),Z4002,Z1076⟩,⟨Z1437,Z2770,Z1437,Z1437⟩⟩,⟨⟨Z499,(R u101 Z1891 101),(R u57 Z3112 57),Z499⟩,⟨Z802,Z2332,Z3756,Z802⟩,⟨(R u71 Z1174 71),(R (R (R Z2567 u18 18) u58 58) u178 178),Z4048,(R u71 Z1174 71)⟩,⟨(R u94 Z1540 94),(R (R Z2829 u39 39) u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩,⟨⟨(R u74 Z576 74),(R (R Z2035 u39 39) u56 56),(R u94 Z3193 94),(R u74 Z576 74)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2359,Z3951,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R u120 Z1224 120),(R (R Z2646 u99 99) u123 123),Z4134,(R u120 Z1224 120)⟩,⟨Z1562,(R (R u120 Z2907 120) u128 128),Z1562,Z1562⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2429313 ok2429313)
