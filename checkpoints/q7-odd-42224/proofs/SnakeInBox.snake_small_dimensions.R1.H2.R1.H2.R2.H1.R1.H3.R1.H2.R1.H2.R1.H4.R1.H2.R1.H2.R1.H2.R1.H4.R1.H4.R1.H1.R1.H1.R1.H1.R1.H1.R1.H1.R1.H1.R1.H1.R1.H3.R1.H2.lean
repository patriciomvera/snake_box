import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 155653) (lf 132504104607919) (lf 132507057823949) (lf 11543371820)) (node (lf 10134659219) (lf 106115557105825) (lf 3187075) (lf 16644595832)) (node (lf 2214813709) (lf 1712209) (lf 3490121) (lf 2214813709)) (node (lf 30239321546787) (lf 14832804045) (lf 11275395112) (lf 30239321546787))) (node (node (lf 10000343173) (lf 417811) (lf 1974385) (lf 13893009460)) (node (lf 117108257235091) (lf 46734143692805) (lf 3260687) (lf 14362992726)) (node (lf 6509830175) (lf 1744981) (lf 3539287) (lf 6509830175)) (node (lf 1333091880732508196) (lf 1585320401457348640) (lf 1867783) (lf 1333091880732508196))) (node (node (lf 40134925950981) (lf 1499302) (lf 3080313) (lf 15302311990)) (node (lf 47832447000599) (lf 1477224663142137864) (lf 3211559) (lf 126458065109076)) (node (lf 11208532131) (lf 1540282755446358038) (lf 3391851) (lf 11208532131)) (node (lf 11678343330) (lf 129757943210148) (lf 10201137176) (lf 11678343330))) (node (node (lf 9961593105864873607174) (lf 12953559213) (lf 1810621) (lf 136352327729216)) (node (lf 1261025489527685128) (lf 14832771277) (lf 3522871) (lf 16107995248)) (node (lf 125905692565667) (lf 136904298930329) (lf 3424633) (lf 125905692565667)) (node (lf 16040452267) (lf 136904835915945) (lf 11274879016) (lf 16040452267)))) (node (node (node (lf 1204357) (lf 132504104607917) (lf 15906676909) (lf 123156845821996)) (node (lf 46730922074131) (lf 140750441906336) (lf 3326211) (lf 1695816)) (node (lf 6241624097) (lf 53331750363153) (lf 3244363) (lf 6241624097)) (node (lf 56628540153895) (lf 69825498701915) (lf 12214919222) (lf 56628540153895))) (node (node (lf 13221666949) (lf 1387141674136125460) (lf 1657386792527724592) (lf 15302295604)) (node (lf 117110136316053) (lf 125907840311429) (lf 3522835) (lf 1867983)) (node (lf 4362346513) (lf 1531274456545656852) (lf 3375457) (lf 4362346513)) (node (lf 1333091880732491784) (lf 141302345441489) (lf 16107233392) (lf 1333091880732491784))) (node (node (lf 79791760605864921497911300) (lf 12282282134) (lf 3080313) (lf 12214845494)) (node (lf 100615582834835) (lf 12175328519692063703106) (lf 3424553) (lf 123159664394326)) (node (lf 1351717) (lf 119311441649815) (lf 3285391) (lf 1351717)) (node (lf 103915728511141) (lf 1612349146651181126) (lf 117657945423896) (lf 103915728511141))) (node (node (lf 1695903) (lf 532527) (lf 8523735135) (lf 1597519)) (node (lf 119307280507029) (lf 15906611405) (lf 3440961) (lf 136354877866086)) (node (lf 125905692598437) (lf 6376104027) (lf 3539321) (lf 125905692598437)) (node (lf 35737416622121) (lf 136905372803241) (lf 117659019165736) (lf 35737416622121)))) (node (node (node (lf 1335431) (lf 132504104607889) (lf 62129856929895) (lf 136350985551916)) (node (lf 3556974613) (lf 565315) (lf 3449251) (lf 1867848)) (node (lf 270367) (lf 132506252353741) (lf 3391829) (lf 270367)) (node (lf 127005875314855) (lf 69825364451415) (lf 1105992) (lf 127005875314855))) (node (node (lf 319495) (lf 103915996881045) (lf 9445818464107210014896) (lf 12080627764)) (node (lf 954862087250813074) (lf 56630687899719) (lf 3326231) (lf 16107823216)) (node (lf 53330676293657) (lf 121510330671253) (lf 3490145) (lf 53330676293657)) (node (lf 128104984289445) (lf 9445746396616225063072) (lf 1106046) (lf 128104984289445))) (node (node (lf 3020005381) (lf 4094074925) (lf 17181909208) (lf 12885549120)) (node (lf 118209782161559) (lf 1679437) (lf 3522861) (lf 136353804124246)) (node (lf 29140078370853) (lf 136903762043093) (lf 3482023) (lf 29140078370853)) (node (lf 8707709974640019669132) (lf 128108608413863) (lf 131951596797976) (lf 8707709974640019669132))) (node (node (lf 3288604689) (lf 8523358239) (lf 17249018049) (lf 15033172035)) (node (lf 119307817394325) (lf 663631) (lf 3178821) (lf 16644030584)) (node (lf 99517413499013) (lf 6510321755) (lf 3359103) (lf 99517413499013)) (node (lf 62126769446957) (lf 7449976939) (lf 131952670539816) (lf 62126769446957)))) (node (node (node (lf 873787397950718084) (lf 3557187619) (lf 69826572574767) (lf 12080144436)) (node (lf 3556941829) (lf 1614019) (lf 3326217) (lf 1032264)) (node (lf 14966579355) (lf 6107603027) (lf 3408215) (lf 14966579355)) (node (lf 6715398561535624495238) (lf 123160269275294) (lf 14228185172) (lf 6715398561535624495238))) (node (node (lf 1368199) (lf 12148048020) (lf 811059) (lf 13893025846)) (node (lf 17044108140563) (lf 44535120437257) (lf 3490073) (lf 1695870)) (node (lf 123705863905425) (lf 120960574849172) (lf 3359079) (lf 123705863905425)) (node (lf 3154485291) (lf 13060772241828601151522) (lf 100065759117336) (lf 3154485291))) (node (node (lf 385041) (lf 4362575925) (lf 2105565) (lf 123158187999296)) (node (lf 1253401) (lf 7315497029) (lf 3506485) (lf 131956428636256)) (node (lf 95119098552483) (lf 136903762043033) (lf 3424627) (lf 95119098552483)) (node (lf 11879702699) (lf 132506789404901) (lf 98967321215016) (lf 11879702699))) (node (node (lf 1204243) (lf 8523276335) (lf 141303956250849) (lf 15435874371)) (node (lf 972865490711117960) (lf 1712335) (lf 3375433) (lf 972865490711117960)) (node (lf 6641602578041397330052) (lf 6510321741) (lf 3506559) (lf 6641602578041397330052)) (node (lf 97318524526761) (lf 62129722712109) (lf 100067101294636) (lf 97318524526761))))) (node (node (node (node (lf 286739) (lf 106114751766697) (lf 16175177933) (lf 13892943916)) (node (lf 84672462880915) (lf 141300197630113) (lf 3195139) (lf 1032259)) (node (lf 6241394715) (lf 62127843418185) (lf 3539273) (lf 6241394715)) (node (lf 56627600613411) (lf 123160135106764) (lf 11543830572) (lf 56627600613411))) (node (node (lf 10000375941) (lf 1482805) (lf 1657386792662171728) (lf 116560312827956)) (node (lf 117110136283283) (lf 11953832472922519257092) (lf 3293455) (lf 15033172047)) (node (lf 2214797329) (lf 1531274456545771588) (lf 3359067) (lf 2214797329)) (node (lf 10920688686960707141640) (lf 12986944728738600452128) (lf 1867911) (lf 10920688686960707141640))) (node (node (lf 22541666230281) (lf 1499286) (lf 3080313) (lf 126456051843126)) (node (lf 47832446984211) (lf 647245) (lf 3309863) (lf 131955623329876)) (node (lf 11476967587) (lf 1540278906820018198) (lf 3441003) (lf 11476967587)) (node (lf 1417261) (lf 127558718357668) (lf 10201194520) (lf 1417261))) (node (node (lf 1302673) (lf 12685058221) (lf 17248919741) (lf 12885934144)) (node (lf 1261025489527668744) (lf 14832738501) (lf 3359035) (lf 16644866168)) (node (lf 125906229436579) (lf 1117015867454570708) (lf 3449251) (lf 125906229436579)) (node (lf 16040452263) (lf 136905372803301) (lf 11274936360) (lf 16040452263)))) (node (node (node (lf 1335429) (lf 106114751733905) (lf 15906480301) (lf 15302230060)) (node (lf 3556941843) (lf 1153027620096835744) (lf 3350935) (lf 14227767368)) (node (lf 10478164998020239933460) (lf 62127843385361) (lf 3342667) (lf 10478164998020239933460)) (node (lf 88859811120685952352403462) (lf 69825498701911) (lf 12885426183) (lf 88859811120685952352403462))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 141303419314385) (lf 126455917625396)) (node (lf 117110136283269) (lf 125908377182341) (lf 3211543) (lf 15435874383)) (node (lf 6509830161) (lf 121510599237829) (lf 3408225) (lf 6509830161)) (node (lf 97318121824421) (lf 9445746397716005191888) (lf 16643981319) (lf 97318121824421))) (node (node (lf 92918464454789) (lf 1414163271698956314) (lf 141303956185305) (lf 12885450816)) (node (lf 118207768879251) (lf 1695949) (lf 3457321) (lf 15302574166)) (node (lf 24741763391523) (lf 122060287959238) (lf 3375473) (lf 24741763391523)) (node (lf 130304007577765) (lf 1612349146651181094) (lf 123155503644696) (lf 130304007577765))) (node (node (lf 1695919) (lf 532511) (lf 210015244632158) (lf 1695939)) (node (lf 88520954929289) (lf 14832738445) (lf 3506497) (lf 15436071014)) (node (lf 99517145063557) (lf 12765570287955625000986) (lf 3187075) (lf 99517145063557)) (node (lf 35737416605737) (lf 1117024664621465828) (lf 123156577386536) (lf 35737416605737)))) (node (node (node (lf 1335443) (lf 8855234388183685070992) (lf 69826572574827) (lf 11543756844)) (node (lf 5704458261) (lf 581699) (lf 3482023) (lf 15435874376)) (node (lf 253975) (lf 123709085556881) (lf 3424597) (lf 253975)) (node (lf 100617059360931) (lf 69825364418591) (lf 1695751) (lf 100617059360931))) (node (node (lf 581639) (lf 103366241058964) (lf 9445818464107209818288) (lf 105565330604086)) (node (lf 954862087049461892) (lf 98531217821735768159698950) (lf 3408153) (lf 16643981391)) (node (lf 106113677910169) (lf 120960776315076) (lf 3514795) (lf 106113677910169)) (node (lf 792726454291169416) (lf 7181492323) (lf 92369177608216) (lf 792726454291169416))) (node (node (lf 5167751181) (lf 499765) (lf 16712007896) (lf 13893107776)) (node (lf 118209782145171) (lf 5436448837) (lf 3375413) (lf 14362329174)) (node (lf 24741763391493) (lf 119311441764505) (lf 3506545) (lf 24741763391493)) (node (lf 8707709976289488437388) (lf 130857454854342) (lf 136349643374616) (lf 8707709976289488437388))) (node (node (lf 5436088337) (lf 1040439) (lf 17248952545) (lf 15033983072)) (node (lf 720660063086346376) (lf 647239) (lf 3195205) (lf 720660063086346376)) (node (lf 125906229502117) (lf 6241869909) (lf 3383707) (lf 125906229502117)) (node (lf 35737416572945) (lf 7181459499) (lf 136350717116456) (lf 35737416572945)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 69826438291503) (lf 13087703092)) (node (lf 5704425477) (lf 1630403) (lf 3162383) (lf 14227767375)) (node (lf 14966579351) (lf 5704933395) (lf 3424599) (lf 14966579351)) (node (lf 8486285992611741450374) (lf 122609909481630) (lf 14362402902) (lf 8486285992611741450374))) (node (node (lf 1630343) (lf 1499191) (lf 679987) (lf 116560447045686)) (node (lf 30238247673875) (lf 1477224663142154308) (lf 3522841) (lf 117661971955796)) (node (lf 123708011454617) (lf 1761367) (lf 3424615) (lf 123708011454617)) (node (lf 3020251171) (lf 130307766132901) (lf 105563317338136) (lf 3020251171))) (node (node (lf 647185) (lf 4094074925) (lf 2105533) (lf 15302393920)) (node (lf 10330320810210796666888) (lf 7315628109) (lf 3522869) (lf 136354475212896)) (node (lf 99517145063587) (lf 136904298930389) (lf 3252619) (lf 99517145063587)) (node (lf 11879702695) (lf 136904835916005) (lf 100066832859176) (lf 11879702695))) (node (node (lf 1543675923) (lf 8523276319) (lf 141303956250817) (lf 15436636262)) (node (lf 253979) (lf 1695943) (lf 3408201) (lf 253979)) (node (lf 8412490009117514285188) (lf 6241820749) (lf 10200743943) (lf 8412490009117514285188)) (node (lf 106114751783085) (lf 62129722466349) (lf 105564659515436) (lf 106114751783085))))) (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 16175177901) (lf 116559775957036)) (node (lf 1220629) (lf 106115489988768) (lf 3227907) (lf 1597566)) (node (lf 6241345549) (lf 62128917192781) (lf 3162443) (lf 6241345549)) (node (lf 30239724216359) (lf 1826911) (lf 12080021511) (lf 30239724216359))) (node (node (lf 11074117765) (lf 11363464594523139899412) (lf 1657386792662171696) (lf 117659824472116)) (node (lf 99516071190661) (lf 11953868503918561476612) (lf 3326223) (lf 15034081376)) (node (lf 4362346521) (lf 1531274456545771540) (lf 3162463) (lf 4362346521)) (node (lf 1333088032240467976) (lf 1585320401457250336) (lf 15435874311) (lf 1333088032240467976))) (node (node (lf 40134926016521) (lf 12282282134) (lf 3080313) (lf 131953610063926)) (node (lf 84022336846697872777953286) (lf 745551) (lf 3375401) (lf 136353669906516)) (node (lf 11476983971) (lf 1540282755446259734) (lf 3195245) (lf 11476983971)) (node (lf 90671650296583557193433100) (lf 129757741613220) (lf 13892780056) (lf 90671650296583557193433100))) (node (node (lf 1433745) (lf 105565801316524) (lf 17248788669) (lf 1597512)) (node (lf 88520954929301) (lf 15906480325) (lf 3350935) (lf 1867902)) (node (lf 99517413531813) (lf 1008925627905638552) (lf 3473785) (lf 99517413531813)) (node (lf 1450033) (lf 132506789388457) (lf 13892911144) (lf 1450033)))) (node (node (node (lf 1597573) (lf 132504104607913) (lf 1080994217999302828) (lf 126455380754476)) (node (lf 46732801122323) (lf 140750441808032) (lf 3391749) (lf 14362001480)) (node (lf 10478164998020239884300) (lf 62128917192721) (lf 3342673) (lf 10478164998020239884300)) (node (lf 100616656707747) (lf 53332690001951) (lf 12886007872) (lf 100616656707747))) (node (node (lf 73735) (lf 11363464594523139899412) (lf 132506789224625) (lf 131953475846196)) (node (lf 810731505810817156) (lf 954875284410613892) (lf 3227927) (lf 15436734566)) (node (lf 6510092321) (lf 121510599237781) (lf 3440993) (lf 6510092321)) (node (lf 92919941079177) (lf 9445746397716005126304) (lf 16644104312) (lf 92919941079177))) (node (node (lf 92919001391241) (lf 1548349) (lf 140754200363224) (lf 13087801408)) (node (lf 100615985504407) (lf 1679555) (lf 3506473) (lf 126458199326806)) (node (lf 29139809902627) (lf 118761685827734) (lf 3441009) (lf 29139809902627)) (node (lf 103915460010125) (lf 1612345298024710182) (lf 15302066200) (lf 103915460010125))) (node (node (lf 927837191354318982) (lf 1040449) (lf 17249018097) (lf 14228676692)) (node (lf 119307817394327) (lf 15906480269) (lf 3522881) (lf 136355548954736)) (node (lf 125906229469349) (lf 1810525) (lf 3219847) (lf 125906229469349)) (node (lf 26941055115281) (lf 1080992019110461608) (lf 15302197288) (lf 26941055115281)))) (node (node (node (lf 1597587) (lf 3691421747) (lf 69826572574823) (lf 100067638165556)) (node (lf 46730922074117) (lf 680003) (lf 3514795) (lf 16107044936)) (node (lf 6375596055) (lf 1080987069898670284) (lf 3490133) (lf 6375596055)) (node (lf 127005875298467) (lf 105785658223678075989245982) (lf 1105999) (lf 127005875298467))) (node (node (lf 1122439) (lf 12617949348) (lf 9445818463007429755056) (lf 13087719478)) (node (lf 954862087250813060) (lf 963883583311200390) (lf 3424537) (lf 16644694136)) (node (lf 123708011454623) (lf 120960776315028) (lf 3539297) (lf 123708011454623)) (node (lf 1044931881915957384) (lf 6913024035) (lf 94568200896536) (lf 1044931881915957384))) (node (node (lf 112159850864772) (lf 499757) (lf 140754200363224) (lf 116561118134336)) (node (lf 118209782210711) (lf 6241787981) (lf 3391797) (lf 15302656096)) (node (lf 29139809902597) (lf 136904298930391) (lf 3539313) (lf 29139809902597)) (node (lf 3288719399) (lf 127558852591782) (lf 10201579544) (lf 3288719399))) (node (node (lf 11879456905) (lf 1040431) (lf 17248952513) (lf 1867843)) (node (lf 972865490711134356) (lf 778319) (lf 3227973) (lf 972865490711134356)) (node (lf 125905692565637) (lf 53332555767885) (lf 3408255) (lf 125905692565637)) (node (lf 62126769446953) (lf 13355938164705535475754) (lf 11275321384) (lf 62126769446953)))) (node (node (node (lf 4630814725) (lf 450611) (lf 131957436039342) (lf 12080185396)) (node (lf 5704687637) (lf 1613893) (lf 3211535) (lf 14228774996)) (node (lf 1318945) (lf 6107619411) (lf 3473751) (lf 1318945)) (node (lf 1384489) (lf 1843297) (lf 15033171975) (lf 1384489))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 203416228479026) (lf 117659958689846)) (node (lf 47830433718291) (lf 1477220814650114056) (lf 3490077) (lf 123159530176596)) (node (lf 123708011454609) (lf 52232641372183) (lf 3457383) (lf 123708011454609)) (node (lf 7181017131) (lf 128108474179749) (lf 10201096216) (lf 7181017131))) (node (node (lf 647199) (lf 106115557138605) (lf 1941725) (lf 126456722931776)) (node (lf 1261025489527685140) (lf 7315496973) (lf 3359031) (lf 15033417824)) (node (lf 125905424130211) (lf 123709622493337) (lf 3375481) (lf 125905424130211)) (node (lf 16040468655) (lf 128108608659625) (lf 105564391079976) (lf 16040468655))) (node (node (lf 1812127763) (lf 1581121) (lf 141303956119745) (lf 16107724912)) (node (lf 221203) (lf 1827023) (lf 3424585) (lf 221203)) (node (lf 8412526037914533249156) (lf 15101305045) (lf 10201653272) (lf 8412526037914533249156)) (node (lf 106114751783081) (lf 1639370194860736556) (lf 13087637548) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 15906676941) (lf 117659287601196)) (node (lf 1677893651) (lf 140750441906352) (lf 3252619) (lf 647240)) (node (lf 6241394709) (lf 62128917192777) (lf 3195211) (lf 6241394709)) (node (lf 56628003282983) (lf 53332690034775) (lf 12080701492) (lf 56628003282983))) (node (node (lf 11074183301) (lf 1387141674136125476) (lf 1657386792661942320) (lf 123157382692916)) (node (lf 117108257235077) (lf 125908377247941) (lf 3490067) (lf 1867855)) (node (lf 6509830169) (lf 1531270608053633044) (lf 3318163) (lf 6509830169)) (node (lf 1333091880732508168) (lf 1585320401323032608) (lf 15436144742) (lf 1333091880732508168))) (node (node (lf 40134926082057) (lf 12282282134) (lf 3080313) (lf 136351656640566)) (node (lf 84023517546408279781031942) (lf 876623) (lf 3408169) (lf 14228111444)) (node (lf 93469629776035) (lf 122610110881991) (lf 3244397) (lf 93469629776035)) (node (lf 90673421238057828838834188) (lf 1892455) (lf 116558433779736) (lf 90673421238057828838834188))) (node (node (lf 1433759) (lf 532535) (lf 140753327849660) (lf 1695811)) (node (lf 84122774184073) (lf 13758931085) (lf 3408193) (lf 131956831289446)) (node (lf 95119098552453) (lf 1117012018962530456) (lf 3506553) (lf 95119098552453)) (node (lf 26941189365801) (lf 136904835899561) (lf 116559507521576) (lf 26941189365801)))) (node (node (node (lf 1204359) (lf 132503030800529) (lf 1957999) (lf 131952938975276)) (node (lf 1677893637) (lf 1153027620096835744) (lf 3416479) (lf 15033172040)) (node (lf 2214846487) (lf 101553901283135817486237712) (lf 3375445) (lf 2214846487)) (node (lf 100617059377319) (lf 69825498701855) (lf 1597575) (lf 100617059377319))) (node (node (lf 188423) (lf 1387141674136010772) (lf 9445818464107210014928) (lf 136351522422836)) (node (lf 954846693886673028) (lf 1630279) (lf 3277079) (lf 16107044943)) (node (lf 53328528744465) (lf 119311307415701) (lf 3473761) (lf 53328528744465)) (node (lf 128104447402149) (lf 9445746397715736690848) (lf 1032199) (lf 128104447402149))) (node (node (lf 756683911430455428) (lf 4362575925) (lf 17181909224) (lf 12885491776)) (node (lf 118208171548823) (lf 13826097346) (lf 3522857) (lf 131955757547606)) (node (lf 29140078338083) (lf 122060220711062) (lf 3457393) (lf 29140078338083)) (node (lf 8707709976289488486540) (lf 1612349146650951718) (lf 126454038577176) (lf 8707709976289488486540))) (node (node (lf 5435957257) (lf 8523358255) (lf 17249018081) (lf 14362894422)) (node (lf 119307280507017) (lf 8707854109071898083468) (lf 3547567) (lf 16107159664)) (node (lf 125905424130181) (lf 53332555817045) (lf 3416479) (lf 125905424130181)) (node (lf 62125695672361) (lf 1117024664621465768) (lf 126455112319016) (lf 62125695672361)))) (node (node (node (lf 1597603) (lf 434227) (lf 62129856897071) (lf 105565196386356)) (node (lf 46732801155093) (lf 811075) (lf 3547567) (lf 16643981384)) (node (lf 14966595743) (lf 5839167571) (lf 3359063) (lf 14966595743)) (node (lf 127005875364007) (lf 123710025162911) (lf 1695879) (lf 127005875364007))) (node (node (lf 1237127) (lf 12617949332) (lf 811091) (lf 12214403126)) (node (lf 1237015) (lf 1035941177349128326) (lf 3473689) (lf 1032271)) (node (lf 106113677861009) (lf 118761551593620) (lf 3195235) (lf 106113677861009)) (node (lf 1044931881915941000) (lf 7181459491) (lf 98966247473176) (lf 1044931881915941000))) (node (node (lf 112161729912964) (lf 35738221977645) (lf 2105581) (lf 117660629778496)) (node (lf 7895918115861830975622) (lf 6241755205) (lf 3473717) (lf 126458870415456)) (node (lf 29140078338053) (lf 123709622509721) (lf 3359091) (lf 29140078338053)) (node (lf 909359) (lf 130857387475110) (lf 94569274638376) (lf 909359))) (node (node (lf 7674638256168252833928) (lf 1040415) (lf 17248821441) (lf 1867971)) (node (lf 972865490711134344) (lf 909391) (lf 3342663) (lf 972865490711134344)) (node (lf 125906229436549) (lf 6510321749) (lf 3441023) (lf 125906229436549)) (node (lf 62125695639569) (lf 1941613) (lf 98967589650476) (lf 62125695639569)))) (node (node (node (lf 78582687194285503361908741) (lf 417827) (lf 131407076245678) (lf 12080242740)) (node (lf 99516071190675) (lf 46734412161093) (lf 3244303) (lf 14362001487)) (node (lf 4362346527) (lf 5839151123) (lf 3490135) (lf 4362346527)) (node (lf 22542605918217) (lf 1585320401457348688) (lf 15033491552) (lf 22542605918217))) (node (node (lf 22541666164741) (lf 12282282134) (lf 2039929) (lf 123157516910646)) (node (lf 30238650343447) (lf 1477224663142154248) (lf 3522845) (lf 15302557780)) (node (lf 2617548835) (lf 1540282755446358086) (lf 3539303) (lf 2617548835)) (node (lf 11678351531) (lf 129757943210180) (lf 13087473688) (lf 11678351531))) (node (node (lf 647215) (lf 12953559221) (lf 1941693) (lf 131954281152576)) (node (lf 1261021641035644936) (lf 14027432133) (lf 3473719) (lf 15436906598)) (node (lf 99517413499043) (lf 136903762026649) (lf 3408249) (lf 99517413499043)) (node (lf 11745452199) (lf 136905372803303) (lf 13087604776) (lf 11745452199))) (node (node (lf 82814444134824463330082835) (lf 1441187618913386528) (lf 141303419248833) (lf 16643981379)) (node (lf 745499) (lf 1958095) (lf 3457353) (lf 745499)) (node (lf 1368103) (lf 15101305037) (lf 11274616839) (lf 1368103)) (node (lf 132503030849705) (lf 16175177957) (lf 11543314476) (lf 132503030849705))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x116c37284d509d61d2c2fa44eb83e2116c37284d50892159424984cb09d51c6e17383c489d716c434282350ebe05240b985d50c26011c0f581a883e31a1435c82cf0dca101c26a84eb0de21c6c126825f08c2098c331861303e217d40f587550fde17523aac4d50e36098c309825f0cc61a1435c82cf0dca101c27586f1049a11840f885f503d616c43f9811d0eaa052439182310892159424984cb035200f407980c90f6b099c3244755825a1b741e28239053a0b7c04287b50eaa1b4a3f9c4d50e36098c309825f0cc61a1435c82cf0dca101c27586f1049a11840f885f503d613b2247c3d9078107c60b683c1078a08e41f2829d05be021437781f10882157c24785110eb21d8436e86d309da1ed608e812507620d5c2ea471b89d61bc434286b9059e1b9420384d508ce1ed417186dd078a05b438d85f48fe3024c3f1471b8b621a1411b875f010a175425cc7e3092b12e424a8567088913ae37284d506421a1435c85b1089e0f9c1ed83e3056e1144275866304be1c6c11a82370ebe0d94391817301020d3c1cc806300ce084c14344eb8dca1a1426a844f07c61bbc1f385f503ea11442d887f10baa0d8436e83070ebe0934096837704fe13ac1d347f18dca113c1f186ef07ce17d40fa87ef808e099c324812501260904071817f0972069c24a84cc8fd711b438247e588de1b723eac307074d142628482c88fa304c40fa87c5808e06a407184cb0aa212da2b8c44f07a60f5423685708f1303441a644d58faa18c412984d50dc91bee23886628a2b0f9c22744d58c62085c3f2822709b2125428a84d5091e131c3e886f10d721a1404e87890cc611c43f786dd0df61f8434c86130f8a0f8c1f386ef0bea07bc3f547ef89b2125428a84d5091e12cc1bb87ef07ce1a642fa8325062e1b4c3f185d50fdb0d6422847e3824e1fa23c4c631013a085c3f2822709aa123c27387d10de21fb4236846f0fc61bbc36e81f503e204b42fa86130f1205a41e047ed813a136424a85150fda1b741bb812d0f121fbe1df829d06511e261f183e70dde17d40fa87888fdb136424a851509aa123c26386990f8a0f8c1f386ef0bea07d43f5c1a9008e1f9c2ea47c5889a1f141aa8327062e1b4a3f2c7d10de218c410b86850d720b3c0a483c1078a0f8c1f382df05c61bbc2fa81510c261f84331824f03ea027411484d5091e139c3f187e504fd1fa602380e28fcf0d8422847e5823a049409685d50dba0d841d847e388de09fc09686dc8fc3098423884668fbf034412147dd829208aa3e2c29d0f891f6e1ee83c08fb3034c12247d7812e0c9a3eac6850d720b3c3e9c4070dc91f463e686308f9f06443db47cd813a1f2e12987c68f9302740e047c7842e0702075c0eb03651f161df86e48f87101c1e047b384a207020efc18d048107063d98448828b077c0a281c08f7f011c22487bf01bd1f0622480dd0f7f159c3dec53309711eee12882170e251ee618382be8f6f0344122471b84be1c6c3dac6fb08cd1ece37b82288f6306240d247a18f420b8c16747af87c611ec22747ad888a1bdc11347ab812e08ba28bc5730a2d1ea609b820b05191c7638e83328f4f05bc15583c28ae3078c20e4505819a01b2108c5710ae6134a0ffc1ff00d90806108820100d91206240850505911e9610b824f044d1e8e2b684828f43119c20182ce8f3f0c5c1a045138ac6144a211c4150845141e28382c8897b125425e479d82da08e23cdc48f0a220c9a379c55f0de51e6610b87948f2f196c1ff865e8f2b1c44116448b89620b24245850a8f2706d40a081b68f23085c115478f831e01b23c6c71504591e2e0af8750880b10142334789845e1e0e3c184d48f0f110c3c2c4930ac91d763ae83268eab111418b87548f07123c273827e89db13b413f478182ca1d423bfc3ff07811df6238844e8ef705a432d47798e2208aa3bbc35f0eeb11c42284773831e08fa3b8c46f0cb11dbe0c6824483fb07f40c781b48edb124c26b44bf892e12fa3b5c1fd00d91da63ae87588ecf056c11a476584be08d2248c3a7092214b23b1c6ff08cd1d8618b83268ebf08d411b809f0e451c3e2488561088513b638784ec8ebb1d4c223475b813e08da3acc37706511d5e12e82348eab0c9c3a9c6fd0abd1d4613182348cdb19b400c474f8c3a05b4348474d84be1d2e0b682348e9311dc1d8474784be119a3a2c61708e218ba3a1c407078a0b8c233474186a2114239fc41708221cf603082c9093a15b4283473b87c6113239cc3db089d13ae27585318a6614c219bc44b077a0cda39bc35f08a51cd6212846b0e671ca42a54731814608da29dc5630a751cbe054872d84be08da270c49709c11cae1bb812d07411ca62b985708e4f0e2c1d0472583d6049413f472382c605dc00c4721870a11aa38fc457077e1c7615382ce8a3715dc2b1851a8e37101c1674719892e136a38bc4d50ade12ca38ac70b09b1155e2ab843c89ef13dc252c06109161292389c151044d1c4626d870f888e125c2b4470d810a08da385c4950a29050e0e981cf02860702384c35f08a114e62b9853889bb15cc26e47078012004c0bd470587d2113a243c00500c2120c2b6849c890b001424384848e0708541144701892e13b237fc381059d1bf62b785108df70dfc16746f9800a0b24242855b0a111bde2af86f58ade1352379c4410cc1) (q (ReplayFast.packedGroup 6 0x19ee35485fd002e19de00a85368ce70c6c192466f84e61bec3b1466d8c42119c201866b802e005400685448cd3005c00a800d0a9d199630b87450c4209843f085fd0816005c00a85448c9b098c233856b051e072c3a8456b88ce102c32985fd002e15aa2d4c5c504c216a2112c091044918d604b822882bf057c11a45a98bfa16a230dc3050e7917f6233840b0019177e23683df87be113a2dfc015002e14922bec12706ee15f43f845ad88ce102c2cb45a988ce102c2d1c017002a156a2cfc0470f7115be233840b0137005c2b7401f81360144150804102a6007a0c2c2730de106060c281808b37101c371459984be0a222cbc017002a15622cac4710ee106060c087a08b23097c314458f85420ca22c1c09308e211bc236864f0cb2197c1bb81270b031f8c2bec307096a204a2b9c7a1030a079c0d344f78302052c0d2429385e613dc149421980c6084a03bc21904361212025c04b00ed15be00a85428adb0a6419c456b802a153a00cc5a90031158e2cf85628ab715f42ad45598b5a15622a8c5890aa1153e2c6854e8a8b161c2a245438b3219b22a0c59b0a8514f62d385408a6f168c29e45338b6214da293c5810a6514962c185268a47164429242cf8b2e0b3a272c59509c90a6e01d829a856b0bec15a42b785f60ada156c5970a450a4e179829305590b3e2c782ce802f005c167400d801a0b3a00ac015059d006633e80188ac719cc00c455b8b7e00622acc6810031154631a80188a9f193400c45458c3600622a1c66f0031150633d80188a7b19dc00c45378d0a0062299c5df0031149e2fe80188a4b199400c45238cd60062272c66900310a6e14d8018859b0b3400c429985320062002c4e5000912c627284b08933139424c40618a4e0182256c55b09590e562b683948a0f15b428344838ada120a28fc56d0a8913ce2b684f2891b15ac24644ef8ad6149203fc4ef00fd133e27784ce89a313bc268443d8ac610f227ec56309f9127e2b7849e803f15bc00f449b8a66126a280c5330a3d13fe2998500895315442a744a78aa214f2251c55109fd0dae2b9836a887b156421e43f58a860fd224fc54107e90e5629b839486d7148c1b5407f895201fa24dc4a700fd01862518060891b126c0304489893e018200fc48d003d001624480048f4300bc40743b9852e20420c5c2990f4100c6018818a818b00bc0624395852e0ee2187c2f1061d0a8e14882a285670bd41ca42a585220a92024c02d00910ab601982b2818f00bc063404f85320ab201ac035009d0c5617c831481af00dc06b419b8072066a0ccc03903310e6617e8398883b0bfc20e439b85fa0e6a15ac29b0569107e17f841e856f0a6c15b44a189420182255c0050f4612aa241c4830009138e2b984e2907b034c12145578ae6155a404c17f04791446394855c81ab035412144db8ad2157c277856f09b61444174c8090451073e17482eb039d0b8617082e908650e4e1c983910e79152617e82f9075d120624084f089431524250483b861a07dc21348398456132c0d04837862e0c923c7c243048203343c74835804e02ca390c40f0e4120ce0a885ec90630804219476b84161daa417c5170ab920b6026807690570c5c1a14387863a0e1c19f44f58ab613d22b0c5610ac61532414c203050d131629c84c4904f08a438a832480ab0bac02a4825888a157c2b78511013a20240e0450b84be08ca164c50b0591208e0bf82489043038c38b8228903f085c1278228903b07c4363481b84a608a240cc7f303d6184a40bc309057d20560c7824089230c1c22484910ac1204e29683a690230ecc1da86f8900300f4400480f817e02ec243480d808e0c1c160480b8456202621d83248edb0e141a744cb8eda132a402c47d06aa1142400c17f034d1ff610381fb00d91c8e09383a68e3f11f422844b58ac612d238ec6e50dff1d8c22b86b90d0a07c436386ff059e16c438f82a70e3a0f1419c844b0de21c8c31887d3842e021412981c08e47028c39147638d721a140f886c70dfe0b3c3e986dd0dca101c153871d078a1d8c19c835b0292093411886f10c6212ee10b87ac892f125c25d47fb86b611423e9c8010de21f4c2fa880507ce1b9224ec49d00c11f4e35c8685059e1f4c0f886c70d0a1ae416787fb0d0a1ae40f886c70ec6093440086f10ffa175437f833306720d4404286990da6011c22786e50e720f141f186eb029208c437782b10c621ee410b82250dea13ea403c71701c52016400844f0de1200e16f843490031b9435c868503e21b1c37f82cf080e0a9c3b18339078a093404282310f8e18c23fec6b90d0a07c436386ff059e1ff431882530e121bc437282a7067202143e347ff810a07023fec1f10d8e1ae434286ff01520b3c19c87fb854e1b923fcc29d057904c609886dc8f0b1e1426544938926132a3fbc55d088d07660ec81be8feb064412047f3825a13b23f7c14104811f4604082428ea70c5c223875306491e1e08e828883e307c434c475f83421d563c384ca89d70914040823689ab198c23886f083e307c422d86e509aa13ac378847108da11bc33186ef0dba08d40b685f502921d52264c56309911d562d88685046e1d7c04287d10ba913ae0f8845b0d0a1b9426a85b109d6198c23a86ef0892159424984cb0e9617d411a814902e6184c0f781a9008e1d7c2ea44eb83e2) (ReplayFast.packedGroup 6 0x25c10b824d0452134c39486ed0d6a101430880530db61b8c1ff859706220eb43908432821b12c437684c90c5e1ee426385d30d8a025c10b824d0452135c24986ed080a18440a887a080a7025c126822909b214c438584bd0f7a142409787f11026049c1bb838b071e0c6c06e810d00a60e9a258c4b101f5142604b824d045213640938570899b12a426b44b18992174c36284cd0c5e085c04b84b1049a0984114861109ae054424987a089d3105423544cd83de16b2264c4c90dda11d407dc0fb0cc1132636285d301f61a14330436f86320dbc19244b58d6a101c2cb417b82f61d8c25a825f098f09b433044b582f612c635a859a82f7191c2e986c501f6198412f847708ea08dc11a86db0dda0524013817b0c2207bc057812706ee0204122817f0d2e011c18381a3074e14c426641c9882a1cd20bdc25f046e08d4013878b0fa21562029c053061e031c258850c81f709b4378407d830a01f42e3863b01f6188c10b844d02f61954340860504a20724138c6c3044b1ebc35f41c98c461a0430281ef02a21a2c3b88225098d05ee2e3817b0d86072435f409b801a026a0e4c27d07c60ffc23383c1077e0994015869d0392058421a854305be00520bdc62303ea0244092827081f7113422780fb0d860f8c35f40db84be036a07dc5c7089a12d4302817b049a097c0f78655024a03ec13f44b58d3a098c2b7444d88e21954085c26d0d8d03ee27484b509921a2c023886480fb06142d4807d0216210407d844d089e14240a8830307c6183a284c2170cfa13643de84d70926142404b8691008e069406f84a50c81142604b83e30c8a1a54280c047034a129406f449b816e0912226c44d0936196c27ec2610511126e1f184090fc2197a07dc5a91082042c07d849b03ca07bc14685fa8937025c24d81510bf217fc10b80470cfa136426b87bd0926037c0d384a5816e208a24dc097042e19f441c84d702fe124c3b881b9848218da05cc097042e06ec0dc81bd0a120b2424284a5063603f405c849a89cf194c33440fb8216113407d84fd0cf6119a07dc09707b6102423387e1049a1d8c2c586510b1a193c32e82b7042e011c2be86350cb2136438c87bd01f6037c32b80b706aa0d32226c44d09ce13f6130865a89cf1df42b5444d812e102423387e1049a0efc2268217053a18d426c870b06521f5c1bb83170cb20d5432b44bf8f561c5c3f4448b89ae011c3d1430382a2182a16ec02f005a037a138c81f049e1e0a085c47108da15e42c1846f012e07d4085413184de09c4244410b903e093c37a84e704fe09b4098407d8a0201f4085862d1096185c3d786288217212c22780db04be197c1f1865a81b719340bd407d8a0206142d4884b01b619942fb8451089e07bc16e824d00fa18941b2861d008e042c433862a82170c5c158810b0606109c18083ad10a61d8a181c4150c6101f6049861f0c320cec1aa862700fa187216ec46710d218a206dc84b0b521934228817b049a097c2fd81ef01b6097c32685fb03de114432b831706ca193c023865b04be193c32b87390cba0ac43b1841502162154213410b8562152c2a6851709fa0cfc42282be81f7105415883170a06148429f82bf057a0cfc1a183c906060a841c880bd0771036e04986510c960cec1aa86590c9e01f60938377008e0c1c1d385350a5e12fc24b84a90216043406d8429084e01f407d80ff05ba031c1f8848a82f7113c2338235046e0eec013817b002602ba434c4070cd5219e1ed86288cd7188433548658352069c0a4817f0472091404280b701bd218e04080d68cf7102c33d48578c72005c00680150aa11406238846d0a0215e632f826d0ddd15c61bb85310741140623881850b52215c31985950df61d142b8865d082a218c32b838b08d615e4280885d0f3d218e238865b0df611c432e84150b2a193c18388610ea217ec0f7812706ee154e2a9842690c3058c0bb883d0a9d15c62ca86fb08e215c432b83170716090c05b83410a321bf4409c09306ee0c922b8c81308e215c442fc0470c9d204e2388149046a118c42d865a8ae311c432d859508e2193c183865307b615c4229834910260914281817f08b6133c11a81a302e607bc2fd485790ae16a242ec0b70485216e1ed83c090af215c237826d0afa1b7242cc26d0c61215e1368698909b09b436e484982e61d42407c3d307aa078c20e45a99092203c42685cd0b521744428c3e3089d16a62e4866f0b7616a42da84510e7209440a881ef0b9e17041b282b10baa0c5c20a885110ab0c041d68853870a146e235851b067d2136407884d0b7611441aa85cb0b82173422785a90b6a054412883e30e7217442e781ef060e1754428c217082a109c427c5550e320274116484d901e212e1368762909316e42db880f089e19bc2dd864d04be1cb42338235004e0eec423c7ef02f521161c283010759210e1ce8364908309b40f845538aa614c41d3483f8826141a2b8c3db0ae1204e15782bb053a204622b83be901f11c42dd866f84da17520c2c66f03091ee635a84670806165a202c26108091e8e24981a88b37119c2cd8597801a165a2d6c6b50c2209842fe85ac825f010c09780e28f431a5c3b8c04703511a1623b86db0afa1a5a337c2670cdd089637a82248d031a74130856f8bfa15ba33ec6350f76093430184670c16101c2dfc00d0b7d))) (q (q (ReplayFast.packedGroup 6 0x42c32a84770d7a112435f85690ace133c27f814b078a05243b8868a82970a74406868a824b1afc0b98234820b1afc203801c8137102c00ec69d013500060298001003a1754082824d088615a438c81250b6e085c04e8228824b097c13685ba820b119c07f84070b9903fe2e2800d034d0076000801d00a501460f5812509d9007600e81f10126014206dc1ed0351014622285690e32125c2ae8729087e014410f824d038a18b42c3862104da185c06d866b0c3a1fc43138311075a0ec41c2836708d60e5c207883080a311142af86fd052215a424b82dd0aba1ca413b84f3043e097c13180ff04da197c2fd828b0592196c0a58275093a139c168850700a2193c1f887f108d619641c28311075901462228569092e0b742ae872909e609dc16484cf04ea122427a849d04da157c37e80ff049a0a4426884e30a0e06f40e3805104e618cc0a98327065210ec082824a82a70a8c02387bf094a06920a5c4450abe1bf41488569092e0b7413b814902a6052c1e28273053a0c9c32785710f7d0b26021812301c50a2e1368796843f119c10ec21d07fe101c039c6b1002e0034039421d8dc21aa42018017001a19da06dc62d07fe18a200ec1f1012611242ae872909e609d42b284a90abe1bf42b48719092e007416e82770522127410f826d01b609340e2861704c217dc0f782c881b7119c1fb80db043a0794145421f8892157439484f30ad2125c13b82dd04ea007424e855f0dfa0a442b284a904da087c12f8263000a17ec164c0ff0aa6087210fc46707ee08740f2828b0ad6001210ec2dd093a0a44214842500c2104c07f850683eb15ac2fd41c5842e18d206dc65b0c2e102410b867c800b07bc0fa85fa8003014c000866f000a036c04e85b6834f17142d140db810a1cb42dd40058baa16ec23b85cb08ea1744220827704ea1594254855f0dfa15a438c85c30af616f41b780db0b6e085c3dd822b0b6a05242e6814d02aa10241e2829d064e0ca418d837509060014164849d082620ea06dc5bb08ee172c23a85d10882157c37e8569099e1d6414e80db03de16d42e68173027f10241e240db84be036a080c12b074d036e13985b9048208d40bf8149034102ee214854d061a1272000c093000101ce00a8018800314d4029800103e101c617882f7084d018616a82d30651016617882f507490006136800080630c9416b8326800311142b48497000204bc030801d888a15a424b804301c601cc03880df00b2157c37e82910aba0b742b284a9099e10a40d3842703520fc420a813f017610ec10e8221064e00c400e8483098102ee09f82910176036c28f8483003a054c19482db07f9036e2608273006102ee09f831b0176155c01883950981000600080db00c3000c32c84730cbd000e23b84750db10006222855f0dfa15743948569092e09dc16e84f304ea036c00087c10fd2038c01f8273094212bc24684f10006031c3a985550ec1000e1488002800311142ae87290ad2125c13b84f305ba09d425084af00c2130c24e855f0dfa0a4426784d10a72040407f81c5087210ec10e821f04420c94193848306f60074150803f0a0e00040d280df082600c4235833d07910716222855d0abe1bf42b4849705ba0a4439484f301fe09dc2718273038a0edc241803f01be031c18b87530aae0dec08181090a0e0fcc12541c586360714084832481ff0c6407f837306d20daa1dbc4450aba1ca4279855f0dfa0edc18b80c70f7e193a1dbc291064a155c1bd83b70a0d071614884e3063603f4192855704960dcc1bd83f30a0d0406148847704be040421d821f04420c9c241801d007e08d40d486d503de05cc304410184be11dc1398583020208d412a81bb8c1205cc36a4101852208dc11a8149004e02bc03c80810202120c01f8823034904060a484e30daa05cc30481ef0376092c08081c481b711142ae872904ea157c37e8569092e09dc279812701b50a4614a8291064d036e071803f0fd20b7424684f104e613243a980db0ec114d629a81f080030b7424684a109e212bc1518001007e031c06f457988ea1bba29ac0530a6a024c2bc45838c6611dc31f4579888a15a438c85090adf09cc30a453584da14d21b4c31906d20c92001c0030add14d611d80530a6a185c23b8093088a157439482750c4e09dc2c284f30abe1bf42b484970fe2049c1bb8753099115c618b831b0956031a2b7c48d093a13c4241831b064a0c9c2aac2d7054513ce17b82f508d50a5e14a82970aad132606e80e3025e00fc24e84a109e612bc26480c68aa70fe41fd85068a9b10a42128305107d14d622285690e3214be04b8509842e206a264c31b064a0c9c06dc3750545014e02980db0be512f62f284bc898f05c4119417b864e0ca418b85e906aa0ddc2f540db82f61764263818501b61772263c471096105ee2f3817b0b6512f60068017002a149a0bdc17b096317740c2c26d0be905ee0bd85f10f5e17b20bdc471021a114410b85e1030a17ac1aa85e909620c5c2f687390bde0ac431a84d309ae145c254833f108a05ea0c2c471030a12c60f2828c830b085c238810d09fa175c2f08307012e05ec2aa8719045a20cc39c85ef0bea105403e417b884e17b43b18739082a17ba086c24d051101f60938377060e154a029c18500fa05ec37884b10dda132431785d30d8a04340f287b9098e) (ReplayFast.packedGroup 6 0x8dc0a0880685f30be403542ad85f60bf43fd406b80d21ad407084490ad2133c3a3865300d61ab4156817f085e188411a8149034207bc301814b0d5110be03486b50b8a0f4e22485690e320a4a035c0690d6a038422485690e320674210806b078e09040cd81410d5208d431087bb0c0610241f783c085f31d1c32980690d6a0be417e84770a9204ec1ae8357075a1a74350836d062e11042af86fd064a021404e82370c4101de03b822e86771ca4274406980d2202a19bc0a90e6e0cdc11c406988e201a2107c0a50465035e12f828e80d31ae43a3865301c201a42e2842f0fda1a9435886a080d31ae403482730c7101a63a3865301c20bec17e80690d42083c402869d0d4a15f43444069833a036419d806b00d2090c12080d700260f4c0cd4829871616a2358c6890d0a1ac240dc36d1042047402946b18d5a0f4e1e983db0d5110be1b0854881c3038435442ff816e0d12070c6b101c20bfc17c821d07c611b4217481782a208ba405c6b904da194a070c0e10e8f09b435c40e1843a1ac417c82ff0ca603842f2820d1015038635a80e1059718e413986b8855b0bec17f83d681c3194c35882ad05961a9407084750b8a1a843a38621088e15a438c821d0d620be417f843304121eec30147478d720e2c22385670a62049c10e86b107420db423a874681c3194c15685c5059603843524813845e0db41268466901711d421940e185f60bf41a780b70d12011c2238569092e049c07042cb8d620be410e82ff08fe10cc1048603055a171417d82fd088e15a42af87190dfa0b2c1b6837d0d3a024c3a986a10d02203431081511015203612f8235060a08da165c2f905fa119c14083ac855b1ac422485690e3211d435882f9043a0bfc21982090c060ab43dd8620855b087435882cb08ea097c23382350eb608dc01382ad015205041c1824501d2152609d8548900f009c15647fb81a20d3a1e9c2fb05fe0f4a3abc15d02b210322b0c6df0eae1b52212c561084910760ca824083bb077420e44ab895601ea3f3c6590cbe193c33186850cb91e1620580168b7f0d6415a4571808a205a03bc09900ed121622487850ee1075e0eb846a883f1bf44054155894212bc063414d82aa0534242440186ee027418b882685bb100420f4295852a0b7210fc071043d106617b841889a30bc4268439385ea0e4a16ec02f0ae100060ce80008527085c16e410588ea0412019c0330525160e1ff8582880b11d420245978c0616fa15bc6b50b2d00ee01d82b68f83097c1ba47ab84ae184a3d1c3e908a91e8618382ba8f070ac434c44878132022c0a681f3090d023e0c4808e8083011402084868eff187434286248eaf1a4439fc6850d951cf615884df8a2e14e426f83428e6b064438d4725870219aa390c2ab07891c6e1ee83d48e2f0f9c3be42b580760ad206ac0d500d91c5613088288d0b105405a468181a60d3a184c30907490fd620881bd07e900e601b80390489054e0a983428cfb1df432a467b82b605ac299467788e211b432f466f88e219520c5c3ff03160f12334c1950489199601a80f6804303d401080f682fb0024009817c8c9b027404885c68a370f8422940b585620e2c05a84370a350bb6176871a8c37005400680ac8bab17e40a885da8b7b02743a945ad819209122d4c307073d091e06682468b4703441a9834c87130fdc1b6846686e30dc41c4839e8b3709642ccc3771049163606680f68b0f022c114458387b20efa152c01b054913861a8833486d70d4422983e1056e0daa060c2b10689023e06082b109c20d0c21d8437047a023c1e644e18a42147427084a7047a10e41e645778182120e158882a8113022404a84828ad70fa423d84548aab0f9c229455387b6114a14fc2a1053e0ee22a6c807045d106620c84130e79108e18384228a7705fc1e7407b80f6031229ac2b1057d14be18383a48a3f0ac41e744c389860efa282c317067d13d619f84df886e0f22268c30d0c3512fe04b84be883f0f8c1df82df086a10bc0ee841e899302443f144c38056013a260c3e1089d12c61838426816b0f2429d857705ad02c60588009016912461bb8317064a0cfc37e851887e711bc3fd43b7899e1dc21cbc46f0fcd0e560b1823486f7049c06e437587fe062c1df436b86a20d2c1a6811b07310da61f2877e867b1c54114420f86a20d2a0ffc20f03fd0c1601380ae811f129c26f403f807e023c07142dd8122206a16dc2410486065c28242d588f60b5216bc38b08d50b56104825d051d0a2e30388050c11087e2148425061a0c1439f41c78a2211120d3c31b064d045608781150741054e21b83cc829705cc3ab410b85e20bd41cf409b8d4e19d42d0873c80a7014c000809a820b097c23384030979026e2f385b3089215a438c809b109617742cc852f0bb1026e2f3809b08ea12c204dc5b30be206142ee84770bd6178409383770921000602980010b8e026c2e38105049a11242b487010e32042c3118217012208a2085c24d04be098c32a87250c09041608284668137026c363810b0c46110c2b4871904da1eec32a82610c09042e363825f0249026e363810b02a6188c36384430ad21c642b384ff042e026c136865508ee1af4048822b02921afc0a583c48137110c2b487190f76026c302410b8d8e041408581538d8611d4092c26d0ca9042e092860503de)) (q (ReplayFast.packedGroup 6 0x15720acc6850a45013e006804e822b145c17f81148117022c01b826d02b2154c32d4159806e1144236803b0fce1e2432b40fb8c0e17fc342860e811707ac01b826d0cc2022c3ef865701f619540548593066903ee18b87f70716145c42e8340811709b4045865d0bba185c33084450ad21c643dd85fb04ee085c2b384ff0b16192c328825300ee089c0a4865b08120f14327848f053a197c13a83070912011416040b58c2e1f3432a408b811607aa03bc0770436161a04cc7cb0c2d022e13686610bba1f7c05a407b806e034401d834c806f03ec03d80370dba198c25786d3011605643188099013e029407481668133056404c863082b3198c34c835f02b21b1a0b3c76f0a65056618b812d013a0ddc19285130a5a1f543f586ee811700dc07d807b0cc612bc045863106c602a404cc23902da1b92045c0370cc61b7437880fb00f612bc36986eb03f21a6404586f1088a157428b86eb0d320ac41c385650952159c27f85390b6202dc06480cd01de0d141a184df071a10ec21b83cd02fe059c0a480990f5a14cc12b81590c25059e3758699056216c435b86830b5e06cc0f281ff0dde0c1c10f87a1082214d416c8481054902660a481670f561eb2045c4450aba145c15885690e3214e434185af0476036412c808b047e05fc1e68439086e0ed4114833f068602641c684aa83f300dc33186dd0b361bc20acc159036607e4102806c895f1b74068835906a61bc4363803b0882159c298876d0e55128633b870489230324121448787160ac420d40c1823e14aa01bc0c106b201ec07d8243006e032406680ef04da195c3f383e903fe1e4c0db854f02de196a20dc09d09210c2634286c285d31dfc316427f8d0a0062137c5610dc1030606081eb84da19620f4c4690a7608fa0c2c5310acd030607d826d01820e141c5865701a204a601d834e818309b433080fb0cba090c05b80d10cae030432741158a2e14e419f843710460f32060c2b1088220bc1a2407b80f604a403d85f50cc61b7406086f1022a1b1c0548237049a098c40c411580f617d437886630dba11242af86fd0ad21c0406087df0da60c5c0968377064a02140f5407b81f609b432c865d00f619841ac86570c9e1f9c34280c58cb619dc428407b81f609b432e86590bba01ec32a8353016b195c32780b508360e2c158858b0ca208ec06c8277088215742b3851709fe0cfc1a28571063e031203dc26d0cb211042b385310abe1bf42ae87290a2e162c328823b01b20ddc3ef865707160c5c3cf83a1064a045403d812b0309030607d80c103d219841ac86570fce044c32d41f390a21b620f4c0c104da1bc4094c35f1039047e37a86fd05d1044e2368850818303ec11d80d90182185c328858b0cc6196432e84450aba159c28b8531023e195c1c5864f056202d41278345067e106c18f8113018b128425780c4823f19641a9865504a61662060c11f01f609b431885af0d061adc2fa86eb088a15742b485170e3204b412c859b011601dc27686c703e607a41a984890da61a641c68113018103ee3fa80fb0882157428b826f0cb2198c09480390fbe195c1c58243016e0324074879f0472195412084e7032a0e04166802b067109be426812901f609b42fa84450ad21c04096824301d207ae11b824d04c607ac309426b87161e7a0f5c1eb04fd075e1bb809d106d0536387852c82531fd407d81290c2e1944325858b0cc6177432c84450ace14c40a685990caa0d4c32b864f0716093c13b84450ad21c6404580770aba1ca40eb8488849f04ac1844185895e075c250414d825204c61298616825303ec0c2811f8c4e1b7435186710b3a17ac22285690e32093c137808b00ee047c27681f30261047e08f8129091101de0a680768117086c04581c084d30e2c282407780ee089a0c2c0fb10b211142b48719030a093c13685af0d061adc3d28269103e1fcc13584868e6f093c2ec471181d2090a07dc0fb0b7e1c442ef86b90dc91c462df826d0bbe196c35cc3db101d1ad61c080fe8d6310742ac46ad87320d3a354c08501e51a9609b813300d91a860b7815d0ab11a760068015002e14da344c19507a9199e1be8653854e0cca31cc83d0ab118861c086028c37003400a80170a81180e00a800d002e158a155c00d02f10a9e15582a7059e005400b82988bfb005400b800d0a79179600b85228b8b0a9c19c4199828206622c9c38109cd01a6034876a8a9301a43e044e180d21e120c5c06903151346034861a81ab01a406a437580d20dd216dc06905b507fe03481fe801b01a4006401580d20052217c0690bf9104e03487fc802f01a400b431d80d21e3a100c069040101b6034806c85fb1c643ee42fb87020ada17cc4710cb90b2e1f083db0bd90a4e204859681c31b3427086c080d301a435a80e1089101a640586a90e2e01a2070c0e110150406186810081c30384165420f82d6083a070c5690e32157429c80e10d720be43568415048205fc1e786a905f6171403482930e9a188217dc2f90d5a1f7c35082b10d110be63fa806980d21792035c2b1067d01a616587470ca601a435a806b04be09843108603055b1c443dd406b81c201a435a86670b261ae403582ad0d420be4352838b04ea09dc1218241016e032417d8621088615742b385170e5214c41a082d7063a104c26883a5073e041c3e542fb846a) (ReplayFast.packedGroup 6 0x1b041af833484df08ec315824f0dd20e741b580bf03ae144c296837705721b9c34988290dd5093e27886de82430c1c1b8882907160de41d2824f024209ba076c6a501da1dca278c12f06ea1b042e285fc89df08ec31584450ad21c640e2443184b620921bac23b0f9a18aa097c12f06ea1ba217cc2170f6504be11d812f01620be426d8431017d136e11d862b049a119c2fe840b04a21832218c4310bde0be415c839d006e136c23385fd0efa101c1f644db847604bc36080850c560984306821703ae12360a8878c886310c41f386de88630e743be803685f304bc360884105f10dae2388036825f0b4c1ba86e9086208ec3158217010a123411484d90f7a13fc2e786cd073a169c375827504ee04bc1b585ee825f0ae4373812f0066167c349448d86ea0f34246865c886310c4349448d8eee1ba2218c3750dd208ec3158217010a105c207c471081e1c242e7440f85721b9c11d862b024e08a426c85310aaa14ba1bac23b0fa618aa15cc2b905a708ec129862a8497085c12542b98dbe1a4c1e6865d0f5e0b4c15c85ef07ca0f3432e820d007608ec31586e907fe10c420782170dd611140e0855d013a024439486c10b9e0b5c13986cd0b46190a169c3cd08ea197215cc3cd0cba08ec31582b90d8202741bb84db088e1ebc37442b9879a197411d862b05721ba422385690e320b4c3d687130292183419bc26103150b4e11d82170c550ae61f182d30b9e049c15c42d386be115215cc3cd0cba08ec31582b302a2183413083748567011c28642a3866e1c2213cc3810bf902fe3f686cc80df0dfc2fe401b86ee024c22285690abe159c24b86fd0a62038c06e875906de0e842a682b900de02fc00d82d3054613c4277848d04f20aca2aac38b0dd5154605582328a9b0ddc391423b847614f632182730dd503c607884508477105c12f8235046e009c29e823b082e097c11b87d1101a105a11dc41704be08d43ad823b0dbd14fe23b86d68a7b1cc43f7853c89ef1bac13682f8882f19741e6c26d0dd50ed627b8572868f049c28642cf80660624017427b85f61ee2010c0210cc908f61678017001a005414c8332830f105c0c383ce842b05440d0421184220b5a062c0c50cbd030e1a382b4812b02542c740418562062410a822709a6135c26e8539092608f41e687b104f609e406183b50081144633b844e8003000433144118b660934130825f0b6a16dc10b81510f59062e23a818a876710441d944e180021d8a0bec4e70b26101c19c817d07890cbe23780010df5066e0cd824084cb09b442086c682fb021404c824d0a7e185c0a4817d045e1bd4379417d8cb605f42ee8099049a14fc30b808502920e5c2dd822f0c9e13643de87e30a2219620bec77b013214fc132413189c2119a04cc149010a14fc30b81310132196c3cc866107ce14542aa832f102104c629f81308133026429f8617010a052415384e7042e0e042038653077e119c22587790cc1026629f802702fa02140568099072e198229fc0270146153c0b1865a8a370d44199413982721a9401b44f58a4214fc27a419b8a36066a2a4c217104d141617985050d3d130e26183c08a4f085c3e442d98eb60b6411942578c16098c3c587510eb6095a28dc06710c6090a288c35b0ccd1436048854c89f702ac051856287670ecc1e441eb814207aa247c3d9091e0efc34484ed80560a6226fc2a7078912b61b0803689431a142e44397872e00da24cc0ab0146156a20cc0a502ee08e21fac3f907e9086e23a8548811b086c04643e986fa1882187c25f0ecd0b8600a800d0bc9023e047864080e313cc399807083c3077c31c41cf809a03e20aac79b09f5050e0b18177003104fe18b806a818f05b409f402f805e0552030c1cf05d60b840f08142800309b40008061006e09b432c86550b76025c129812706ee047c063426f883211aa063c52b09bd00061368655061e197c00085dd09420fa2000c26d006e196432a85bb012e162c328821704e609d413b822b09b21ef4385812f091212b412980c706da16ec000811d0fd2193a063c09704de20dc063885f01bd0c3e13686550cb20ddc18743e9806e16ec04b8661074f11142b487190f210c3e1368659006e19542dd8097083e14ac276406180c2197c0a4865b0f2e0f8c1e0406184da0fa432a404986520e9c071806f00c20ae4187804909321432276c12709bf0e9c183864e883f1bd420f44c7843609ba257c1770465081604f80a50a650236046833d034d00de01b820504cf1924133866289571d6c2b14481822e0e6221dc6450c7a1a1431b426f811a09ba206c23510d10fa63e68660834f02340d3438d813a08aa1c3c16f02ba15421a2c2e508190c6e13681e885ff023433942d9814a0062152c0a5098d09be18d8826843f11b410f425982c605dc2ac425782e214da11dc16302ee14f210fc3e306e90816136803703d107fe04e870283d309cc319411582c6045209fc17702c6149a08ac1770aa1022e22486e2806f00dc38e407b82c204fa01bc037011601ec2aa851b08a600ec1f4878904dd01ee045807b022a1f3c0c882b50e361b5208ac07b0dae1b6c3ef86c90d1e045415884430aba07a405b846909bd07a62ae853903d107e6220851109d101ee045826d0cc21fd432e807b0cae0e2c08a864e83d7029c2ac41678716045622482b1022a)))) (q (q (q (ReplayFast.packedGroup 6 0x41e17a82f305e2011c15f84f90a2e14e419f843706c901661e4805900061adc359835b04da1c7c328405980b214a439484f30d6d0166083821700b1041e17a82f1073e0db41e486b3073a103c17b82f309b21c6427f84f50d3e1a9c1a8851b0e761a1c14e87a10d5d016617a82f1073e016408481070451103e238800087931adc0e3c1c709e50e4e17a84e90d6d0d9617982f70791000600082ff84da1c72000c0010cb605f6153817c81c7038c06f810f005d002e009800b015909be12e8236839f0dac2df826e81d70f540c780eb0ee5066609b81ce8263076c0cc4129899608ba001c40f0726000c36d847108a204c4313825f046a104c00186db0262189c1b282ff004e02bc04086d508e2097c007812909020a220ddc25f046a1cb401388468007213432c81bb00061b6420b81310c4e097c20e863f08cb08dc144841f085f1f44406441f850e04cc100441d84e61b721f5c03704350e4e36a81310c4e097c3ad83950ac60fac25741bb8daa04c4313884d0cb2097c1c985eb046a052411b839503760fac0f785cb090a1a3a20bc84d0cb2104e098862704be08dc42686590262189c12f84fb072a1b521c9c393081f213432c43eb8262189c05284aa872704c4313825f0e961b5217fc1310e5a189a098c39305fe04c41f582a70da90fae30483eb0db50fce02680f687df0a14232828c87db0f5407b43eb87d20ce410b82510ffd0e4e17f813107250ece01d85a287271b6c1c984430ad21c641d943e1842e0f821d9c21707660f8612982268767052426f86d48727102c30143918ad21c642af8813083d0bfe17f86bc86470abc3fc42ff82621f3436d421583de085214fc24700d107ce29c8415056214ec1d241a9819a01b2098c131030f165413687e4826307cc098827d09c104c60f986dd0daa1af4098865904a6061c34785cb053e09840d48608853f196412980970d1e085c28a85eb008e1e1c41041878d7a02743f686c9001e085c1b6859d0d461a3c14f822d0292061c3048409078a0b8c301429f862e085c26984d90a2e155c385813f06460bfc1c8829e830f054428a85ea82631964301813105a2182410b82510a2a17ac0a8809d045a136427f84d30a72145c2ce86710d1e0f842e587ed001e214436482b10db204fc1d9818707260114185853487c306a434741f38dba09b432c859507d204c430487090b9607cc347413184c204c421787e10ac6102c00a41f38daa06a604885150bd6054412d804709ae124c0d481ef03e50f7e30b88050c4d0f761ee83e70dc10f7613e851082a7145c29c815287b702943ad801881db082c4164007800e03b209cc00702710f6600384ec86eb001c1ba43d7800e15b21eac0070d4901a6003806881ab001c06a424b800e092a1e8c00708250a660038298859b001c166431d800e0c72100c007040101b6003806c876b048c1e1425b84b6205a1c7c4cf092e0b2402383b501bd04461c7811107410dee048837a879b09b43b2854e878f1e2406883570d590e9620a849b0e7900c61ef803086fb1f6c018419b878e066a094c3c702510dd6247803086e31cd4018436b8d7200c219ac5df00610cc633480308657107401842dd8fea00c216dc6b100610b2e165803085a7203c01842a18b0600c213cc4c1006109be2a98030849f0f1c16e424b85b600c211dc85b0061065e0cb8030838b0f440184195832a00c20c8c191006104be1e383ec82470f6c018410387ba00c2070c3e1006102fe1eb803081730f54018406f878e0faa01dc3c7007500de1ec803080230f1c1f7400f8e7200c2003c0370022001c00782730a6501562a7803984da14ca01bc0390b1100c601b86d7079a197423b805500621144374403180620dd43604031806200dc36b8055079a197409d837d0e9202e401b86d706fa0ccc02ac031006e1b5c11d862b06ae0d841ae86cd0dd21b0402a806f09b60db42de406f806e1b5c1e684770cb9015611d8031006e1b5c1ae86c106c21ba4293862a8063105c03780370dae0154018837d09b502e616f85fc806308ec31585cf012208ec31580310f8e1ba2037c0370dae1b04420865d08ee1b0403785cf006213bc3744055806e14fa018c417006e1b5c01883f30d8100c62e78693047618ac04b80370dae11bc35586790b4a01542f7804700de20143668317042e15240e2882109a6136408e84e30e1613f43b080310c1a0dcc0918103054202e4125406f806e1b5c03784da80ab00dc36b846f066900de01b86e9025e173c11d862b073a0dac05f821705a6093c20086c0806f04bc2e7839d006e14f436f823b0c5609bc2f784430ad2133c38c82d3025e173c07080550f76183202ac23b0c56169c1308217044e08a40a4808504f204cc02a8413050d09e614281e5082603340798801047d01561308409047618ac141813703a6015404e87210d8109be36f80e104f209ba15cc32b066203e2137c2d301c20db411d862b0d8209bc41286e884df04bc2e7839d06d61452127c27901c104be070812f04f21b02097c127047618ac04882d301c20db415c86e7023e14ac3ea869281c3093c37484f7047618ac13785cf025e093c37483710d820f3432e8091042e1a4c07084db081d0dc611d862b04de173c04b824f0dd2136c0e284d90f7a1a4c19a87e30bdd0cd628a86de84df093c374812f04de) (ReplayFast.packedGroup 6 0xa9c13f807307020ce417b80ad013208a411783bb0016119c23a862d06420b0c329814901b21bfc03d85f703de12142db80e9066215ba17bc16301460b3204cc0730702002c1538339013205f613686fe80171bfc005826d02f9002e153807307020ce4118865304fe02b437f822904c205e40a0800b01d20bf217ac0ad0dfe18bc13682290cc10b5e03983810ca608bc1dd80ad054e1bfc13683e30246112c17a851b02fa119c114825f05d101ce153827f045e0eec0a480d9015a1bfc00a8017097a09b42a782290cd605cc12f872f0b2e03fc039846707d20b5c17d872d065a114216bc4490ad2125c38687e280e711c423a82b700e60b160f78484845f036405682a7077e0f0c1628407043a102422e8457029212f42cb81ef067202a422780ff090a12d206cc0ad054e08bc1df83c3058a101c13f816301b108be15386ff05f20f1413f82d70a4600541c08339014608ba16bc2f9054e0f1437f8163045f08bc30e427f804e00341c08338815b0a9c37f80ad04fe1d3c30e83c50e9a101c159c26d09cd09fe056827f0dfe08be117826d0c9d09fe05682a7077e0f0c3d3840707fe1d5c06cc0150a4502b615380d9077e0f0c3d3840707fe11743ab816d002a0ce414d82d304fe02b206cc2a702060f9406c83c5080e117c22e8015002e003419c827f0e9602b206cc3e502060f9c37f816f02ba06bc0d8816d05ae036413f83810cd60acc136859285af0b5c1c082fb0d6a0f4c33542d7854e1bfc19c82d705ee151404082fd848a15ba17bc149010a0e9a16bc2a706721bfc2ac8081048a0b92159c22907ca040c15386ff04460acc19c827f015a020413982450b710ace22c8461050d09fe15386ff0ca60ce41ae8353014209fc2a04229854e088c162822f05ae0acc11442f385fa15a2114c223064208a417982a70dfe0bdc17d8653067203a40f5833105c90bde1298217054e1f2c3d6808502920ce422e83c485e70a9c35a85d30fa60ce2159c22301b20bcc15983d30be50bce15383e9030a0ce4268800b080e0f14233802704c205e2159c091054e049c17b83c50292094c15942d7845e0a9c19086ff04460f8c1f3812305ea08a417985f1097a1a141c0851b0bd108be15386ff05f20f140a4839307c611c409182f50d2a094c38485c1082a024411784d30e521d0416b868c87270a9c17c83c50292041c34b42f9880e0b8217bc407081212d417c859685e70bd415386ff008e0bcc023825309920d1c25b814902a212a41e2860f07ee108a17ac3e9067e194a179c2a708121f841e283e90292094c1a342f185e2036400e85e7080e0bcc1f186c30d16011c326825304b618143f082e306fe0f140a4834684b707bc0a8848b04b50bc611182290b8e0bc4179c5e70d8a085c00882530f5a05240a883370c090bc637f83e308e21fb4361868b08a21aec163c68506b508a637f82a7058a08a41f184710e12174435a85c10ca6146c250833e84530a9c163800107fe0f14114810b02920a9c37f824d04c21184329833901d2009c0bc8141048a085c3d682e584e6191a114c2a7058a174c35a841104510b1e1538011058b0efc1e1840708120aae00b82aa845308a420383ff08ae007407f8709002108a62338471045107e61c581f8858719ac31183810ca6119c225822988ea00420e3c093097105362178236821b176411b87d1018d042e20f828882130adc083c21704a61eb204dc8410bf5016e09d80f680b308a402c805b030a1adc03881c70d6501c61a8845080bf0dfc233405980be042432880590d6611c428a86a680b3026c2e1807100b2187c02f81090ca20c3c12f82f1020e1394398869b029a1532083c07100b2187c084865104be017c0b5823301561a6c1bb810a813701c402c861f00be0424328830f04be1d6c10784e480bf0f242f1805b05e61acc02f86af0212194423887ed0b861a1c2cf84f90e520e4c038405b81361abc02d869f00e21a1c34286b681370f2402fc6b30d4e0f8c1e486b308da01c402c861f0ec6086c136865080b70bd434f81090ca2061402d85c300bb0d6c228405b8ca2061403882c7058a0b0c02f805d00b61a1c08385e30a2a026a038c6b7058e016c02f82c3058a017404d810d0c3e01c42f1810302da0f0c1be82e505ed01c6163805b00be0b0c162805d013609b4328810d0c3e0fac357807103de052c300439d88e2003a00dc12700350b3e17982ce81db04dc076413980ca04e2000c47500010d8e1ce836287070e741c14315873a0c521ccc39d0731000e1d7800287570eb400143a98756000a1cfc3b1000504f609e8002826b04d4001413b8276000a1abc35700050c4e1898002871b0ea400143118622000a1bfc37f00050d9623f800286c311e4001435d86ba000a1adc36100050d56239800286a30d54001433f86b6000a0c2c477000500062398000821711140c2810a85ef005c00a800d09c9043608682f587921aca086c43f05ea043420742f580b2003c35340e181c2067e3be844f08de0002086c6b308fa08a202cc0590d3604342f183c90d661a9c42087170ca1043617a82f705e60bc408685050a42147438c84a3094e1a1c15f83cf06ca067c21c838c821b0f2435982f305e21a1c11484710fda170c04b8047057e13e428185390e32125c1b287e908720474086863484531944084c26d0d6d)) (q (ReplayFast.packedGroup 6 0x21401e85e70d861b1430285c7058a1a2a01ec03d0ed217cc30886ed0ba607bc3e2403d8ed21a5a01ac21d0dfe00cc1dd83ff080e0054006801705360b4c20a826d0a9e10242cb83f7006a21a406381ef007a1df412c403d884a110201ac033080e003400b800b003a10242cb8457044609440bc85150a4e12d2019c00b0dfe09b401e821700a200cc039807b006a101c10e8409002a005c006809b097a165c14c815103de0ed4291804f01fe1fb422882c70c35013e04b848b045900d600586ff04da00f4019807b006a0f1423382e3009d01ee238832e80e700d401986ff04da002c00e866f0e8500d60198051007a1bfc136800b08be0f0411d803505e2195201ac03308be0f041f1823b00a200f410b86ff04da00d432785e10d2a09842ff809d02a207bc41c817f031206e201ac03d0066117c1e2829d08b609340288217006a114404e833d02f501ae3f68451058e17a201ac03d0066117c1e083e3078a08ec22d86ff04da00d202dc4ad08a100d614e824d042e027401a8451067a0274194832706ee0c5c1a886cf0cae1724130825b051500d610b8451013a0934256835b06b200d4130848d01f500d63ac835a80670144019803d042e088c37f826d00161b1425a82b70cc217cc1e283c1053a0b7c17182a90d2e09d4139864700b6004423a84050f7218441268151013a08b426c87bd0e1601ac2e980350fbe075c368406b80b20274023876105920234071405b80661bfc1398647056e12d41e2869705520b8c17683c100a217cc136866100161b1401e80370dda016c0c2846704c20274308825b0ba6090c06482da80b70adc171829d0be609b433086c5042e016c233824d04c202741bb8611091a0ca202dc697056e0b8c2f986c508b6016c308825102a201ac16d8243050a032408e84bf0ba501ae14181d900a601ec121405b83a205141204051807a00cc00586ff06d2014438b84b5056e1bb41e2837d05a20bb414e82df05c60aa402d846704c2184417286c5013a093420a86970b5619fc03a85d300ca01ac2ba846b070a07841b383a880d7016410b86f50dfa08b40d387d702ae053c21b83190df206f41fc849e80cb027418383770182153202dc697030a1a14368827303c2191a028c6ff006609b4028403d8dfe00cc136803d008a1d34028c66109ce0f9c3e140458e8a1454317403d8dfe00f42b7876506361bfa01ec6ff006609b401e87650cc21bfc136800b046a08e422f825f0fa20f141cb84e7055202ba01ec6ff006609b400587450c4621a433586170c5e17641e283c107c6048c228829d05c618b430e87e1082a17dc0f7803d05d201f41ac85b6807b0d6c1ef85b70c4a011c04983170562055415e4035827600d43e880b28067002c02880650cd621a41e283c1055201cc37f806b006e040c316856f0c3a188c22082750bb2159c27f829d01b2189402280cf01ca0c2c01982bd007a011c2db835700b500ce13b803281cb0aec16082af008e0d341ab85b6808b09d413b830705760b04022803281b3188c22085670a62157c37e855d0e520a7421f8761010a187433582e305be188c2c286190242024c0c285b708ce04ec130803480d70144032866b10d20f1430e800b0c461bfc1e084410abe1bf42ae851705520b8c16f829d00e602d423a83e50bb209cc30a80d90c4a0c5c3b0806b0716024c1c285b702760eaa06cc243019f02dc06885b701261efa05ac61d087e18b400882730c2a077c12181f3059a034c312406584a6019204dc015002e003414c825105260f12032c00b00ca149c00e407b80f604dc03180c90532051c0ca809b0002004203dc24104860334064806d03260a6203ac0ed063901963e38217080e0f1416f82ed00e6002c37f80650c9a03b418e80ac80cb01ec20383c505520f04039800b0dfe01d422d864d05be10fc05a813905020f5413980650496090400881e3086502d604282e305be10fc01a80ad84e6019604e863a806b090c06680d101920e6c14c83ab06c603e404d8035028e01940df409b832a0044100828c80eb021403d840707820f1415482e300e6002c37f843f08ce062c0c28011088615742b484dd0e32089c03a809b0c9a092c13985d481370a1409c864c81331edc0e283c680eb0a0c0ee8053013201d407c80f306c602dc1a487df017e20242ea4099806a084c07c80f303b60d8c1a480be80cf019c10c407b880e0f041e282a905c60bb4039800b087e0cdc130846703a6074410183d1040e0a0c0ee8145002200d402980bf056a085c06786a9038101ce005805102fa02d2028c239046a097c0288073080e0f1401486ff04da1774139863303be090c04082cc80a301640428073080e0f1414e86ff001601ec03c809f046a1d44126825f00a2026c136864f0c9616ec02384410eba15a42af8317092e007c3f482c901be0e3c0878275005d014632a85c700a2181203dc6ff001601cc20383c505be0b8c014829d046a116c12f80af024a097c042826d0ed21d7418b865706ae0e7c0728273048618ca039c6ff002a005c00683cc80171bfc15380ad00160f14203845f04da139c114840c801702b4153814904fe01cc1c0833905ae0bdc17a800b0bb2085c11485dd0e6e1eb2005c22f077601cc1c0800b08ce0a9c13f833905ee021406c80ad013208a40c2807b059a028425c85b680f7) (ReplayFast.packedGroup 6 0x2242da804701be02dc122803c80b300cc0a086ff0556094402c80ad017309cc0dc4089801e1ebc1398088815b002c00086ff04da01ec019814102920e7404cc7bb09ae124c1278273011202641208644813307bc3b8808d848216e2044c7ed08a20d6c039c2410875016600580010dfe09b403d82170066052406280050c9e013c01bc05b0b75000601986ff0002016401b816302ba058413686610bf6185c15685dc80b31bfc0008033029205d40bb826d00e6198201bc17d00021bfc15980590cc20b3404485dd0066052422385690e3202340b985fb013216ec01b865f000a1d7c0bf82730b5a18ca01bc03302e617ec04c85bb013e00d437f82b3029200dc15082df015a05fc3af81e5046e116c21a40ad81720ad4065824503d1026632784470ace13fc2b484cf0066052402382c5034a197c0bf803705420c8c05c408d82920f8430b408980021984019814901110166000817d0cc200cc0a480590bba02260b4816d00e717ec039861680b300040be86610dfe0acc166803302920164083861680b3000400586550cc21bfc019814902e617ec1398633092216ec22182730c6615a4267864b0b16193c3b8804703ce07b40d2817f030609dc124801f016e02243df404180b2010203ac0590df100be02c802e80a3016405d402d80b2141a00fc0590939006e02c818080270164244401180b20ee2000c0330292006c00980110002002c01a80330292017c00f802d0c9a0e9c36285d304a6049c25f8696805b007c37f800b00660524016821705ca110c2b48719015a08aa016c01f006a004402f86ff0016090c05b80d1005a1b14368831707160d0428c86fd03ad00b6016801f806a004402f86ff0016006c3178623088209cc2ae86150a2e007c12180b701a209ac312401f806a004402f801b0c5e002c31180010b6e071c30e4013821219aa008c6ff00260b94005801b002618bc10b803302920934362809d045a136438587bd04c21844000819d05560024230845b006a004434b801f0ba6096c3f487f10dda047418883750756030c1cf401f813a092c0318137003e0ddc0eb83290da20a7404c83be803f018c18983ab073e0d5c1cd40118016006c009862f042e00cc0a4824d0d8a027411684d90e16134c28b8001033a0984155846108b600d400f86970fbe1b4418b81d7027e0c9c09d8385053a0eac1df83110021007e005801b002618bc10b803302920934362809d045a135c24984d90f7a00042e9809d0a021a5a009c01b000201d437f856f0066067413082ab00ea1bfc0a4800b0c4617dc30e84470ad215742af801f001202342db80510a2e118401a8013028205e41ec802505420bbc3ef83110c4a02d61588268811b016426784970c32011c04980df034a0e3c05b817f04921852009c61d048a1edc05b82b500261892028c62d03de1d7c0bf827304821852000c01b00a2000404685f30066176410b8149049a002c2f3809d0f29004e2418374801300240098178811b006c028800108b60934005803302921bfc0b7815d059a02d406086c50c5e1bb434b8217013a08b4269853904e6191c1208639011a05fc36884150a3d030637f845b016a00cc0b7815d059a01d4220855d0ade18b430e808d03e620f431240b5806a0f941068803077d02361b881910fb20ad203ac24d0066052425d405387221102028c03500661bfc00a8017097a0f641df81af04e609041c34001803600d401986ff00be01440b7815d059a014c000810307ca06bc34b86ed0d0a1b443ec82e48003006c317803302d21844128800b0d8a00d402f86ff077e0b9c17182df08ce000437682e50d2e01d403285d280a700cc0b481490016014c311860500e7085c12887ac80a71bfc019816f02ba0b34029807302060f9422080b50ab901ce01a805f0dfe0efc14e82e308ce187423a862d060e11042ae85670e5213fc15d82af05a60ba42748273070a1a0430a4053888a027410b82f300650146005801b006605242ec85f30bce085c04e8778805b00cc0a48106803700d4019816d04be01440298073005a12f4063875b0b66006c2f884410ace14c402f83070a99017e0c2805e80370164019816d04be031c3ad85b30afe12f41118105021a0db41bf85db01261d4c00d402d80a601cc37f825f006605cc0b18177029200b4292875b0b6a011c2208569099e06940bf84eb007b09cc2fc402d80a2014c03986ff04be00cc0a4808d005a00f43ad8485013709cc2dc403d84e60452016c05100a601cc37f803d04be00cc0b1817702da08dc04280c1005a011c04d8011019e11042ae855f0ace1ca437e8531052209040cb82430102156c1ea87df051215040908184818301cc0198149088215a426781a302fe0902046c1ef01821d5404640c18dfe097c0198163008e09cc06082370136033e1ed85d08137002c04d40c18b721d6c08a409b88ea097c232408d83de079412f80330dfe09cc046875b028611d4143408d84be002c046814d0b71023601980350292002c0d2817f101a097c00a84eb0c8a11d40e3805e80e7097c01986ff04b20b943e8823680a7097c019816302ee002c37f85230eb60534139863680a300cc005825f02ee058c2a1875b0dfe0534139863a807b097c019817302c605b401a814900160efc10d829d07b200543ad82e308ce0614029811d046e))) (q (q (ReplayFast.packedGroup 6 0x28c053808c8053008c07c80270072033403480c905ba028c0148559011a1e4a014c029014603e401c80cd00d2008c01380c9014e05940ad82cd00ad029e0118027007203243bb80b280af0c5402b882c814703e42b58023004e00e4064855902ba1b8a046c55902ba01ba014c185005100e63b983d5008a03dc011877307aa00e411f81ab030a0a3201cc0390ee60f5402280f306c61dbc0f54039808a0d7c01c835a808b008c0d6823e80731dcc1ea80f30fd60b7401c86bb06121b1a01cc0230ede011401c82450c6206bc0cf404585ba008c13e808d05621a141c586e1083605b4022408d8046009c2488540810310f41fa407b8dca1a14348406582b214ca011c02301320202014c0a70519008e011827d09aa061403d80a3031a063c05683d500ca008c01482dd07161d9423a84710c5e023437681d70676143a053c58d00d100a623886d0804701ec051818f07aa019401180290da5019606883f300c900a6011869905ba01ec051818f07aa05fc05a80b70051008e16e80a302fe008c05880b7014e02d615881530fed029e051818f016201ec05680c9031a148c05380b100461a2c05b84410aba145c1358184816301ec051818f07aa00a2011c07b0146063c1ea80230053013407b402385ba10fc03d80a3031e02b41ea818d0192033406880e700d201b42a08285036e00a4011804b085601bc23183c4815b0f540cc81a901e9028e14f81b3009b013418e409b813611d40c281f90d29026e0b3818480f7061400382dd0fbe026c0c682430192033407780e900d206dc142844b06c611d4231807b00dd026e14f823f01de06ca04bc03b0b46028404b409984160c7204bc5410a46059c299407b80f60ae41e2407b80f60f5a046c1eb0d890226039806e810705240428027045a1512040c0eb051901ee0b7872080f30014314407386ca04ec146406b814602ac1664067830a00f202dc44b033d016623d80308073016c02c88410d8e1b943ce80ab0146077c01c40598cc6016440e4065902a035202dc1f10d8e099c02cc25f0e621d9c33d85510a65010612f810a807b0a1c144813500d100de09a813d00d900d600286be80670d4415a400f86fe0aca005c09104b500260048699001e002c019841902c6124429940338e2208e2005c45307c6002a007c35b0fca1142005c6ef05461b1c09683770faa14a428b87b504861f7c05b84830da50026007846d039d001637f8033000210fc136800502da0f9c0cf8044800b000437f826d006a00cc005800902ee058c0b980050bba12f4238872d04be114400787af08ce00ec01b4005806600240b980010dfe09b401a8149008203141cb864f084200142dd8047007a048c1b583bf055e0a7415e83b70a0500f600086ff04da00cc00480410c9e0e5c2dd8047018a05cc0028149082a09cc3198861007a195a027c2b10a721cf425283ce808300cc004816302e605dc0008035001611c4396825f001e1ebc2288467007600dc00a838306b602ba01bc25f059a017c3ad808110860d3c1cc8067022e0fba004c0010dfe09b400580090c46195401b82f1024500de00580010dfe09b433e400980021bfc136800b001201042ee861700f6113c019817500021bfc13681610a9e01e4062864f001601ec10b82b3006a052409183bd006e119c12681cd05de0c0404e805b0a1216ec26c84d7008e013c25f87bd09fe124c06f81a503aa07dc0878535059e0afa01bc2b304da03141bf825300ca00da020c009000200d437f84710fc2098410f804100b212f42f085f105c60dfc1df82530246019403585b280b3002401a80010fc2002c02c83bf05c6130a02cc04100020024130821f006a1f84238803302ea05840a4800b0dfe048c01d8059011201cc3f6855b0162020c04d408988e20dfc02e80fe80e70db410b8253013a08b426984d90a721c2c0eb83250d9e10dc20a83cb04e605fc03940598076085c1b680970456136426b87bd0e16124c139883700b2148c31b801506fe1f44346808381a61a0404181190731016602387e901be06941928095021e060c14a404180020024130821f006a1f8423886ff0cd6176431682e306fe18741df812305d21fb42be85b68013000421f86ff04da00cc0a480090e8a185c2fb85d90efa18741f181230c5a07bc02085b70fda1144174835a80831054136804704e61854020807d07bd0106312803d84820ac40bf83cf098a068a004c0330556002401a805907b20efc000812307c6002c37f826d00f600cc0a480ad042e114401e809904a6027411684d30112114428b80410ba21fb41ad80b50d9d010610b82970a7209440f784150082213c258404186b60d442bd85c900820ac429d808c8133085c2ff86950b82094404e84150fda0d6c11682110d1900f610b80970456135c249803d0bfe1a5410a817f017100f604b82170456135c24984d90f7a011c0d2817f013200f2056c12307c6085c2eb85e10be2094420a806b013a16cc116806509a6145c29c8451015a0d440bf851f0bd1016600580010dfe09b403d8217006605240a080590bae1784128809d045a134c28b80ad84da177400787af08a217c403585b300ca0d442f482410aee176a02cc0330282002c00086ff04da01ec10b814900b2094c04e822d09b21ef401e40898b6a0d6c3f680fa807b02742ff826d0bf6) (ReplayFast.packedGroup 6 0x872010c3e906ba08f200cc02306b61c740018021095a0064044800f06b211c412f80050d221b2c183831700ae0e2c13c85ed03de0094294854b0b520e2421440258716088c28b834104e602dc1218068803300c40ce802100f2008c1ac84ad06b611c400286cb004a0062023c2730c8100e6058869c804b085c4198251004900c603c802306b20d6c00180310d221b2c2f6805701c100c61ad871d000602841ac81cf00620f9c02d844e8063178434285e880471dd401c4021806a1ddc1cb401980ca01b406c83d480131cbc04683e9024e0e0400b800d002a0a6c159836d0882159c29883a10e4e1cb41c2861b065a0d2a001c4210012031423d885108420024062847b08a2008434884210012031402c803100061734023819d067e0d4413886cb0032024c18b802300f2094c10b881b0a910086089802100631fac2f640218226108400480c500421a4400185cd008e067434e806104aa09cc320802300f205441a3402381a6003a010c4210012031423d8762801309f4089806e8007044c04d800906c20d6c03787a308aa01cc09d8201085a00840014009866a11b4004807900621a4401187ed0d9500c62108031018a09b438486c680631c241124023890e1b92004c4210012010406240198d96023c2e6400f80ba008c05180d100e2029404f85230062017403880f100aa00c401a805d010a003c038809f0046028c06880a506ee1fb42a08317064a144c29680c9040a20a400c4071811a00c401180a300e2018c143407180aa00c401a80710d22003c02e802306ee02143708127089e021c2c082ca810f03340974071818e008e0388022801309b4004864880630154226847101ae00c2038c05504c9017604c823680ab017404c809700aa02ac053823280bb11c402e8451065a035202ec09908e202e405d80b3050d00e6002806e806702a424c40319082196a007c1870072003c0518237030e01c401980050d9617b4348805d00621142019c0a3007900c60468351033a021c063808f030e028c11a819d006600c406d828f0262077405f40db830e028c01b80d9816a0a1a043c0a301a2061c144819b010e090201cc02b04c9003e3318099001e07d200cc019007101860308038808b070c02240d7909200e206ac26f0071034e0e181ba81a3057c01c40cf83861c1a066c7150071032e3c0803881930b5401c40c7829600e2061c1c306050306202803881771d4401c40b98fc200e205ac1fb007102ce0e580388163102c01c40ad83a600e2053c1710071028e12e8038803309743ad82a502be0062021c04301b5021e0cb803681070f74041407f844203f4043831f00fe14841a1408981121b82050c0050dc1026e13986e480c3102c130847504120184202409984c600e204bc78b0071023600285cc8113097c3ad839502860b62041c6ef04da0312037c6e504da196a02ac73100a901b627e803880c7082401c402180c604cc08d802080d3185412f875b046a0454320403b84be04ec01d406584c200e2026c3510ee9012e37b81fe808b119c1a28332807706141444039800a182a015c33f08a100a60c280d6804f0014371402583ae02743c6400980121b92011c0050cb5001e026802b0f6e001c0128023007600a405b80c90096019402280270a8211042ae85170071011601d804480cb008c0ae8007004a012c01d8029016e0b74220855d0a2e1b2c415826b0f05012e011803b027603e401480c9004a0c84025815b1069012e011803b027603e401380290192150429b80250046009c06480b705ba05b40b485450a4a148c158882b042e09442908719010500ee01581df0b5a00ac1238069036a001c012832105ba10fc011803b02de0d8c044403b8a8200ac003802505ba11042ae8517047e02dc41582b10a4500e613585328057008c0d5818f07aa0a1422d828c804b00ac032803b004a12442a14025805600ec0fe83d5000e10fc0118027004a00e405680cd01a201a4036804b0f520d8c1c6403b80ca07f4003802305ba0ecc01d816f004e00e405b80cd00d201b40da817f0f521b2c05a809b0d3101960118141053e1e4a01dc09900760d740da817f00ca0b741d985410a46001c05a80b7012e00e201dc06505ba0ecc0fe83d5000e00a42c680b700d21e4c0da85230a8205fc05a402b804606bc0d88007087e0b74046802b0b5a02840b7802700de00e4068803a8143008c00381af036210fc16e854302ba1edc037803b8d761b1c0b3807280570194015803b0a66001c16e843f004605240ae815b00de108431885790216093425d403b8056019416e803b0b46023401180a10a82057436540a180ca0b7401181af0362001c05080a300e600641d287f68147008c0d88007087e0b740ae80888143001c0b382dc811b008c3458065011a148c0b78690811b008c0ae869080cb032405080388057008c015827e80531dcc1f640078052001c38b8690808b066418e40398ee60f5407940298d2e001e011800701a21dcc02283d501ee03cc1ac802703c1001e01180390192001c35086e2800f00e40148007019a032401182dd06b60234051816f02ba00640328540814700e40668029000e023416e835b00ae1b2a046c06908f60a3202bc6e50d0a1b82014c04d005204dc18e40298072033403480c900460b7407c8027005201b414281fd0462)) (q (ReplayFast.packedGroup 5 0x1732007c2730e39002600081c10c51000600485ed05fe196c000818504be00f2004c00105fe196c004803b0b99002617f865b04be00040c2800f00121b8c00e86e10eca052416286908003000412b85cd024e002437182ff0cb6032c2f684490ad2125c39680850fd21a42000c0010dfa157c00b400185fe196c0008015002f002404540158dc2159c298801b002a173409387d50d21005637080090dc6005435f82ff0cb6097c33a85a1004e17b40f7801f010a0dbc00b871c803f0bfc396865a80370ddc35f80158ad2133c24b80090dc61b8417f865b04be19d439882350292007c2f681ef0e5e173409380150342010c0bf872d010a037405b801b047e1902007c287051202d401b400985fe196c12f847100120794143400985fe196c12f8009061e003c398801f0a6e02ac285400f85fe196c238800904f200642e6802d00061b8401a871d082a01f4348400980320bfc32d825f001e002417f865b08e21d043658003003200bc1fb802d0dc21c74396827307161a7432081c9065601aa017c47104be003c233872d00120cb43ba402d85fe196c007825f08e200b400c803d001100b600183e9067e0112010c0190dc5007e0b5815b0a6d005e1bb84410ace159429884a904ee09d40808051003e0fec1fc802c802b125401f400180021c72006c25100f1002611a872d019e0c12000c47500020084024804b003a00bc004840305c2111c00a800d002e15a424b845d07ae021401981270fd212f41068286801311d400080210092012c017800908cd012e392866c809300840028590805f11d403c825f005d0086010800500061b8a010c4750042019403083d3021603fa010c2ad000a17b4010804187a61734012c007008d00060128003000a00043718035003a0ddc21084450ad2157c2b384970dfa14c4020808d038e024c09380950091010623a8040804b001403c86bf000611d4002801d08421b8c10e869d004a0ddc233809d05d610c400186e308ea018c056814900a500ae0c3802a808b00140224031817a01fa017c00304f500a60018082804f083c013823302b61d6c29b4027841e027c1878536804b093435f85990039008e1bd8275005d000600180010d2100760018001003a01ba010c003000100760018027003a008c010805f049a097c001837f0002030431480c30975008600180010d3900760118355003a097c233805f07d2003400a84bd041a00a411b813b015d007600180010c52000c00e837f0002008c02f824d0182008441984ba804308340398020803b12f43358355041a0074010c3d30119007609d8021000e007442b828f0886093402540238842) (ReplayFast.packedGroup 4 0x1403780010c52000c238871d0dc600241e985cd000e011a004c001000611c4371862907a61c742e68009004a17b2004c00308e21b8c00084750dc2061438e86290cea168422185690ace159438c85310952094c13b827500ee151c009830d025607dc213842907e211a41fe83790745001e0008629000e0ab42f640038e3a002400086290082000a004c0030dc6002435f87410d96002c13c807b00510026005800d0042173400186e304f200a400483f7000218a438e82170d2218d426684228017000c004845f00cd000e0008629001a002c41984bb0bda0004314800f0b9a002c419800d0dc6000c37081ef0d221dc40488128801f17b4010800b00020ab4314400d80020034005c03900130004314869d00121afc1c0846700ca1c7400786e30006006437085cd0d22002c2f6827900561d0439f400f800218a400486bf042e1a741c0871d08ce019412683d30b9a1eb4012883280131a740008629013a085c129800f0e3a004400486e280231904000862904a6085c04e82d10cea1684001844f0dc2005402f8019009a01942e686cb0d220c5c00582cb082a0ac4027803109a6143c1168837029e055c1b980750022020200ac0030dc20ddc000862904a6085c04e8401098e047c36584b30a561fb408081110046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h28 h29 h31 h44 h50 h52 h58 h59 h64 h92 h100 h125 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u93 := (R u29 Z1447 29)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1217,Z2791,Z4006⟩,⟨(R u65 Z415 65),Z1646,Z3318,Z4098⟩,⟨(R u14 Z654 14),Z2011,Z3658,(R u14 Z654 14)⟩,⟨Z919,(R u126 Z2372 126),Z3900,Z919⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u29 Z1254 29) 57),Z2859,Z4024⟩,⟨Z470,Z1727,Z3386,Z4117⟩,⟨(R u14 Z762 14),Z2117,Z3724,(R u14 Z762 14)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2458 u44 44) u64 64),(R Z3927 u50 50),(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z157,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4044 u50 50)⟩,⟨Z503,(R (R Z1844 u44 44) u52 52),Z3500,Z4135⟩,⟨(R u65 Z840 65),(R (R Z2193 u44 44) u59 59),Z3803,(R u65 Z840 65)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2589 u113 113) u122 122),(R Z3948 u100 100),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u126 Z1541 126),(R u126 (R u125 Z3194 125) 126),Z4076⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1933 101),Z3579,(R Z4154 u50 50)⟩,⟨Z897,Z2268,Z3860,Z897⟩,⟨(R u71 Z1171 71),Z2682,(R Z3987 u100 100),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1223,(R u126 Z2797 126),Z4010⟩,⟨Z444,(R (R Z1655 u92 92) u95 95),Z3327,(R Z4104 u100 100)⟩,⟨(R u14 Z668 14),Z2029,Z3665,(R u14 Z668 14)⟩,⟨Z926,Z2385,Z3906,Z926⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1311 u28 28) u58 58),(R (R Z2885 u52 52) u64 64),(R Z4028 u50 50)⟩,⟨Z482,Z1757,Z3410,(R Z4121 u50 50)⟩,⟨(R u14 Z772 14),(R (R Z2143 u44 44) u58 58),Z3758,(R u14 Z772 14)⟩,⟨(R (R Z996 u28 28) u52 52),Z2478,Z3932,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z164,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4049 u127 127)⟩,⟨Z522,(R u37 (R Z1888 u5 5) 37),Z3510,Z4140⟩,⟨Z864,Z2205,Z3823,Z864⟩,⟨Z1113,(R (R Z2615 u52 52) u59 59),Z3952,Z1113⟩⟩,⟨⟨(R u71 Z331 71),(R u31 (R u29 Z1555 29) 31),(R u31 Z3231 31),Z4083⟩,⟨Z576,(R u101 Z1939 101),Z3616,Z4159⟩,⟨Z903,(R u37 Z2278 37),Z3864,Z903⟩,⟨Z1187,Z2691,Z3991,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1228,Z2807,Z4014⟩,⟨(R u14 Z452 14),(R u37 (R u1 Z1666 1) 37),Z3333,(R (R Z4108 u50 50) u100 100)⟩,⟨(R u31 (R u7 Z713 7) 31),Z2051,Z3708,(R u31 (R u7 Z713 7) 31)⟩,⟨Z952,Z2394,(R Z3916 u100 100),Z952⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1331,Z2907,(R Z4033 u127 127)⟩,⟨(R Z489 u78 78),Z1773,Z3430,Z4125⟩,⟨Z777,Z2161,Z3762,Z777⟩,⟨Z1009,Z2487,(R Z3938 u127 127),Z1009⟩⟩,⟨⟨(R u14 Z264 14),(R u29 Z1505 29),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4068⟩,⟨Z529,Z1905,Z3534,Z4144⟩,⟨Z875,Z2252,Z3830,Z875⟩,⟨Z1127,Z2630,Z3956,Z1127⟩⟩,⟨⟨(R u7 Z342 7),(R u31 Z1563 31),(R u126 Z3303 126),Z4089⟩,⟨Z585,(R u37 (R u7 Z1962 7) 37),Z3632,(R Z4166 u127 127)⟩,⟨Z907,(R u14 Z2333 14),Z3880,Z907⟩,⟨Z1197,(R u37 Z2703 37),Z3995,Z1197⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1244 57),Z2815,Z4020⟩,⟨(R u14 Z457 14),(R u101 (R u65 Z1692 65) 101),Z3359,(R (R Z4113 u100 100) u127 127)⟩,⟨(R u71 Z746 71),(R u57 Z2070 57),Z3718,(R u71 Z746 71)⟩,⟨Z964,(R (R Z2432 u109 109) u127 127),Z3922,Z964⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2927 57),Z4040⟩,⟨Z494,Z1831,Z3437,(R Z4131 u127 127)⟩,⟨Z802,(R (R Z2168 u105 105) u122 122),Z3784,Z802⟩,⟨(R u29 Z1025 29),(R Z2511 u50 50),Z3943,(R u29 Z1025 29)⟩⟩,⟨⟨(R u7 Z305 7),(R u14 Z1512 14),(R u126 (R u125 Z3187 125) 126),Z4072⟩,⟨Z546,(R u37 Z1911 37),Z3569,Z4149⟩,⟨Z891,Z2259,Z3837,Z891⟩,⟨(R u71 Z1158 71),Z2674,Z3981,(R u71 Z1158 71)⟩⟩,⟨⟨Z387,(R u31 Z1571 31),Z3307,Z4093⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1988 71) 101),Z3652,(R Z598 u92 92)⟩,⟨Z911,(R u14 Z2344 14),Z3885,Z911⟩,⟨Z1209,Z2757,Z4000,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1219,(R u126 Z2793 126),Z4007⟩,⟨(R (R Z436 u89 89) u105 105),Z1652,Z3319,(R Z4101 u127 127)⟩,⟨(R u14 Z656 14),Z2023,Z3660,(R u14 Z656 14)⟩,⟨Z921,(R (R Z2377 u78 78) u109 109),Z3902,Z921⟩⟩,⟨⟨(R u65 Z66 65),Z1288,(R (R Z2880 u52 52) u64 64),Z4025⟩,⟨Z476,(R Z1735 u50 50),Z3388,Z4118⟩,⟨(R u14 Z769 14),(R (R Z2138 u44 44) u58 58),Z3733,(R u14 Z769 14)⟩,⟨(R Z993 u52 52),(R Z2459 u64 64),(R Z3928 u50 50),(R Z993 u52 52)⟩⟩,⟨⟨Z158,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4045⟩,⟨Z509,(R u37 Z1873 37),Z3505,Z4136⟩,⟨(R u65 Z843 65),(R (R Z2194 u44 44) u59 59),Z3805,(R u65 Z843 65)⟩,⟨Z1076,(R (R Z2591 u113 113) u122 122),Z3949,Z1076⟩⟩,⟨⟨(R u71 Z320 71),(R u126 Z1544 126),(R u126 Z3199 126),(R Z4078 u127 127)⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1936 101),Z3589,(R Z4155 u50 50)⟩,⟨Z899,(R Z2270 u100 100),Z3861,Z899⟩,⟨(R u71 Z1174 71),Z2684,Z3988,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1225,(R u126 Z2799 126),(R Z4011 u50 50)⟩,⟨(R u14 Z446 14),(R Z1656 u95 95),Z3328,(R Z4105 u100 100)⟩,⟨(R u14 Z675 14),Z2030,Z3670,(R u14 Z675 14)⟩,⟨Z943,Z2388,Z3909,Z943⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),Z2902,Z4029⟩,⟨Z486,Z1758,Z3424,Z4122⟩,⟨(R u14 Z773 14),Z2154,Z3759,(R u14 Z773 14)⟩,⟨Z997,Z2482,Z3933,Z997⟩⟩,⟨⟨Z179,(R (R u29 Z1472 29) u61 61),Z3095,Z4065⟩,⟨Z523,(R u101 Z1889 101),Z3512,(R Z4141 u50 50)⟩,⟨Z865,(R (R Z2217 u105 105) u123 123),Z3826,Z865⟩,⟨Z1115,(R (R Z2616 u52 52) u59 59),Z3953,Z1115⟩⟩,⟨⟨(R u71 Z332 71),(R u31 (R u29 Z1556 29) 31),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4084⟩,⟨Z577,(R u101 Z1940 101),Z3618,(R Z4161 u127 127)⟩,⟨Z904,(R Z2299 u61 61),Z3866,Z904⟩,⟨Z1193,(R Z2694 u100 100),Z3992,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1231,Z2808,(R Z4016 u127 127)⟩,⟨(R u14 Z453 14),(R u37 (R u1 Z1672 1) 37),Z3335,(R Z4109 u100 100)⟩,⟨(R u31 (R u7 Z722 7) 31),Z2052,Z3710,(R u31 (R u7 Z722 7) 31)⟩,⟨Z954,Z2401,Z3918,Z954⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1335 u89 89) u92 92),Z2909,Z4035⟩,⟨(R Z491 u78 78),Z1791,Z3433,Z4126⟩,⟨Z790,(R (R Z2164 u105 105) u122 122),Z3763,Z790⟩,⟨(R Z1017 u92 92),(R u57 Z2499 57),Z3940,(R Z1017 u92 92)⟩⟩,⟨⟨(R u14 Z267 14),(R u29 (R u14 Z1506 14) 29),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4069⟩,⟨Z535,(R u37 Z1906 37),Z3563,(R Z4146 u127 127)⟩,⟨Z876,Z2253,Z3831,Z876⟩,⟨Z1128,(R (R Z2641 u113 113) u123 123),Z3957,Z1128⟩⟩,⟨⟨(R u7 Z343 7),(R u31 (R u29 Z1566 29) 31),(R u126 Z3304 126),Z4090⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1971 7) 37),Z3633,(R Z593 u92 92)⟩,⟨Z908,(R u14 Z2336 14),Z3881,Z908⟩,⟨Z1199,(R u37 Z2719 37),Z3996,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2824,Z4021⟩,⟨(R u14 Z458 14),(R u101 (R u65 Z1698 65) 101),Z3382,Z4114⟩,⟨(R u71 Z749 71),(R u57 Z2074 57),Z3719,(R u71 Z749 71)⟩,⟨Z966,(R (R Z2434 u109 109) u127 127),Z3924,Z966⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1341,(R u57 Z2928 57),Z4041⟩,⟨Z496,(R (R Z1839 u44 44) u52 52),Z3439,Z4132⟩,⟨Z803,Z2170,Z3787,Z803⟩,⟨(R u29 Z1028 29),Z2580,Z3945,(R u29 Z1028 29)⟩⟩,⟨⟨(R u7 Z306 7),(R u14 Z1517 14),(R u126 (R u125 Z3188 125) 126),(R Z4073 u50 50)⟩,⟨(R Z568 u44 44),(R u37 Z1913 37),Z3570,Z4150⟩,⟨Z892,Z2261,Z3854,Z892⟩,⟨(R u71 Z1161 71),Z2675,Z3982,(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z389 1),(R u31 Z1572 31),Z3308,Z4094⟩,⟨(R u29 (R u14 Z602 14) 29),(R u101 (R u71 Z1997 71) 101),Z3653,(R u29 (R u14 Z602 14) 29)⟩,⟨Z913,(R u14 Z2347 14),Z3895,Z913⟩,⟨Z1210,Z2769,Z4002,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,(R u126 Z2794 126),Z4008⟩,⟨Z440,(R (R Z1653 u92 92) u95 95),Z3321,(R Z4102 u127 127)⟩,⟨(R u14 Z661 14),Z2025,Z3661,(R u14 Z661 14)⟩,⟨Z922,Z2382,Z3903,Z922⟩⟩,⟨⟨(R u65 Z67 65),(R Z1309 u28 28),(R (R Z2881 u52 52) u64 64),Z4026⟩,⟨Z480,(R Z1737 u50 50),Z3390,Z4119⟩,⟨(R u14 Z770 14),(R (R Z2140 u44 44) u58 58),Z3750,(R u14 Z770 14)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2460 u44 44) u64 64),Z3929,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z160,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4046⟩,⟨Z514,(R u37 Z1879 37),Z3508,Z4137⟩,⟨(R u65 Z849 65),(R (R Z2195 u44 44) u59 59),Z3811,(R u65 Z849 65)⟩,⟨Z1097,(R (R Z2592 u113 113) u122 122),Z3950,Z1097⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1547 u78 78) u93 93),(R u126 Z3200 126),(R Z4080 u100 100)⟩,⟨Z573,(R u101 Z1937 101),Z3613,(R (R Z4157 u50 50) u127 127)⟩,⟨Z901,(R Z2271 u100 100),Z3862,Z901⟩,⟨Z1182,Z2686,Z3989,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1226,(R Z2802 u117 117),Z4012⟩,⟨Z450,(R (R Z1657 u92 92) u95 95),Z3330,(R Z4106 u100 100)⟩,⟨(R u14 Z678 14),Z2031,Z3696,(R u14 Z678 14)⟩,⟨Z945,Z2389,Z3910,Z945⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1313 u58 58),Z2904,Z4030⟩,⟨(R Z487 u78 78),(R Z1760 u100 100),Z3425,Z4123⟩,⟨(R u14 Z774 14),Z2156,Z3760,(R u14 Z774 14)⟩,⟨Z999,Z2485,Z3934,Z999⟩⟩,⟨⟨Z184,Z1500,(R (R Z3099 u122 122) u123 123),Z4066⟩,⟨Z525,(R u101 Z1890 101),Z3514,Z4142⟩,⟨Z866,(R (R Z2220 u105 105) u123 123),Z3828,Z866⟩,⟨Z1119,(R (R Z2618 u52 52) u59 59),(R Z3954 u50 50),Z1119⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u31 (R u29 Z1557 29) 31),(R u126 Z3301 126),Z4086⟩,⟨Z579,(R u101 Z1941 101),Z3619,Z4162⟩,⟨Z905,Z2329,Z3868,Z905⟩,⟨Z1194,(R Z2696 u100 100),(R Z3993 u50 50),Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1239 57),Z2811,Z4017⟩,⟨Z455,(R u37 (R u1 Z1677 1) 37),Z3337,(R Z4110 u100 100)⟩,⟨(R u7 Z723 7),(R Z2058 u100 100),Z3713,(R u7 Z723 7)⟩,⟨Z958,Z2408,Z3919,Z958⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2911,Z4037⟩,⟨(R Z492 u78 78),(R Z1813 u100 100),Z3434,Z4127⟩,⟨Z794,(R (R Z2166 u105 105) u122 122),Z3764,Z794⟩,⟨(R Z1021 u92 92),(R u57 Z2503 57),Z3941,(R Z1021 u92 92)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u29 (R u14 Z1508 14) 29),(R (R Z3103 u92 92) u123 123),Z4070⟩,⟨Z538,(R u37 Z1907 37),Z3564,(R Z4147 u50 50)⟩,⟨Z878,Z2255,Z3832,Z878⟩,⟨(R u7 Z1135 7),(R (R Z2644 u113 113) u123 123),(R Z3959 u127 127),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z366 71),(R u31 (R u29 Z1568 29) 31),(R u126 Z3305 126),(R Z4091 u50 50)⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1973 7) 37),Z3635,(R Z595 u92 92)⟩,⟨Z909,Z2340,Z3882,Z909⟩,⟨Z1200,(R Z2722 u61 61),(R Z3998 u127 127),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 (R u29 Z1248 29) 57),(R (R Z2856 u117 117) u127 127),(R Z4022 u100 100)⟩,⟨(R u14 Z459 14),Z1712,Z3384,Z4115⟩,⟨Z758,(R u57 Z2076 57),Z3721,Z758⟩,⟨Z970,Z2435,Z3925,Z970⟩⟩,⟨⟨Z141,(R (R Z1365 u28 28) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4042⟩,⟨Z497,(R (R Z1842 u44 44) u52 52),Z3456,Z4133⟩,⟨Z804,Z2188,Z3789,Z804⟩,⟨(R u29 Z1032 29),Z2583,Z3946,(R u29 Z1032 29)⟩⟩,⟨⟨(R u7 Z315 7),Z1537,(R u126 (R u125 Z3192 125) 126),Z4074⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z1915 37),Z3572,(R Z4152 u127 127)⟩,⟨Z894,Z2262,Z3858,Z894⟩,⟨(R u71 Z1165 71),Z2677,Z3984,(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1606,Z3309,Z4096⟩,⟨(R u29 (R u14 Z605 14) 29),(R u101 (R u71 Z1999 71) 101),Z3654,(R u29 (R u14 Z605 14) 29)⟩,⟨Z914,(R u126 Z2367 126),Z3896,Z914⟩,⟨Z1213,(R (R Z2778 u50 50) u62 62),Z4004,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R u126 Z2796 126),Z4009⟩,⟨(R u14 Z441 14),(R (R Z1654 u92 92) u95 95),Z3322,(R Z4103 u100 100)⟩,⟨(R u14 Z665 14),Z2028,Z3663,(R u14 Z665 14)⟩,⟨Z924,Z2383,Z3904,Z924⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1310 u28 28) u58 58),(R (R Z2884 u52 52) u64 64),Z4027⟩,⟨Z481,Z1755,Z3408,(R Z4120 u50 50)⟩,⟨(R u14 Z771 14),(R (R Z2141 u44 44) u58 58),Z3756,(R u14 Z771 14)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2461 u44 44) u64 64),Z3930,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z161,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4047⟩,⟨Z519,(R u37 Z1880 37),Z3509,(R Z4139 u127 127)⟩,⟨(R (R Z859 u89 89) u113 113),Z2201,Z3813,(R (R Z859 u89 89) u113 113)⟩,⟨Z1101,Z2594,Z3951,Z1101⟩⟩,⟨⟨(R u71 Z330 71),(R u31 (R u29 Z1554 29) 31),(R u126 (R Z3210 u122 122) 126),Z4082⟩,⟨Z574,(R u101 Z1938 101),Z3615,Z4158⟩,⟨Z902,(R Z2273 u100 100),Z3863,Z902⟩,⟨Z1183,Z2688,Z3990,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1227,Z2806,Z4013⟩,⟨(R u14 Z451 14),(R Z1658 u92 92),Z3331,(R Z4107 u100 100)⟩,⟨(R u7 Z710 7),Z2034,Z3707,(R u7 Z710 7)⟩,⟨Z948,Z2392,Z3914,Z948⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1314 u28 28) u58 58),Z2906,Z4031⟩,⟨(R Z488 u78 78),Z1765,Z3427,Z4124⟩,⟨Z776,Z2158,Z3761,Z776⟩,⟨Z1000,Z2486,(R Z3937 u127 127),Z1000⟩⟩,⟨⟨(R Z190 u100 100),(R u29 Z1501 29),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4067 u100 100)⟩,⟨Z526,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3515,Z4143⟩,⟨Z869,(R (R Z2222 u105 105) u123 123),Z3829,Z869⟩,⟨Z1126,(R (R Z2619 u52 52) u59 59),Z3955,Z1126⟩⟩,⟨⟨(R u7 Z341 7),(R u31 Z1562 31),(R u126 Z3302 126),Z4088⟩,⟨Z581,Z1957,Z3620,(R Z4164 u127 127)⟩,⟨Z906,Z2330,Z3875,Z906⟩,⟨Z1195,(R Z2698 u100 100),Z3994,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u29 Z1242 29) 57),Z2813,Z4019⟩,⟨Z456,(R u37 (R u1 Z1678 1) 37),Z3339,(R Z4111 u100 100)⟩,⟨(R u71 Z740 71),(R u57 Z2067 57),Z3716,(R u71 Z740 71)⟩,⟨Z961,Z2415,Z3920,Z961⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2926 57),(R Z4038 u100 100)⟩,⟨Z493,(R Z1814 u100 100),Z3436,(R Z4130 u127 127)⟩,⟨Z801,(R (R Z2167 u105 105) u122 122),Z3767,Z801⟩,⟨(R Z1022 u92 92),(R u57 Z2506 57),Z3942,(R Z1022 u92 92)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1511,(R u126 (R u125 Z3186 125) 126),Z4071⟩,⟨Z541,(R u37 Z1910 37),Z3568,Z4148⟩,⟨Z881,Z2256,Z3833,Z881⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z2646 u113 113) u123 123),Z3980,(R u31 (R u7 Z1149 7) 31)⟩⟩,⟨⟨Z386,(R u31 (R u29 Z1569 29) 31),(R u126 Z3306 126),(R Z4092 u50 50)⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1974 7) 37),Z3651,(R Z597 u92 92)⟩,⟨Z910,(R u14 Z2342 14),Z3883,Z910⟩,⟨Z1201,Z2753,Z3999,Z1201⟩⟩⟩,⟨⟨⟨Z61,(R u57 (R u29 Z1253 29) 57),(R (R Z2858 u117 117) u127 127),Z4023⟩,⟨Z469,Z1723,Z3385,Z4116⟩,⟨(R u14 Z761 14),(R u57 Z2080 57),Z3722,(R u14 Z761 14)⟩,⟨Z973,(R (R Z2456 u44 44) u64 64),Z3926,Z973⟩⟩,⟨⟨Z155,(R (R (R Z1388 u89 89) u92 92) u95 95),Z3052,Z4043⟩,⟨Z499,(R (R Z1843 u44 44) u52 52),Z3458,(R Z4134 u50 50)⟩,⟨(R u1 Z814 1),(R (R Z2191 u44 44) u59 59),Z3792,(R u1 Z814 1)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2588 u113 113) u122 122),Z3947,(R (R (R Z1073 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R u126 Z1539 126),(R u126 (R u125 Z3193 125) 126),Z4075⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1932 101),Z3577,(R Z4153 u50 50)⟩,⟨Z895,Z2265,Z3859,Z895⟩,⟨(R u71 Z1167 71),Z2678,Z3986,(R u71 Z1167 71)⟩⟩,⟨⟨Z410,(R (R Z1632 u28 28) u64 64),Z3310,Z4097⟩,⟨(R u29 (R u14 Z609 14) 29),(R u101 (R u71 Z2000 71) 101),Z3656,(R u29 (R u14 Z609 14) 29)⟩,⟨Z917,(R u126 Z2369 126),Z3899,Z917⟩,⟨Z1215,(R u126 Z2790 126),(R Z4005 u100 100),Z1215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
