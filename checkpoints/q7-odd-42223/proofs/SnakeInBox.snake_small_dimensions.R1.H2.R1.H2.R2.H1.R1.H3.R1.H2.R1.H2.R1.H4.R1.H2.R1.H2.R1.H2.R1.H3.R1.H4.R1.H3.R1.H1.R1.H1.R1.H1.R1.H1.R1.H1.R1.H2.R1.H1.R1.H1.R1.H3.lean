import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 3422871587) (lf 55531042054213) (lf 15369789603)) (node (node (lf 253969) (lf 98967589650476) (lf 253969) (lf 253969)) (lf 129205167038635) (lf 5436448837) (lf 16846250155)) (node (node (lf 954848893111255172) (lf 123158187999296) (lf 954848893111255172) (lf 954848893111255172)) (lf 12953460881) (lf 14564368581) (lf 17114783975)) (node (node (lf 121506572230797) (lf 17047715966) (lf 121506572230797) (lf 121506572230797)) (lf 35738356244535) (lf 123709890928845) (lf 3162383))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 7822338331541218279556) (lf 1044961022799544484)) (node (node (lf 5435957261) (lf 102266661453876) (lf 5435957261) (lf 5435957261)) (lf 216197523944275980) (lf 14832738445) (lf 15906480301)) (node (node (lf 118207768879251) (lf 15302418532) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 119311441764553) (lf 16980598971)) (node (lf 10805829783) (lf 96111964126363120197550110) (lf 69825498701911) (lf 3178789))) (node (node (node (lf 1237127) (lf 100065759117336) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 57729259986953) (lf 8781695141208057757862)) (node (node (lf 14027202705) (lf 12214362166) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 14027432137) (lf 17114718383)) (node (node (lf 10268893321) (lf 14227767375) (lf 10268893321) (lf 10268893321)) (lf 30239992635415) (lf 6241869907) (lf 69826438225983)) (node (lf 35736342732825) (lf 140200551833775) (lf 140202699579551) (lf 3244351))) (node (node (node (lf 7379382255801213173892) (lf 98966515908636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879637157) (lf 8560262142083443769480) (lf 1908965)) (node (node (lf 12147957907) (lf 12482895930) (lf 12147957907) (lf 12147957907)) (lf 8781505959783715651750) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 102814874558611) (lf 16913170516) (lf 102814874558611) (lf 102814874558611)) (lf 1107989974220062870) (lf 1810525) (lf 3187075)) (node (lf 88521223381137) (lf 12953567392) (lf 123709890961617) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 46734412128261) (lf 8634112179769926238370)) (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 7315497029) (lf 59930162339885)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 52232641470487) (lf 16577781943)) (node (lf 1302559) (lf 35738356211759) (lf 123709890863261) (lf 3293455))) (node (node (node (lf 4630814725) (lf 1105999) (lf 4630814725) (lf 4630814725)) (lf 10773348923200854310916) (lf 1630279) (lf 61029808365639)) (node (node (lf 3288604689) (lf 109963242962996) (lf 3288604689) (lf 3288604689)) (lf 486415151055273996) (lf 778319) (lf 9298226494919463764140)) (node (node (lf 118208171532435) (lf 2064579) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 119311441666201) (lf 16846250171)) (node (lf 12819095707) (lf 106115691405471) (lf 52232909938719) (lf 3211559))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 360328107062231048) (lf 1908841)) (node (node (lf 3422740499) (lf 13893025846) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 15101206729) (lf 16040960177)) (node (node (lf 10805780617) (lf 15301640271) (lf 10805780617) (lf 10805780617)) (lf 30239925518358) (lf 8255168603) (lf 69826371108926)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 9371950412022486253726) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 10469531676) (lf 42334217805837) (lf 42334217805837)) (lf 1044931881714614408) (lf 12175328519692063703106) (lf 7449976939)) (node (node (lf 14295670931) (lf 123157785346106) (lf 14295670931) (lf 14295670931)) (lf 1369121227842879504) (lf 14698602707) (lf 67076786634802)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 549473243359494186) (lf 53332555767885) (lf 3260675)) (node (lf 123705863938193) (lf 1597507) (lf 1013431976714764448) (lf 3293523)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 15235080355) (lf 117111747322053) (lf 486445941139456068)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 26941055131685) (lf 14027432133) (lf 15906726061)) (node (node (lf 47832447000599) (lf 1695939) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 51682885550102) (lf 8523833451)) (node (lf 2080595991) (lf 69823350956063) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (lf 99517413499043) (lf 12027736550504854511682) (lf 495453140528414758)) (node (node (lf 10805715085) (lf 117659824472116) (lf 10805715085) (lf 10805715085)) (lf 792728653582860428) (lf 1827023) (lf 69826438324271)) (node (node (lf 7895918115861830975622) (lf 13893173320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557179428) (lf 123709622395033) (lf 16980590828)) (node (lf 14966841503) (lf 140200686117047) (lf 105785658223678075989245982) (lf 3326247))) (node (node (node (lf 9731907717) (lf 116558433779736) (lf 9731907717) (lf 9731907717)) (lf 11745419427) (lf 119311039013063) (lf 7047258185)) (node (node (lf 1237139) (lf 125356540198966) (lf 1237139) (lf 1237139)) (lf 12819243183) (lf 8265082710607389065360) (lf 130857723298000)) (node (node (lf 1269787) (lf 2064463) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 14967087323) (lf 140204310388927)) (node (lf 53330676293649) (lf 35738289045536) (lf 53332622934096) (lf 3342663))) (node (node (node (lf 112709673787525) (lf 13892812828) (lf 112709673787525) (lf 112709673787525)) (lf 1400875) (lf 1925325) (lf 7449960491)) (node (node (lf 12147957893) (lf 139650460008506) (lf 12147957893) (lf 12147957893)) (lf 1450159) (lf 1744981) (lf 2023603)) (node (node (lf 17594132414476) (lf 126458870415456) (lf 17594132414476) (lf 17594132414476)) (lf 4501284809600976371738) (lf 12839366271999406604316) (lf 3350935)) (node (lf 123708011454617) (lf 811075) (lf 1859683) (lf 3244381)))) (node (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (lf 29140078338083) (lf 117111478853765) (lf 125909316706469)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 14832738501) (lf 15906676941)) (node (node (lf 10256632915856673923090) (lf 14362894422) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840803) (lf 9076770979996205891734) (lf 8255135803)) (node (lf 6375596055) (lf 69823216705583) (lf 1826911) (lf 3277083))) (node (node (node (lf 1351813) (lf 17046757502) (lf 1351813) (lf 1351813)) (lf 15369347237) (lf 8486466157489704943750) (lf 131407143526567)) (node (node (lf 11879456905) (lf 16912908340) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 53331750395921) (lf 16040943847)) (node (node (lf 1677901832) (lf 125357748158536) (lf 1677901832) (lf 1677901832)) (lf 12148170917) (lf 1008925627905540248) (lf 2089087)) (node (lf 35736342749209) (lf 105015911309471) (lf 140202833862871) (lf 3244337))) (node (node (node (lf 10268844169) (lf 126454038577176) (lf 10268844169) (lf 10268844169)) (lf 15503581351) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 5704933395) (lf 130857454665904)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 14967070931) (lf 1148555359906676926)) (node (lf 123705863954589) (lf 35738289045536) (lf 53332488618016) (lf 3260747))) (node (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 1925315) (lf 16846266603)) (node (node (lf 14295474309) (lf 12885549120) (lf 14295474309) (lf 14295474309)) (lf 1450157) (lf 50583239802948) (lf 1859795)) (node (node (lf 50579481247756) (lf 16913301604) (lf 50579481247756) (lf 50579481247756)) (lf 1126004372998013082) (lf 123709890977949) (lf 3326217)) (node (lf 1335331) (lf 1859779) (lf 7181492323) (lf 3244383))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (lf 3422904355) (lf 46734143692805) (lf 15772475619)) (node (node (lf 385055) (lf 100067101294636) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 954862087250788484) (lf 125357211287616) (lf 954862087250788484) (lf 954862087250788484)) (lf 1581233) (lf 14832804037) (lf 17114783959)) (node (lf 14832378013) (lf 35738356244527) (lf 139103322218709) (lf 3211535))) (node (node (node (lf 4630585349) (lf 1105987) (lf 4630585349) (lf 4630585349)) (lf 55528357404677) (lf 8412634141899923931268) (lf 1062975421309026468)) (node (node (lf 2214731785) (lf 105565196386356) (lf 2214731785) (lf 2214731785)) (lf 486415151055323172) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 119311441764505) (lf 17114816747)) (node (lf 12819112095) (lf 96114251522628260181950494) (lf 53332690001951) (lf 3227941))) (node (node (node (lf 1368199) (lf 102264782405656) (lf 1368199) (lf 1368199)) (lf 125906229436549) (lf 44535120437257) (lf 9076843046387410583718)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243499) (lf 114912724066449) (lf 9372022478413690945710)) (node (node (lf 14563877015) (lf 14228774996) (lf 14563877015) (lf 14563877015)) (lf 34638307581975) (lf 8255152219) (lf 69827176546398)) (node (lf 53328528777241) (lf 140200551833759) (lf 8265145767599913156766) (lf 3277119))) (node (node (node (lf 15944059559941) (lf 100066027552796) (lf 15944059559941) (lf 15944059559941)) (lf 15637733541) (lf 8560262142083443753096) (lf 15638241481)) (node (node (lf 14295441555) (lf 13893058618) (lf 14295441555) (lf 14295441555)) (lf 1450033) (lf 14430150867) (lf 811091)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 9076653868811560468630) (lf 53332555817045) (lf 3195139)) (node (lf 106113677893785) (lf 106115624206496) (lf 123709890961569) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 12013838499) (lf 55531042021381) (lf 1876069)) (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 7315628109) (lf 1639370194860736556)) (node (node (lf 47830433718291) (lf 13422362691) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 51682885648454) (lf 16577650871)) (node (lf 2214846487) (lf 35738356211743) (lf 139103322218653) (lf 3326223))) (node (node (node (lf 306264566675865605) (lf 1695879) (lf 306264566675865605) (lf 306264566675865605)) (lf 11611185315) (lf 56630687899719) (lf 61029808365607)) (node (node (lf 5436088337) (lf 12080242740) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 909391) (lf 1957999)) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 123709622493385) (lf 16846119099)) (node (lf 14966579355) (lf 140200686117051) (lf 69825364418591) (lf 3227943))) (node (node (node (lf 40133852274697) (lf 109961363914776) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 468414498119122952) (lf 7047274597)) (node (node (lf 5570224147) (lf 116560447045686) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 123709085524113) (lf 16040927441)) (node (node (lf 14563942553) (lf 15302516836) (lf 14563942553) (lf 14563942553)) (lf 34088551759894) (lf 6376087579) (lf 572024230268092478)) (node (lf 35736342700049) (lf 9371806279240076607646) (lf 1843297) (lf 3342661))) (node (node (node (lf 9887797112474236461060) (lf 13087506460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127554490237064) (lf 1695949) (lf 7315742763)) (node (node (lf 10537345157) (lf 125356808634426) (lf 10537345157) (lf 10537345157)) (lf 11879702701) (lf 14430134419) (lf 2056439)) (node (node (lf 837756402579759250) (lf 16913186902) (lf 837756402579759250) (lf 837756402579759250)) (lf 549473243359494170) (lf 53332555767837) (lf 3285391)) (node (lf 123708011454621) (lf 565315) (lf 1013431976714698912) (lf 3342675)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 15235113123) (lf 125907840344261) (lf 486445941139456036)) (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 14832771277) (lf 139104127639781)) (node (node (lf 30238650327059) (lf 14227767363) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 9076798002144061571270) (lf 8523833435)) (node (lf 4228112411) (lf 34638576148527) (lf 139103053652125) (lf 3326231))) (node (node (node (lf 1155205) (lf 15301927012) (lf 1155205) (lf 1155205)) (lf 125906229436579) (lf 127008023060679) (lf 468430992672604198)) (node (node (lf 11879456909) (lf 123157382692916) (lf 11879456909) (lf 11879456909)) (lf 1062946280693907620) (lf 1958095) (lf 69826438291503)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 434226) (lf 1008925627905638600) (lf 16980590812)) (node (lf 1318945) (lf 140200686117039) (lf 123710025195735) (lf 3195179))) (node (node (node (lf 10268778629) (lf 117657945423896) (lf 10268778629) (lf 10268778629)) (lf 12282290339) (lf 114912455614601) (lf 15638257893)) (node (node (lf 1269907) (lf 126456051843126) (lf 1269907) (lf 1269907)) (lf 16040468655) (lf 1728595) (lf 130857723297968)) (node (node (lf 32437673631771) (lf 2064591) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 14832853203) (lf 1148555360443678942)) (node (lf 87046200935750735069642768) (lf 4362584112) (lf 436900847076114464) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (lf 58827026571307) (lf 1794255) (lf 4501501009324950700074)) (node (node (lf 14295441541) (lf 12885450816) (lf 14295441541) (lf 14295441541)) (lf 12953460911) (lf 50583239802948) (lf 2056419)) (node (node (lf 414348759850500108) (lf 16913268832) (lf 414348759850500108) (lf 414348759850500108)) (lf 855786745484361882) (lf 12839352759550854397980) (lf 3178761)) (node (lf 123708011454609) (lf 1614019) (lf 6913040483) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 12080701492) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357404707) (lf 125907571875973) (lf 130307497435301)) (node (node (lf 1140957193) (lf 16912842796) (lf 1140957193) (lf 1140957193)) (lf 59926672416805) (lf 15906480325) (lf 15906676909)) (node (node (lf 10256777031044749778962) (lf 15033172035) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840787) (lf 9076798002144061472918) (lf 17114833147)) (node (lf 6375858207) (lf 69823216705567) (lf 53332690034775) (lf 3178785))) (node (node (node (lf 1613957) (lf 85772107743256) (lf 1613957) (lf 1613957)) (lf 12148056197) (lf 1646665) (lf 131407143297191)) (node (node (lf 14026940553) (lf 139650057355316) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 53331750363153) (lf 17114718443)) (node (node (lf 17593863946248) (lf 126457259802696) (lf 17593863946248) (lf 17593863946248)) (lf 12148162724) (lf 1008925627771322520) (lf 69827243663455)) (node (lf 53328528793625) (lf 140200551866551) (lf 123710025162911) (lf 3260721))) (node (node (node (lf 110511187435657) (lf 16912678936) (lf 110511187435657) (lf 110511187435657)) (lf 15503646887) (lf 7969930299079227113608) (lf 1908967)) (node (node (lf 12013756563) (lf 12482797626) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 6107619411) (lf 129757943038128)) (node (node (lf 10404369013426501156891) (lf 123159530176596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1107989974220161190) (lf 14967070875) (lf 1148553160883421374)) (node (lf 106113677910169) (lf 4362469408) (lf 123710025212121) (lf 3293515))) (node (node (node (lf 918820095555379332) (lf 126454307012636) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736881380318601250) (lf 1925339) (lf 15906726059)) (node (node (lf 14295670941) (lf 13893107776) (lf 14295670941) (lf 14295670941)) (lf 106114751766673) (lf 6174711876) (lf 1859763)) (node (node (lf 50579682598924) (lf 139653278580836) (lf 50579682598924) (lf 50579682598924)) (lf 1126002723126591642) (lf 139103053766869) (lf 3178765)) (node (lf 2617548835) (lf 1613893) (lf 6913024035) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 3615787041520735256611) (lf 55530236715013) (lf 15504007331)) (node (node (lf 1216014783430770704) (lf 102266124582956) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129205167055019) (lf 7315529805) (lf 1941613)) (node (node (lf 954862087519223940) (lf 126456722931776) (lf 954862087519223940) (lf 954862087519223940)) (lf 1450129) (lf 990910679573217476) (lf 17114783927)) (node (lf 14832345229) (lf 35738356244511) (lf 123709890928797) (lf 3244303))) (node (node (node (lf 2483134469) (lf 1597575) (lf 2483134469) (lf 2483134469)) (lf 55528894275589) (lf 8412670170696942895236) (lf 1062977070777794724)) (node (node (lf 3288473609) (lf 12080144436) (lf 3288473609) (lf 3288473609)) (lf 486415151055323148) (lf 663631) (lf 139104127590573)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 123709622509769) (lf 17114816731)) (node (lf 14966595743) (lf 106115691405495) (lf 69825498701855) (lf 3309861))) (node (node (node (lf 1630343) (lf 105563317338136) (lf 1630343) (lf 1630343)) (lf 8412526040113556504708) (lf 57729796874249) (lf 9076870068535266164902)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 15101206733) (lf 16040960233)) (node (node (lf 119307817394327) (lf 14362001487) (lf 119307817394327) (lf 119307817394327)) (lf 34088551858214) (lf 6241869851) (lf 69827176546366)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 9371954918371161129118) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 102265050841116) (lf 24740957921293) (lf 24740957921293)) (lf 96768164659336) (lf 876621) (lf 1908937)) (node (node (lf 12147990675) (lf 116560715481146) (lf 12147990675) (lf 12147990675)) (lf 35737416622125) (lf 14698586323) (lf 811059)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 53332555816989) (lf 3227907)) (node (lf 123705863938201) (lf 106115624206496) (lf 123709890896033) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 15235063971) (lf 97926090784102505085681668) (lf 57731139018789)) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 7315496973) (lf 15906726117)) (node (node (lf 30238650343447) (lf 13423370312) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 51682885648406) (lf 1144050110474928310)) (node (lf 4228128799) (lf 69823350956087) (lf 139103053717709) (lf 3211543))) (node (node (node (lf 1122437) (lf 14228185172) (lf 1122437) (lf 1122437)) (lf 12148056227) (lf 12027664488512367419458) (lf 61029808136231)) (node (node (lf 5436219409) (lf 13893009460) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 1712335) (lf 69826438324327)) (node (node (lf 118209782210711) (lf 17047249022) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 123709622493337) (lf 139105067180253)) (node (lf 12819095703) (lf 106115691372719) (lf 105784551419033653416149022) (lf 3260711))) (node (node (node (lf 1188963496839159812) (lf 10201194520) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1324087980348203042) (lf 468418346611163144) (lf 57731273498697)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 14027399313) (lf 16040927409)) (node (node (lf 14563877001) (lf 15435874383) (lf 14563877001) (lf 14563877001)) (lf 105015642841255) (lf 6107586587) (lf 140204578693311)) (node (lf 53328528744465) (lf 1581121) (lf 53332690051105) (lf 3211591))) (node (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127555161342088) (lf 1679555) (lf 7449960547)) (node (node (lf 12147990681) (lf 126456320278586) (lf 12147990681) (lf 12147990681)) (lf 106114751783085) (lf 14698569875) (lf 2023651)) (node (node (lf 981871590655615122) (lf 139652339056726) (lf 981871590655615122) (lf 981871590655615122)) (lf 549473243359428634) (lf 53332555702301) (lf 3293443)) (node (lf 106113677861009) (lf 581699) (lf 1013431976446263456) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 10201653272) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 112713432342661) (lf 468429893160960036)) (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 24741897609229) (lf 15906513101) (lf 139104127639725)) (node (node (lf 47832446984211) (lf 14228676692) (lf 47832446984211) (lf 47832446984211)) (lf 3691405347) (lf 8191327264458147414166) (lf 8523833403)) (node (lf 6375596059) (lf 34638576148511) (lf 8265136760400524181660) (lf 3195163))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (lf 12148121765) (lf 7896134315035445444742) (lf 495453140528185382)) (node (node (lf 14026940557) (lf 125356405981236) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907596) (lf 1712209) (lf 13503516619794991923246)) (node (node (lf 18143619768329) (lf 117661166649416) (lf 18143619768329) (lf 18143619768329)) (lf 3557179428) (lf 1008925627905638552) (lf 139105000063196)) (node (lf 18144022470681) (lf 140200686117023) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 15503515811) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 1466515) (lf 16912924726) (lf 1466515) (lf 1466515)) (lf 11745452199) (lf 5839167571) (lf 1071986469257216176)) (node (node (lf 32437539397651) (lf 17046683727) (lf 32437539397651) (lf 32437539397651)) (lf 135802505322663) (lf 16846135515) (lf 1148555360443678910)) (node (lf 88521357631641) (lf 4362584096) (lf 53332622934048) (lf 3195211))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 32438613270563) (lf 1925327) (lf 16040960235)) (node (node (lf 14295670937) (lf 13087801408) (lf 14295670937) (lf 14295670937)) (lf 12953460909) (lf 6174711890) (lf 2056403)) (node (node (lf 50579682598938) (lf 139653010145376) (lf 50579682598938) (lf 50579682598938)) (lf 1126004372998078634) (lf 123709890978005) (lf 3211529)) (node (lf 8264866511433774596240) (lf 1630403) (lf 7181475939) (lf 3162463)))) (node (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (lf 55528894275619) (lf 125908377247941) (lf 1062977070778040516)) (node (node (lf 2214731789) (lf 139649520484396) (lf 2214731789) (lf 2214731789)) (lf 59926672416781) (lf 13758931085) (lf 16980484301)) (node (node (lf 10256777044239291965458) (lf 15033983072) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12282405043) (lf 9076798001593970114710) (lf 16980599019)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 69825498701915) (lf 3244321))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (lf 15369412773) (lf 44535120453701) (lf 9076870068535266394310)) (node (node (lf 11879587985) (lf 102266795671606) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 12396576851988690042896) (lf 17114718439)) (node (node (lf 2147688456) (lf 16913072200) (lf 2147688456) (lf 2147688456)) (lf 1499191) (lf 1794139) (lf 69827243663423)) (node (lf 53330676293663) (lf 140200551866543) (lf 140202833862815) (lf 3309873))) (node (node (node (lf 13490069641) (lf 139648178307096) (lf 13490069641) (lf 13490069641)) (lf 127005875298467) (lf 8560226109437932765320) (lf 15638257865)) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 5839151123) (lf 1007715)) (node (node (lf 10404369013426501148690) (lf 125358553464916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1107989974220161174) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 123705863954585) (lf 106115624206496) (lf 123710025212113) (lf 3342667))) (node (node (node (lf 918828891648401540) (lf 16912711708) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082665643) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 14295670917) (lf 116561118134336) (lf 14295670917) (lf 14295670917)) (lf 12953460909) (lf 14295916741) (lf 1728691)) (node (node (lf 121506840682651) (lf 16913317990) (lf 121506840682651) (lf 121506840682651)) (lf 9224227823600260169882) (lf 121510733455517) (lf 3195149)) (node (lf 3422855203) (lf 46734412161093) (lf 15504023779) (lf 3318163))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3244399) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 11208532131) (lf 55531042086981) (lf 15772442787)) (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 129205167022243) (lf 6241755205) (lf 59930565189677)) (node (node (lf 1237015) (lf 16913006656) (lf 1237015) (lf 1237015)) (lf 12953460881) (lf 1761367) (lf 16577781975)) (node (lf 990879889489084556) (lf 69823350956091) (lf 139103322218701) (lf 3260687))) (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (lf 10773132750418740527108) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 5435957257) (lf 13087703092) (lf 5435957257) (lf 5435957257)) (lf 486413501586505740) (lf 647239) (lf 139104127393965)) (node (node (lf 118209782161559) (lf 2064451) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 123709622509721) (lf 17114816699)) (node (lf 10671579287) (lf 106115691405487) (lf 69825364451415) (lf 3326245))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 468418346611163204) (lf 9076870067985174806694)) (node (node (lf 1812127763) (lf 12214460470) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 14027432081) (lf 16040960209)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 34088551858198) (lf 6376087635) (lf 69827176415294)) (node (lf 53328528777233) (lf 9371810785588751483038) (lf 9371954918370892693662) (lf 3178821))) (node (node (node (lf 24740957888517) (lf 105563585773596) (lf 24740957888517) (lf 24740957888517)) (lf 127555161342116) (lf 876635) (lf 1925227)) (node (node (lf 14295474323) (lf 117660227125306) (lf 14295474323) (lf 14295474323)) (lf 35737416605713) (lf 14295916691) (lf 679987)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 279255615845777434) (lf 51133398294557) (lf 3252619)) (node (lf 106113677893777) (lf 12953452704) (lf 1013431976714764496) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 11476983971) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 3984911095072614285324) (lf 16980484331)) (node (node (lf 47830836387863) (lf 1597519) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 47834259308566) (lf 2056315)) (node (lf 6375612447) (lf 69823350956079) (lf 121510330736797) (lf 3227927))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (lf 15369281699) (lf 12027736546106405347394) (lf 495453140528414790)) (node (node (lf 2951695242168969035784) (lf 116560312827956) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 130303739076749) (lf 1695943) (lf 61030076833839)) (node (node (lf 6715326495144419672198) (lf 13422420040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 119311307448473) (lf 139105000063196)) (node (lf 14966579351) (lf 106115691372703) (lf 105785658228184424664121374) (lf 3309863))) (node (node (node (lf 1188989885118226436) (lf 13892780056) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1324114368627269666) (lf 468418346611146760) (lf 7047274569)) (node (node (lf 369322658980085779) (lf 123157516910646) (lf 369322658980085779) (lf 369322658980085779)) (lf 11879702695) (lf 15101206673) (lf 15906513073)) (node (node (lf 972865490711134344) (lf 15436734566) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642841239) (lf 4501428942933745877018) (lf 140204310388959)) (node (lf 53330676293657) (lf 35738356162593) (lf 53332555735073) (lf 3227975))) (node (node (node (lf 95117487743109) (lf 10469629980) (lf 95117487743109) (lf 95117487743109)) (lf 127555161325704) (lf 1794253) (lf 8255299691)) (node (node (lf 14295474329) (lf 16912957498) (lf 14295474329) (lf 14295474329)) (lf 12953460911) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (lf 549471593488007194) (lf 51132995575837) (lf 3326211)) (node (lf 123705863905425) (lf 680003) (lf 1013430876934635680) (lf 3195229)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 125908377215173) (lf 486445941139210276)) (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 14027432077) (lf 16980484325)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 9076798002144061571222) (lf 8255266875)) (node (lf 4228112407) (lf 69823216705591) (lf 9298154428528259072156) (lf 3244315))) (node (node (node (lf 13221601413) (lf 2064519) (lf 13221601413) (lf 13221601413)) (lf 11611185285) (lf 8486430125394151096454) (lf 495452590436827174)) (node (node (lf 10805715081) (lf 126455917625396) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 53331750395977) (lf 13503584176538449985582)) (node (node (lf 2147688470) (lf 123158724870216) (lf 2147688470) (lf 2147688470)) (lf 434212) (lf 977398781112287384) (lf 16980476124)) (node (lf 35736342749213) (lf 105015911309487) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 13490004101) (lf 125354526933016) (lf 13490004101) (lf 13490004101)) (lf 12282355879) (lf 119311039013061) (lf 15638257893)) (node (node (lf 1728659) (lf 139650191573046) (lf 1728659) (lf 1728659)) (lf 12819226795) (lf 6107603027) (lf 130857723101360)) (node (node (lf 50031738724379) (lf 17047347326) (lf 50031738724379) (lf 50031738724379)) (lf 135801968320663) (lf 14832853147) (lf 1148555360443547838)) (node (lf 106113677910173) (lf 35738289045536) (lf 53332622835744) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 1794243) (lf 15906726115)) (node (node (lf 12147990661) (lf 109964048269376) (lf 12147990661) (lf 12147990661)) (lf 11879686289) (lf 5704925252) (lf 2056371)) (node (node (lf 414348759850500108) (lf 126459138850916) (lf 414348759850500108) (lf 414348759850500108)) (lf 1126004372998078618) (lf 139103322218715) (lf 3227913)) (node (lf 8265006124671624773776) (lf 1728707) (lf 6778806307) (lf 3211615)))) (node (node (node (node (lf 872488965) (lf 12483354682) (lf 872488965) (lf 872488965)) (lf 29140078338053) (lf 125908377182341) (lf 1062977070778040484)) (node (node (lf 3288473613) (lf 100067638165556) (lf 3288473613) (lf 3288473613)) (lf 59926403915789) (lf 15906611405) (lf 16980484269)) (node (node (lf 100615582834835) (lf 15301640259) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 123709622509781) (lf 16980599003)) (node (lf 10805829787) (lf 69823216672799) (lf 53332690034719) (lf 3277089))) (node (node (node (lf 1122439) (lf 98966247473176) (lf 1122439) (lf 1122439)) (lf 15369281669) (lf 40136939708425) (lf 9076870068535266394278)) (node (node (lf 14027071633) (lf 105565330604086) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 12396644407632502292496) (lf 16040911023)) (node (node (lf 10805780631) (lf 139651399532616) (lf 10805780631) (lf 10805780631)) (lf 34638307680279) (lf 6376104027) (lf 69827243532351)) (node (lf 18143888220177) (lf 140200551866527) (lf 140202699612375) (lf 3326257))) (node (node (node (lf 13490135177) (lf 94568469331996) (lf 13490135177) (lf 13490135177)) (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 15638241481)) (node (node (lf 10537345171) (lf 109963645616186) (lf 10537345171) (lf 10537345171)) (lf 16040583343) (lf 6107586579) (lf 1007699)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 3162371)) (node (lf 123708011454623) (lf 12953567408) (lf 123710025212065) (lf 3178833))) (node (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 102815948431523) (lf 1679437) (lf 15772442795)) (node (node (lf 810733705035399300) (lf 117660629778496) (lf 810733705035399300) (lf 810733705035399300)) (lf 11879686289) (lf 14832836821) (lf 1126035161941164210)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 139103053766813) (lf 3244301)) (node (lf 2886000675) (lf 55530505183301) (lf 15772459235) (lf 3342687))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x384078822d0035 0x105c28249838676 0x15942cd85d4930b 0x26262b685d8930f) (w 0x262e28686e7068d 0x263608b85a30716 0xa2423cc4790035 0x96c136498f8412)) (q (w 0x8ec00d49918cb6 0x76404b4993845a 0x8d419d499583d2 0x2666398893c932f) (w 0xba43c088110f6d 0xbe4369499b810a 0x266434f893c933b 0x1c3b8876e933f))) (q (q (w 0x268617183d28edf 0x1f5a4d1c5830e5d 0x1c2348765101e 0x1cca4d3c407134b) (w 0x1a7423e89a98aee 0x24c448689990d1e 0x3d429c4999927a 0x13d24d5c57b0a0a)) (q (w 0x135439989ad8ac2 0x22a44d58933135f 0x184c308822107f6 0x1a7449c847d0be6) (w 0x243434286970d1e 0xf124d5c9351262 0x1cc24d8c0890116 0x1c0c37789991356)))) (q (q (q (w 0x22343a987011276 0x13424ccc93d133e 0x124418284210b06 0x1cbc36986d1047e) (w 0x24e434b861f0c3a 0x24f44cc86490c96 0x1d4c37687011276 0x11f2498c931121a)) (q (w 0xcd24ccc5770b0e 0x1a5c398499f8616 0x24ec32589391357 0x11f24d9c9310d7a) (w 0xcca4dac57b0b1a 0x13a428e49b78616 0x26ee18683309373 0x1c3b2c7670ec9))) (q (q (w 0x237c1dd88c48ecf 0x1e0a4dec30d0616 0x1c04287631026 0x19c0aa8153137f) (w 0x18220a9c17b02ea 0x7241ea420d841a 0x99a4e1c37f1383 0x18c43098247042e)) (q (w 0x1b2436285f3138b 0x1cc434286971272 0x1af449d89b30d56 0x1cc15c49319262) (w 0x271e26785ea9367 0xa324e4c1cf07a9 0x272e15c82b50412 0x9b24e6c30d0665))))) (q (q (q (q (w 0x13da4e7c30500b2 0xc0c13349d187f6 0x25a4eac24713a7 0xf8a4ebc1df03e6) (w 0x83c12f49d985fa 0x2776110833093b7 0xcc24efc0730185 0x198449c49e1842e)) (q (w 0x24c6498893c93c7 0x1dc604287710f15 0x20443b9478b8fa2 0x2796042804f0f02) (w 0x279e18181db07c9 0xcea4f4c1ef012d 0x138c28949eb863e 0x16242bc847c93db))) (q (q (w 0x27c62c8873493df 0x17524f9c1c107b5 0x36409749f58b42 0x195c31f49f7834e) (w 0x198430f49f98bfa 0x27f639086fe93f7 0x15ac4ffc1c90ba9 0x280e27185189403)) (q (w 0x1cc2502c38d07a5 0x16443994a078e36 0xd7c0d681309413 0x204c3ea4a0b86b6) (w 0x283604284690f06 0x5b2507c3970e8d 0x20243d64a118356 0x284e18186d88f5b)))) (q (q (q (w 0x2856331823d04d5 0x53a50bc3030da5 0x207c00d4a1983e2 0x209c4c94a1b91ba) (w 0x38c00d4a1d921a 0x20b44a18096943f 0x17cc32586149443 0x289626484609447)) (q (w 0x1eca48ac9150035 0x15ac27d47b39026 0x28a63528730944f 0x28ae17c8303110d) (w 0x28b617a823504c9 0x190a3cac8130f29 0x135427b4a2f8866 0x287e3008a1e9463))) (q (q (w 0x118422f8491084d 0x28d634f87309467 0xdda51bc3210675 0x8b419d4a398756) (w 0x9b410382449477 0xbbc04b4a3d84de 0xbbc12b826c947f 0x290e1d683589483)) (q (w 0xb44522c1a3012d 0x94c1938358948f 0xd8637883609493 0x95c521ca43075a) (w 0x29361d480969497 0xd12527c31d0675 0x28c44b24a518616 0xfcc1fa845e94a7)))))) (q (q (q (q (q (w 0x1d5252bc01b14ab 0x99252cc3b10e0a 0x1c841bb4a5b84a6 0x297e515826e94bb) (w 0x2986129832706bd 0x240a531c4170c41 0x68c1ef4a659446 0x8d41374a6787ce)) (q (w 0x1bac1bb4a6985ea 0x1462536c35d14d7 0xdf2537c4330e0e 0x19944544a718e4e) (w 0x14a4529895a94e7 0x1af43aa4a538a62 0x29de38d872e94eb 0x1cba53cc25b04d5))) (q (q (w 0xd7253dc49b0932 0x9ba53ec7050786 0x1b6a53fc23505f2 0x1cba540c2f90d3e) (w 0x2a163428a838ac2 0xcea543c6970c3d 0x1a9430f42318462 0x2a2e2fe861c9513)) (q (w 0x25a546c22f04d5 0x8e41374a8f85ae 0xbc41364a9185f2 0x2a5612b80969527) (w 0x9ba54bc3a506b9 0x25a54cc26d040e 0x17ba54dc3b3076a 0x79454ec4c90a62)))) (q (q (q (w 0x1c7c23e41e58b16 0x9ea550c71d153f 0x9ee15082a90cd6 0xaa612b83b706b1) (w 0x25a335c3bb06b9 0x68c5474aa385d6 0x2a3e0cf837706f6 0x2932552c5a10e8d)) (q (w 0x14bc5294a4d874e 0x57c1dc8a6c94a7 0x1c9c4c04aa7864a 0x9fc1bd4aa98e42) (w 0x2ab637a85169557 0x2abe2dc87030ead 0x2ac61de83bf012d 0xdd2559c23513d5))) (q (q (w 0x1f542344ab5876e 0x2ae6219851c956f 0x187255dc70b06b9 0xb6c1364abd882e) (w 0x2ad613e8ab4957f 0x2b060af83b906ed 0x145a561cab5012e 0x1ab43a14ac589a6)) (q (w 0x2b261cb8346958f 0x2b2e36082f10db1 0xda2566c6e10e8d 0x1b9c27b4acf8e2a) (w 0x29c2234ad18666 0x13542864ad38896 0x6ac2ad85c495ab 0x19a4336861095af))))) (q (q (q (q (w 0x29405183d895b3 0x1a3c34e8a9e95b7 0x10d254fc7370e66 0x1d8a56ec4390cba) (w 0x17cc3094adf9026 0x1d843e9846895c3 0x2f416980968ec3 0x28fe1838a3e8fa7)) (q (w 0x29d2571c6650db5 0x96c31f4a758e36 0x106422f4ae58d7a 0x17fc30e405580aa) (w 0x25a574c68d15cf 0x8bc30f4aeb85e2 0x2bbe272850495db 0x144a578c1b307a9))) (q (q (w 0x1b42579c5b309d2 0x2bde35d8af58d1e 0x2be611f841f0c41 0x17f420b86550c41) (w 0x2bf620e850495f7 0x69457fc0bd012d 0x2c0e11f826a9603 0x1f0e3c388090f85)) (q (w 0x5b2582c0850746 0xdda583c0d30aae 0x2a82584c325074a 0x2c2e54f87310932) (w 0xdcc39581a702d9 0x195c1334b0d86ea 0x10cc32a8642961f 0x2662588c5fd0e0e)))) (q (q (q (w 0x2c4e39b87310e3a 0x27a258ac12706bd 0xc421049e983ba 0x9ac30f86210936) (w 0x2bb258bcaf9047e 0x4da576c5fd0cae 0x106c3104b19820e 0x17fc4cc872e9637)) (q (w 0x83c14649998de6 0x1e415c428d85aa 0x11a43b587d8963b 0x1f66129835a8ed7) (w 0xd7258fc3030db5 0x27344784b21824e 0x22ec390871b1647 0x195c30f4b258e36))) (q (q (w 0x1bcc331861e964f 0x2cae1bf835a9653 0x28c2596c40109f5 0x16642e94b2f8802) (w 0x185437184f69663 0x2cd62b58b2c9667 0x4da59bc1cf026d 0x49c28c4b398b9a)) (q (w 0x2cf62f986109677 0xf5259fc4d509e5 0x1f5c2344b418382 0x2c9437b833a8faf) (w 0x2d16095835e9687 0x10045a182171665 0x8f44fd4b478ca2 0x25ec3518b250de6))))))) (q (q (q (q (q (q (w 0x24b44ab8aa1168e 0x8f419d49fb8e36 0x2d2626a84f4968f 0x1b0c04b84c30db1) (w 0x96c1318261075e 0x1bac525835f06ba 0x24fc4ab8aa10e3a 0xcec4c980d113f6)) (q (w 0x1bdc38d892d1072 0xb6c1e544c3964a 0x9841f383df0346 0x11c0d9813c9697) (w 0x21745a5826d07ce 0x130c49688391306 0x1c8459286f70676 0x24fc33283030e36))) (q (q (w 0x2a02261c71b13f6 0x24b44ab8aa10982 0x1c6c4fd893f0cca 0xf6c14e817a9697) (w 0x39443f81c10ad6 0x2d0c4c98b1312ea 0x20e437b898310ba 0x255c550869d164a)) (q (w 0x24245a5889d125a 0xf6a4c9c71b0986 0x96c1ad4b438392 0x2d2e1bf838111ae) (w 0x2b840e783d512fe 0x2c4c4c9885d12ea 0x1bdc375869d1306 0x2a8439088f11072)))) (q (q (q (w 0x2424592892d12ae 0x2d2a4c9c71b0986 0x21725a5c6f70dd6 0x1bdc1ea81cf1306) (w 0x24244968b251072 0x25d24c1c71b0986 0x1a745a589831626 0x23c44c9864b12fe)) (q (w 0x24b44ab8aa10e42 0x130e38d84c31212 0x130c4c1c2170675 0x2ca2261cb250dee) (w 0x25ea4c9c6a3047a 0x27ec49f89930986 0x24b44ab8aa1164a 0x124428244c38e36))) (q (q (w 0x288a4c9c6f50bde 0x8844dd49fb8442 0x2c4e2f9862e9543 0x130c4b189b5153d) (w 0x1c6c4ab871d125a 0x1e0e3c18084936b 0x25a54fc1c30bb1 0x18ca176c2fb05da)) (q (w 0x4441a342fb8856 0x282e1298a0a964b 0xcd4594c6e709e9 0x2d362008b3c9697) (w 0x2d3e0868109137d 0x26925a8c6df09e9 0x117a5a9c5f90bf6 0x1bc419d4b5580be))))) (q (q (q (q (w 0x2d6620084f696af 0xf525adc6eb06b5 0x19f436a4b5d8702 0xd7416d8a4496bf) (w 0x15ec2af4a4586be 0x2d8e377850496c3 0x1cd25b2c30b0691 0x11c09e4b678d0a)) (q (w 0x1f763ee846896d3 0x1ea5b5cb290665 0x5240304b6d8942 0xf7a0a4c0b7005a) (w 0x13a42e242f585ea 0x1cba5b7c5190a36 0x2dce3758b718d3a 0x2dd638086bd0c79))) (q (q (w 0x4e23bbc80f0eed 0x41c2874b778212 0x2dee02f826c96f3 0xd125bec2bd0689) (w 0x203c3e44b7f86fe 0x20443af80068f93 0x136c2cd850a9703 0x2e161a9826c9707)) (q (w 0xc145c3c05d04d9 0x2e2e13f82149713 0x2e36115827f0561 0xa225c7c23f0c3d) (w 0x1c2c37f4b918cfa 0x17f42ff86c29727 0x41c2cc8516972b 0x207e40f8096972f)))) (q (q (q (w 0x2dd25ccc30307c9 0x124c36d4b9b8bfa 0x2c0e02b8b02973b 0x143a5cfc65f0c39) (w 0x12b436c4ba189aa 0x17fc30f4ba38966 0x2e9e3308ba58d1a 0x1d663ad86eb0eb1)) (q (w 0x143a3adc0590185 0xf9a5d4c4d50856 0x49c0a74bab8602 0x2ebe5a488fe975b) (w 0x2ec61e083c3012d 0x2ece1f983f508b1 0x2ed61d783ad012d 0x2ede24c849308b1))) (q (q (w 0x2ee62a985510a25 0x1b6c24f867508f9 0x95c1ad4bbb8db2 0xd6c0918a94977b) (w 0x91c5bf4a9586ba 0x1494556875696ff 0x1182556c7030b72 0x1740614bbf808e)) (q (w 0x165e0b785969783 0x2f0e32c86bd0db1 0x237646e89ef10c9 0x9ba213c3f3084d) (w 0x2ecc5dd49ef846e 0x277e26689de9767 0x23a447885a111cd 0x15542ab83769777)))))) (q (q (q (q (q (w 0xde437b8372978b 0xde6404878686e7 0x146a3c3c7c30109 0x146a3e1c7070866) (w 0xf2a28ac5150dde 0x1b4a28dc08b0112 0x8e43124bc78d56 0x1c1c4fc4bc98d36)) (q (w 0x1e04408879a9797 0x20bc2cc8514979b 0x174421e850a979f 0x2f365e6808497a3) (w 0x2f4e2d585a71419 0xd625eac69b0c49 0x1b5a5ebc0410086 0x1d525ecc493093e))) (q (q (w 0xa041ba4bdb8d76 0x207a5eec3250e52 0xc945eb481f91c6 0x14525ebc81f012e) (w 0x743b34bdf824e 0x20e4382836297c3 0xad25f1c0410086 0x1d5a5f2c49f0942)) (q (w 0x1d5a5f3c5550aa2 0x4b41ae4be98dee 0x15845b54beb8e16 0x1284019807e97db) (w 0x20243cf4bef8eb6 0x204c402479f8f76 0x1eee23486b50faa 0x56400387650f2d)))) (q (q (q (w 0x1f5602d89de8ecb 0xdd24efc72906e9 0xbfc5514bf184fe 0x132429285e69547) (w 0x1e825fac5b917e7 0x1c114875f1022 0x2fde4e688d88ebf 0x184a5fcc12b06b9)) (q (w 0x180410a4bfb8dca 0x291e05e8a4697fb 0x18c25ffc5990eb9 0x1441324c018d56) (w 0x1d8e3b180069807 0x1e321d0c7870741 0x2123c3c00715be 0x2b7e3c8837986f2))) (q (q (w 0x14325aac43316a9 0x18f2602c4d50222 0x237a603c7070866 0x18c2604c8ed0c9e) (w 0x1044fb4c0b8be6 0x2b5e2588ad693ef 0x522583c17f160d 0xb645c84149807e)) (q (w 0x10de1fa84369723 0x10d2361c4b30d85 0xfd421c443587ea 0x171e25885c68873) (w 0x17222e1c4b10b85 0xfe430445c98962 0x8361fc820c8c13 0x108a212c3f30849))))) (q (q (q (q (w 0xfdc277442387e6 0x171625885c489df 0x276a12fc04304bd 0x10409749db85aa) (w 0x4c60208130825f 0x182268c4ad09a1 0xfcc2104061807e 0x8c619082308843)) (q (w 0x1f4a580c4b11601 0x12cc5ca47d38966 0x12fe25284be972b 0x16ba206c3eb0819) (w 0x12a42d645af8952 0x16c625485b08b5b 0x103a35ac4ab0d69 0x129425e440f87d6))) (q (q (w 0x1ade25586b6897b 0x2852270c3ef09c1 0x19845484a1580be 0x2b261898ac89523) (w 0x2ad2154c3250551 0xfd456e4ab5864a 0x30363258ae095bb 0x2d8202ac52f00a9)) (q (w 0x238c46e4b6189ca 0x2e263328b8891bb 0x2662536c32514d9 0x16044c9499987f2) (w 0x28ce52a8a329327 0x2a3a50fc3f9143d 0xfcc5854a558126 0x2c2e1f88b52951f)))) (q (q (q (w 0x2b0a3ddc4ab0f75 0x3c58b4ac3864a 0x2d4e5d18bb2962f 0x1a3b4c769000d) (w 0x1e1404240078eda 0x1e063c080848edb 0x11a2042c7890109 0x1f9c27044698fb6)) (q (w 0x1e263f584e08f0b 0x13823edc7e509c1 0x20443fa44e18fd2 0x1f9e40888028fcb) (w 0x1df23c0c8110f01 0x204c3f7477d9026 0x1d8e40987628fd3 0x1f3a3f5c813156d))) (q (q (w 0x203c3c747cf901e 0x1e8e40787a28f1f 0x1f6a3d5c80f0f55 0x20243b447db901e) (w 0x1e3fe80068ed3 0x11a2042c7fd0109 0x1ff427044698ffa 0x1de63e2877889c3)) (q (w 0x1e9a3c9c7c50f25 0x1f143d847a78f8a 0x1efe3e287be8f63 0x6a1fcc3f90035) (w 0x11b400d43f387e6 0xfde1fb801a88db 0x6a1f4c3e90035 0x11dc00d43f587ea)))))))) (q (q (q (q (q (q (q (w 0x1f16487801a88ef 0x6a3f7c9110035 0x222c00d47f5921a 0x200e496801a8ffb) (w 0x6a404c9210035 0x249400d480f90d6 0x204e48c801a9023 0x6a435c8a70035)) (q (w 0x230c00d488b91ea 0x2126424801a914f 0x6a461c9290035 0x5c23e401b923a) (w 0x3e007847c802f 0x11f200cc01908f9 0xfb4216447d904a 0x10be1f6842e885b))) (q (q (w 0x10b2218c3ed0861 0x129c217442d894e 0x10c62538430885f 0x10da3f7c82b0fdd) (w 0x12bc21a4437895e 0x10e62578438886b 0xfa2412c04313b5 0x1141fa43e99046)) (q (w 0x1f1641487c487eb 0x2b7223ec82b08f9 0x1c7c5b0482b895e 0x1fd641387f491eb) (w 0x200a3fec8190ff9 0x20cc40448039072 0x203e40b880e9013 0x204a408c8351021)))) (q (q (q (w 0x20b448a4813905e 0x20b640d886a902f 0x229a435c8211115 0x2054424488b903a) (w 0x229e41b88c29093 0x295200dc8310035 0x5c43548c3811a 0x243e00b8816921b)) (q (w 0x1912488c16908ed 0xd1a320c6410dda 0xcac1bd49158616 0x1dbc2fb86e89233) (w 0x16843ee876b0f0a 0x1bc4535491d8b3a 0x24962fa86e89243 0xdda494c7271471))) (q (q (w 0x1d9a496c72b1222 0x30a4edc30f0622 0x11da51cc05b099a 0x29c252ac32d0656) (w 0x1bfa535c3250776 0x1c1c21b4a718bfe 0x157a55bc5150a2e 0x277c00c4add8e56)) (q (w 0xbdc1324b6184fe 0x48c1db809700b2 0x854376835f06b6 0xc9413f822b04a6) (w 0xfa43e289be9767 0x304626785ee981f 0x304e48d8947137d 0x188430f849b0841))))) (q (q (q (q (w 0x129c3c58430982b 0x305e20184fa8f17 0xdfc60cc5990ead 0x16642ea4c1b980a) (w 0x307e13b87ba983b 0x2b12487c019121d 0x5c4074ac58b32 0x5c50d4c218032)) (q (w 0x1c7c3538c238032 0x309639987370e3a 0x309e00c80171091 0x1ff2614c6f90a25) (w 0x3a615c0170032 0x1cdc38e871f0d4e 0x1ed413c4c2d8e66 0x41c5644279800e))) (q (q (w 0x30966168c248f6b 0x1ad2617c321114d 0x3092618c0851016 0x644864c2591c6) (w 0x1a9c34a88fb185a 0x2436399871f0e6e 0x6400b800f10d5 0x5c007882c985b)) (q (w 0x1a7438f8c338032 0x22b439b87330d1e 0x30de26c84f4986b 0x30aa61cc0171011) (w 0x223c34e8c2b801e 0x136408480ce9877 0x9d42fd8204819f 0x16742d28a0c987b)))) (q (q (q (w 0x310634f8736987f 0x2cca611c00f1845 0x17cc3194c438802 0x1db43e7842e988b) (w 0x12ec25b8c3e988f 0x158c2b487dc9893 0x31361218b1a9897 0x13d2627c7151549)) (q (w 0x17142894c518ad6 0x5c4454c53825a 0x31564648019001e 0x315e0e781c110ed) (w 0x30ca62cc0d10261 0xe1c5524c33915a 0x1a4c6194c5b8e2a 0xe443b64c5d8d46))) (q (q (w 0x169408e4c5f871e 0x314e629851898c3 0x3142610c00f1841 0x23ec6164c6389aa) (w 0x31966318968985b 0xebc1764c6792e2 0xdba634c3e707c2 0xe1c5a0436f82aa)) (q (w 0x243e007890e98d7 0x31b620986550c39 0x1d1a5cfc413173d 0x158c27a4c6f8736) (w 0x69c0c34c7189ae 0x31d6006810298e7 0x1d1a63bc3af147d 0x1aac31f4c79870e)))))) (q (q (q (q (q (w 0x1c542d28c6e98f7 0xfbc1f886e898df 0x12ac254874298fb 0x3206063876498ff) (w 0x320e0c6818f0e8d 0x13d427b8487081d 0x1e0c3e3876309b2 0x152c6404c858f02)) (q (w 0x1e1e3c3811c9903 0x472643c4d509b2 0x14fc27a4c898b42 0x66409b4c8b89ae) (w 0x1a9439a4c8d8372 0x6e41c283d4991f 0xfbc1f584f69923 0x325664585ac9927))) (q (q (w 0x55c2b38c8b0a9d 0x1d8c3d4454f89ae 0x13d42438570992f 0x1fec2d684d51462) (w 0x322c3c083790fda 0x1dac3f985708fdb 0x13d424384f69933 0x129425485d69937)) (q (w 0xfdc1fc86fe993b 0x120c24084fa993f 0x31f418988c09943 0x329616087449947) (w 0x329e07280f71091 0x309a64ccc9b1931 0x309e427871d0e3e 0x286a654c197026d)))) (q (q (q (w 0x32b60728cab81ee 0x32be1cf839d0f05 0xd72658c1cf07b5 0x24344434cb3820e) (w 0x1c7438f8c32921b 0x32de34b8878996b 0x22d265cc697112d 0x3c61c4cbb8d2e)) (q (w 0x30e64a5869d0032 0x30b265ec4c50bd5 0x1a5c61c4cbf8d3a 0x330638e871f1873) (w 0x330e38e871f1859 0x309a662c6970e5d 0x1c7c38e884f001e 0x243e4a1890e909f))) (q (q (w 0x229a4a1c5990e8d 0x254c00c800f002e 0x331e1ca8346984f 0x1f72664c31306d5) (w 0x1b7c38b87191936 0xa84246806a9997 0x18041fc448d8546 0x333e0e5876c999b)) (q (w 0x31de1f38c7707c1 0x1bfa55cc7071571 0xfac2794cd189d2 0xc8c4454cd387de) (w 0x129425485d099ab 0x39407b801a99af 0x1ac43a24cd990ee 0x336e23488008d63))))) (q (q (q (q (w 0xcea66ec3970e89 0xc846554cdf8482 0x18fa655c33b0646 0x1964384860504ba) (w 0x1aec391875299c3 0x3396371863299c7 0x331e189810d198d 0x1ba2673c5f50c21)) (q (w 0x33ae18d8ce989b2 0x33b607b80e5102d 0x33be0c581990ba9 0x2042678c4d909ed) (w 0x17ba679c87b01ca 0x24fc4b684c90a4a 0xc8c37f4cf592ea 0xe4c3b644ed89da))) (q (q (w 0x19b43744395872a 0x21ec07b8cf28cdb 0x217c07287fc99e7 0x184437184f299ef) (w 0x33ee17e83e699f3 0x13ec63883fd1419 0x33fe2d0874299fb 0x1d1a680c6ab0c5d)) (q (w 0x1c145ed4d03871a 0x1d8a5edc7290776 0x26fa682c315062e 0x1db24dfc10f0216) (w 0xfca683c7d70b52 0x852684c3270652 0x13744d24d0b850e 0xc741af4d0d89b6)))) (q (q (q (w 0x344637087449a1f 0x1414211c03b0845 0x345626484629a27 0x175268bc1a1025d) (w 0x1f5a68cc137172e 0x34762168d1b8f9e 0x40254bc325152d 0xe341a34d1f8072)) (q (w 0x1c544774d218616 0x2bae1828aea9a47 0xdda692c20f0511 0x2fc2693c32d02c2) (w 0x89419a4bf18656 0x349616a8d249a53 0x34ae16d82dd0ea9 0xe2c696c1bd07a9))) (q (q (w 0x2a1e3308a869a5f 0x3312698c58d1845 0x166455b4d33936a 0x17f43214ab7820e) (w 0x340668087529a6b 0x1cc454786f30c39 0x70c09b4d378d2e 0x238c2bd8d309a73)) (q (w 0x282e1908a0a9a63 0x1cc439b871d1a61 0x34f638f87329a77 0x34ec61286951a61) (w 0x3a407e8a1a9a7f 0x350e38e87309a83 0x1cc26a2c1e71755 0x34f46114d478dea))))))) (q (q (q (q (q (q (w 0x34ec347869d1a62 0x16842e84d3191c6 0x309661288849a77 0x1c7c6a4c57b0e65) (w 0x3536215862e9a97 0x353e28686df1549 0x1b6c36882d31729 0x1b4416986c29aa3)) (q (w 0x1b9c28642d38db6 0x18ba6a9c111164a 0xb8c1324d558dc6 0x14526acc0471aaf) (w 0x1c4c5064d5b820e 0x357e27185049abb 0x142a6b0cacd0689 0x1c446ae4d6389aa))) (q (q (w 0x1e043bd806a9abb 0x1bf40d88bea8ef7 0x2dbe28a851916de 0x144c0d780d1025d) (w 0x1bcc30f4d658a32 0x2fa41ae4d678e6a 0x41c0d9814e97d3 0x35ae3c781189ad3)) (q (w 0x9aa6b6c2470c69 0x28326b7c02d0072 0x35ce1c78d718722 0x2fa26bac2470c6d) (w 0xcc25f4c1a1034a 0x276c1994d7797f6 0x34026bdc76d1af3 0x166c5064d018b32)))) (q (q (q (w 0x7441ed459b8b46 0xe240e88a0c9afb 0x35fe1e983db1a5e 0x286a6c0c6e70a1d) (w 0x1d5a6c1c3210646 0x1bd4275812f035a 0x36162dc85130a2a 0x16ba6c3c1af025d)) (q (w 0x10ac2884d898fee 0x32ac1168cac9b17 0x32b622186109957 0x36363eb81fb0ecd) (w 0x11726c7c1fb0661 0x19945a94d9180ba 0x365633286d89b27 0x175a6cbcce50a15))) (q (q (w 0x1d526ccc0a70146 0x1af438087530362 0x36762dc87529b37 0x1f4a5cdc6531735) (w 0x1c141f083df17d2 0x164c61147d38762 0x367e0f183e697d3 0x2f1e3398665178d)) (q (w 0x25a6d0c4c90db1 0xbe458e4da383ae 0x238c2bf8be8963b 0x1ae4301863e97d3) (w 0x1ae43018c069b4b 0x368e0f38da29b4f 0x2a2a6d4c59316e1 0x1c6c3994dab8ca6))))) (q (q (q (q (w 0x36be11082e89b5b 0x18526d8c21d0ecd 0x35e26d9c3310dca 0x1b941994d79844a) (w 0x29d63808a749b6b 0x2dd26dbc05f04dd 0x10045684b758cb6 0x36ee384835a9b73)) (q (w 0x2d9c3084dbd84b6 0xb0415e863096cf 0x2b40cd876c9b7f 0x370615f85d90baa) (w 0x2c126e1c123029d 0x15ac5b54dc5814a 0x2e043e3840c9b8f 0x372e1fd8db29b93))) (q (q (w 0x1aec52c4dcd8a0a 0x37462b087369b9f 0x280a6e9c221066d 0x3756093870b0a46) (w 0x23bc6e98d3f1109 0x309269fcb6b11ca 0xcdc47785610442 0x1c443744d3f9a7e)) (q (w 0x17526ebc7d70f0a 0x27726ecc5650b3a 0x1b8c3084ddb8616 0x8846bb4ddd89ee) (w 0x144c293812e9bbf 0x204c2dc87030a3a 0x5c00c83f707ea 0x1c0c4dc4de188fa)))) (q (q (q (w 0x11dc40983f50082 0x378e1198a369373 0x3346392870319a1 0x379604980950795) (w 0x379e16b82db0429 0x37a6390872b184d 0x134c36f89430abd 0x197421986449bd7)) (q (w 0x67c57f46458e0e 0x147c2c18d1295ff 0x1b743a14ded89c6 0x37be21585a10c5e) (w 0x30821acc36106b1 0xc7c1bb436190e2 0x24fc59a896290e3 0xfd43214c2192f6))) (q (q (w 0x37c62fe823f045e 0x9aa5a2c3291689 0xfd26f9c2670172 0xc42134df5864e) (w 0x37e6016814e9bef 0xd7a6fdc2830429 0x1d5a6fec32704ba 0x38062da8dff8e4a)) (q (w 0x191a701c0490279 0x4c2702c63f08aa 0x1bcc3114e07834e 0x382634b8a8f0e62) (w 0x1b0a705c05d04dd 0x12c43a94e0d8cea 0x16943a34e0f8966 0x384e65787831c23)))))) (q (q (q (q (q (w 0xecc70ac6c10ea9 0x38661d283de9c2f 0xfca70dc2d70511 0x279270ec50501d2) (w 0x126c2134e1f8816 0x1cca711c45d1c43 0x1c844384e258ac2 0x2024072887890e3)) (q (w 0x28ee1908a3a9c4f 0x1752714c23d14c5 0x8fc1374e2b8ad6 0x1d12717c0571c5b) (w 0x381a718c38f0d66 0x8643b34e0781b2 0x38d612d835e9c67 0x38de02b841b08b9))) (q (q (w 0x143a71cc4cd08b9 0xc9c3ec4ce599ca 0xbdc02889ee8fb3 0x99c017826c9c77) (w 0x95c1e0835a9c7b 0x29ae7038a6a9c7f 0x3906020804306bd 0x1d526abc2171aad)) (q (w 0x389a721c7270776 0x1b6a713c87901ee 0xec2104e458cea 0xd7c0d6835a9c8f) (w 0x2a9436f850a9c93 0x10144d24e4b8b42 0x17cc17d4e4d87fe 0x175a727c64d05f7)))) (q (q (q (w 0x7442ec4e518976 0x4ac28e4e538976 0x9dc3394e5589d6 0x31163268c449caf) (w 0x396630282550c7d 0x188416785fd04bd 0xb46b7803b04de 0xbbc6d14e5b801a)) (q (w 0x9ba72ec3df07c2 0x39861808e5f80a2 0x1cda731c6fd0a25 0x3441fc4e658b26) (w 0xd6a733c5050076 0x39a61928257076e 0x39ae6f9806104d5 0x39b65da8beb012d))) (q (q (w 0x39be04580611481 0x99a21ac0450869 0x95c1778e6f005e 0xd4428e4a419482) (w 0x15845964e6f8dfa 0x39ce34987309ce3 0x2ed269ac6571a69 0x2b9a6a2ce5d1a8a)) (q (w 0x2c0a573c4170cc6 0x167468e4b038cc6 0x115428b4d1d8b42 0x1c2c70344558a3a) (w 0xe94192835a9cbb 0x300e1808c029ceb 0x34d273bc3011c15 0x187a73cc25b0e12))))) (q (q (q (q (w 0x35542874e7b8dda 0x24b470d837a9aab 0xcb400a800b08f6 0x824144416982d2) (w 0x5b2496c3a706f6 0xddc06184a302fa 0xf401782ab055a 0x184a0bec06f0016)) (q (w 0x200a156c5f30c9a 0x386e4ab8019002e 0x39f620282250c29 0x1cc273fc1111a71) (w 0xa041bd4e818d2a 0x3a163768c149d07 0x17cc32684010c29 0x1cc43428b4c9d0f))) (q (q (w 0x14c468a4e898dd6 0x255c0078e1a9d17 0xe0c0e8876c9c37 0xdd2746c3d307b6) (w 0x1bac3788d27131e 0x10de0228436931f 0x20aa21cc0450871 0xc7c6c1482b808a)) (q (w 0x37a63948de89b07 0x30aa611c8e31845 0x1a7c65c4c2b911e 0x329e0768ca69973) (w 0x36aa676c0fb19d9 0x19646d34dab8d2e 0x39563858e549b4f 0x230a5a2c70b1689)))) (q (q (q (w 0x1a7c61d48c38112 0x2e7e34c8b9e9877 0x342a636c5fd18d9 0x17f45934d0b8656) (w 0x2cee3858b3a964f 0x38fa6cec7031b39 0x198c7174e3f8e0a 0x38de3318e369c5f)) (q (w 0x39ba5a6c64d1699 0x1cac0b44e6f8de2 0x33e18b80ce82d3 0x2c7261ec3191879) (w 0x198c7144b1d8d42 0x37c632b8df09c53 0x2912581cb03162d 0xcac5b04a459c82))) (q (q (w 0x2d863858c52962f 0x282a629c3ef1a19 0xfac6e44a0b802a 0x372637c8e669a1b) (w 0x30fa68ec4a91a39 0x1c642a74c3f8952 0x2f4e2548bd28a9f 0x166a683c4a91a0d)) (q (w 0x12a4624459b8952 0x39361f58e4c9893 0x1fb26e0cc9d1b81 0x334c67e47ed8952) (w 0x32166498c8499fb 0x190248ec4a91239 0x308a733c4af0966 0x3a3e39387230e4a))))))))) (q (q (q (q (q (q (q (q (w 0x5a2685c6071a15 0x4c5d941698022 0x321e1f78c869767 0x3472505c0131415) (w 0x31f448e4d1d87da 0x31f62bd872e923b 0x58c56e4e91936a 0x1a4435c868295bb)) (q (w 0x1a446134e938502 0x91c63d4e958d42 0x18141158b8a98f7 0x2f340e94b8b8656) (w 0x1a643468c26979b 0x85416b83c69d2f 0x234274cce4906b6 0x47274dc97b071a))) (q (q (w 0x1cc274ec3790f22 0x1a3c62a4e9f8d1e 0x1ccc3988da90afe 0x3a8e2bf87329d43) (w 0x15fc62a871d1d41 0x3a8a732c7371cca 0x1a743478c550e3e 0x19ec4ef4e659cca)) (q (w 0x1cac0b1837693bf 0x3a8e13e82b09d43 0x3a9610b85611695 0xf9a48cc7291231) (w 0x1bcc3ab4ea78606 0xf841838a9a9d53 0x2144054eab87ce 0x1d1c16587429d5b)))) (q (q (q (w 0x33561908cd49d5f 0x1cda758c6bb0eb1 0x58c0c34eb38d1e 0x3ad62008ddc830f) (w 0x1aec36b4eb78ca2 0x3aee10f89da9d73 0x1472732ce6511a9 0x12543694ebd886e)) (q (w 0x34743174ebf8db2 0x3b0e26984f49d83 0x162c762c4c30e65 0x3b261d383729d8f) (w 0x58c3958a551555 0x1a9438f87349557 0x15ec2c68c549d97 0x3b3e1cb83449d9b))) (q (q (w 0x3b46398849f0e65 0x3b4e35386950031 0x379c16f82af0d05 0x1ca40d48ac30792) (w 0x293455886071232 0xcac03c80730032 0x9fc009800d1556 0xf261858b24855f)) (q (w 0x184a48cc7211411 0x9545c54de7842e 0x1e41578b169717 0xabe009800d1556) (w 0x9fc157822b056d 0x9fc7698e9484ff 0x9fe009800d1556 0xd12157cb970e8d))))) (q (q (q (q (w 0x9741ad42b78dca 0x1e740e94aab8e12 0x392473480968f3b 0x164c2bf8018962f) (w 0x3b3e1898ece972f 0x2e8a733c65b1ccd 0x22b276ac6610606 0x303276bc2210676)) (q (w 0x8843094ed98442 0x379e6f3833a9db7 0x192c76d88ad063e 0x3b644564edd8be6) (w 0x3b763428edc9dbf 0x3792770c5f31db5 0x379c378831d1c1e 0x17cc77088ad07be))) (q (q (w 0x1fbe06887ee9bcf 0xcec6f2823b06be 0x22b26f2ca3b07be 0x1bac38d8de51db6) (w 0x19242f98de70dee 0x12b42598a130606 0x3796733894f0d0a 0xda41e982911819)) (q (w 0xf143ac89570e2a 0x12cc19e83130702 0x23ec04a80930962 0x1c147074edb91c6) (w 0x3b8e10b8c0c9dc3 0x1bc460682171dad 0xd7c01c87ee9daf 0x1fbe18e8a3b0676)))) (q (q (q (w 0x3b7a707c71b1c1d 0x253c3428ed70fde 0x3b6c46447ef9cce 0x30e476e8de50fde) (w 0x253c342847308ea 0xb9c3c147ef9cce 0x274a6f2c7eb05ca 0x254a733c661047a)) (q (w 0xf4a3f7c88f0fde 0x9845ab4ed78702 0x3b961c383d29dbf 0xc74190863d04bd) (w 0x12bc04a84b30df6 0x2e8c1308edf0676 0x3b6c52788c8895f 0x196c131894f1dba))) (q (q (w 0x12be25783cd0d0a 0x2e8c46482e31409 0x30344a7865b04b6 0x3b744a74ba38442) (w 0x1d647708701078a 0x12cc4ab89b51c1e 0x24e04a80930962 0x24c2578ba31159)) (q (w 0x11d4235860b0d52 0x24e1e6888f0d0a 0x24c4a58c391d2d 0x24e3f7847308ea) (w 0x25619d86f71bcd 0x238c04a8aa11159 0x196c131894f1dba 0x3b5436c894b0c92)))))) (q (q (q (q (q (w 0x12cc04988fb0606 0x1fbc4478685095a 0x25634f8e948127 0x3612049c09308e6) (w 0x41c28e44af8e06 0x223e20086168fdf 0x27b2456cd1f149d 0xc0c36b48e38a46)) (q (w 0x24c25684b311f6 0x252e0e8877091f7 0x253e3b087b705d1 0x255a5d1cc290c8d) (w 0x12cc1bf838d0eb2 0xb9c6be44b18962 0x1cc268fcc5f1853 0x1c147074d7d8e42))) (q (q (w 0x379e0568a0c9b0b 0x2702707c38d1381 0x12c41e94e958702 0x12cc36b82e31192) (w 0x1cda258c4ad0126 0x35f461148c98b16 0x12c46c289571dca 0xb8c239847508d6)) (q (w 0x12b404984b30dae 0x2c82049c8fb12a6 0x47c1af446b8e16 0x11d611e8a8688e7) (w 0x2802256c1070a21 0x1c8439a44b18b42 0x23ee2d08ad48967 0x254e1ad8e5d06b1)))) (q (q (q (w 0x142a496c92d06ed 0x1e9411349578856 0x41c1ac47a5800e 0xc945904d85848e) (w 0xfec22e4b218e16 0x3b5618e8b469cbb 0x2d8402085511b91 0x10cc2908a6f13da)) (q (w 0xd7a5b0c6050df2 0x3b760838edb864a 0xd8276fc38707a9 0x3b862c8857b0b1a) (w 0x21f42c7857d184d 0x120c2eb457d92c2 0x1a6c44d44838baa 0x106c1f9458f9972))) (q (q (w 0x3b9e0838a969dcb 0x261256ec4e915b9 0x1ca47494ee98a42 0x3041364e938c06) (w 0x2c0c73540bb8176 0x108a775c5fd1be2 0x1412776c50514f6 0x195c7754eef8076)) (q (w 0x2c3e6f88b0e9dd7 0x5c007847d193d 0x2652778c093178a 0x24c04b49958126) (w 0x29360498a4c812f 0x275a561c0931585 0x24c4f449d78126 0x2666049899893d3))))) (q (q (q (q (w 0x28fa547c093151d 0x24c5224a3f8126 0x2a8e0498aa2948b 0x2a525ebc09317ad) (w 0x24c54d4a958126 0x2ac60498ab09537 0x291a5d8c0931761 0x24c5da4a478126)) (q (w 0x660498018976b 0xbb25d9c0931765 0x24c00b42ed8126 0x3e049800e802f) (w 0x31da634c09318d1 0x24c5754c778126 0x34de0498d3695d7 0x2dba6d1c0931b45))) (q (q (w 0x24c6a24b6f8126 0x39b60498e6c9a8b 0x38226f0c0931bc1 0x24c57f4e098126) (w 0x9fe049827e95ff 0x3b4a755c0931d55 0x24c58b4ed38126 0x24e0498b96962f)) (q (w 0x35ea5cbc4e31dd1 0x361c2894ee9843e 0x3bce3ff85b09b0f 0x4ea77ac3f30a09) (w 0x16346164ef7839e 0x3bee3918c269df3 0x3bf6123837f06b1 0x1d4a77fc2bf1af5)))) (q (q (q (w 0x15fc4874f018aa2 0x256c2c588729e07 0x3c1e4da8a089e0b 0x3c26020804306b1) (w 0x25a3e9c7d314b1 0x1d542e08f0b8d82 0x14622e0cbb10eae 0x32fa786c041008a)) (q (w 0xc9437f4cbf8d1e 0x3c4600c87f49e1f 0x19aa787c7271e1d 0x1af46ce466b864a) (w 0x3c5620c83f29e27 0x200a78bc6010dfd 0x1a8c53b4f199dde 0x204278ec58d1e37))) (q (q (w 0x3c7e00b8019001e 0x3c8600b801907e5 0x107c20e8f2388fa 0x3c9625e85d0883f) (w 0x5c00780190035 0x5c00c88129e4f 0x161c78d4f29801e 0x3cae29285ec9e37)) (q (w 0x157a4c9c51f1325 0xca46fa4f2d89d2 0x3cbe27586fe9beb 0x1634798c57b1c35) (w 0x28be5b08a2e9e67 0x18825b0c6511885 0x95c04b4f35883e 0x13c4770857c9e6f))))))) (q (q (q (q (q (q (w 0x96c6fa8d348afb 0xeec19283629e73 0x3cf62c68f269e77 0x17f457c8f390dfd) (w 0x38f46fa4f3f8cae 0x3d0637d825b0c86 0x3d0e17b86a71365 0x3d162bf859318a9)) (q (w 0x1f4a732ce6510c5 0x1af43204f478e36 0x20ac31f4f498cb6 0x1c6c3a9463f8c8e) (w 0x36863328da09057 0x21aa7a5c5b31c35 0xe41324f4d81be 0x3d3e0298df9148e))) (q (q (w 0x35ba7a8c6571605 0x16c04b4f5384b6 0x3d562cc875880b7 0x7da7abc37f0d56) (w 0x94c54641f78116 0x39045d88a94951b 0x25c5d88bea9eb3 0x3d7612e86429eb7)) (q (w 0x1b4a7afc6a50c45 0x3d8e3688f618182 0xbfc3eac1e10fa9 0x3d9e57589909ecb) (w 0x1bd41ae874d0a2d 0x3c6f0474d8dee 0x5c00c88089bc3 0x78404b4f69801e)))) (q (q (q (w 0x24e46d8876c9ed7 0x2122497c90b125e 0x8e45444f6d802e 0x3dbe1bf83d49513) (w 0x13427b8c1b10789 0x16fc3a94f738182 0x196c4ce4f758e4a 0x7b40ed8096933b)) (q (w 0x147438f85c49eef 0x3dee3938d269ef3 0x3df639285bf0eb9 0x2f0a7bfc3070db5) (w 0x96c1ac4bc3899a 0x34d46fa835e9f03 0x3db27c1c25b1ea6 0x18827b6c00f0032))) (q (q (w 0x16347b64f858076 0x96c7a88f389f0f 0x3cc1fa4f398df6 0x22527c4cdd51ea3) (w 0x196c7a94f8b8442 0x327a7c7c86b1f1b 0x11727c8c0e901fa 0x3d72017c02f007a)) (q (w 0x8b474c4f5d8c0a 0x3a6612d831d0c0a 0x3e4e06f80eb102d 0x3e5606f80eb1025) (w 0x3e5e06f80eb114d 0x12c64b384b110f1 0x3e6672481471ecd 0x196c32186fb06be))))) (q (q (q (q (w 0x21f27cdc25b0e12 0xf45934f9d9402 0x3e7e6d586970842 0x13ca7d0c1bd0ba9) (w 0x1c246fe4fa38806 0x3e964e68a1a9bfb 0x1a7c39a4fa7905a 0x25ac62d88ee9f53)) (q (w 0x3eb624c8f9e9f57 0x21927d7c3871381 0x21f27d8c87518b6 0xc4408c4fb39b8e) (w 0x10bc2408d1a9f6b 0x2cfc2e887110e26 0x346e2d08aa51c96 0x3ede1f68e4b122d))) (q (q (w 0x2b0c00880091025 0x3d96390827f1eca 0x358a623c4a7188d 0x3241994fb98b42) (w 0xe446964fbb8232 0xf4c0548bcc9f7b 0x3f0618883329f7f 0x3f0e0db81c50ed9)) (q (w 0x3d020e3c1c71ca1 0xdfc1e982e30cb6 0x1c240938f8106be 0xc245954e5184b6) (w 0x85c171833107a6 0x17c32e8a7904da 0x3e627e2c25b0e12 0x96c1928edb1c82)))) (q (q (q (w 0x27344734fc78e12 0xd6c37d863e9f93 0x2a943a1837f0d56 0x3f2e2d0825b0e12) (w 0x3f2c7e6c6e10665 0x39447e38fc91f9f 0x41c76d88a09fa3 0x22bc2d08ad518b6)) (q (w 0x37f47c6882c9fa7 0x3e3612d8127168a 0x23aa7eac0eb1059 0x20e47cd4fd79a7e) (w 0x39447e284351fa2 0x3f4662d88b09ca3 0x22ec7e388a11f1a 0x10d47cd4e519ca2))) (q (q (w 0x3e6e4e688e89f1b 0x3f147c681271db6 0x1c2472888b31062 0x37f47c74e5184b6) (w 0x3e3612d8127168a 0x3f1c46c87151f95 0x24044848f8d11fe 0x3b7446c4e519ca2)) (q (w 0x3f2c36f87150a1a 0x23fc2d0825b0e12 0x3e360788c9e9dbb 0x39047c7c72101c2) (w 0x27044074fc7863a 0x3f6e07080f11fb3 0x3f761ea81c910f9 0x3f7e4b588fb12c1)))))) (q (q (q (q (q (w 0x3f8607080f110d5 0xfe47f1c2df0c7d 0x96c7cc8d0e9fcb 0x1c24728831d1c82) (w 0x20b46e388169ca3 0x1a746194f99901e 0x16e01f805a9fcf 0xedc1ac82d506e9)) (q (w 0x1acc0e883789fd3 0x3fae7de874907aa 0x3faa7f6c2e707b5 0x3eec3c8878f1a3e) (w 0x326c6ae4d1f9f7a 0xa1c6d480189fd7 0x1c841bb837502c6 0x3fc668f8ad49fdf))) (q (q (w 0x25627f9c6eb1f51 0x3fd645888751b8e 0x371c43d8d1f10bd 0x3fe6215886c9fef) (w 0x164c70d4ffb90f6 0x3ffe47d88929ffb 0x3572800c7910231 0x1d240de84b70d66)) (q (w 0x394c2ea85d10e8e 0x40166ae86e8a007 0xfbc48b85a10a15 0x35ac62f500787da) (w 0x343c1038fc69ad7 0x3f1e18e833b0286 0x3ee2804c5cd07a9 0x1c5463c500b8856)))) (q (q (q (w 0x184a806c8ed18f3 0xee42e242938526 0xfdc23b8fa70a3a 0x39041ae835f04a6) (w 0xc947d3500f8e16 0x37c075900f064e 0x14cc0938437201f 0x371c43d501189e2)) (q (w 0x371c4365013916e 0x1ab461f50159152 0x147280bc7451c62 0x250e26986df1286) (w 0x219480cc7211989 0x10044308879139a 0x13d427b85610ad6 0x405621b90151286))) (q (q (w 0x49c385835d06fe 0x13c472890110a66 0x22846e38864a037 0x406c1929015070e) (w 0x49c3858e512022 0x327a808c4f10a66 0x37c0758fa70e42 0x1acc4a750159c82)) (q (w 0x120c68f87110e26 0x14343a3874907b2 0x1684430886910de 0xfec3328e38929f) (w 0x3ec41dc80971462 0x40547fa85a11402 0xd741af825305b6 0x10e402f84f11c82))))) (q (q (q (q (w 0x3cdc1ac4e398a52 0x3ac7d34f379e12 0x405619283270652 0x3fd42d08a011f61) (w 0x394471c8325202a 0x38e6808852909e2 0x3fcc2868d1f0ff9 0x168426a85d50ac2)) (q (w 0x4c4148813105a 0xaa404b80110012 0x19941355015867a 0x2b3419a82172037) (w 0x407e5c48096a03b 0x407441690218026 0x34940bf8ff2a03b 0x94c23c837506ee))) (q (q (w 0x1bac378804306aa 0x1684810881282ff 0xaa4553817f203a 0x3ac06f8e390a52) (w 0x2a621aad01100be 0xd543328fa71342 0x404402f80df01d6 0x349c075817e86ab)) (q (w 0x3fca0bfc3590dd6 0x143468f8885135a 0x239c4708bbb09aa 0xe1c0bf88ed1142) (w 0xcf4099835506fe 0x38e480885291ca2 0x253c05683d882ff 0x16842ea85d70ad6)))) (q (q (q (w 0x1acc7f5435589aa 0x21a443787470e92 0xd540de81d10392 0x3fca1aac4d50b42) (w 0x14342ea8ff70ac2 0x13542d08dc710de 0x253c7158860929f 0x253e2788ff50b42)) (q (w 0x1e3c18881190a19 0x21844378c5f0666 0xe444a781d10392 0x404c2d084d506aa) (w 0xcf4099817f1fea 0x404429484f11ca2 0xd4409417f9c72 0x2bac51c8a9904de))) (q (q (w 0x2b541aac05f0cca 0x39a463c88e690df 0x21be437809715aa 0x16847348355012d) (w 0x21bc2d088b11f92 0x21be47d896886ab 0x23ba0bfc14302fd 0x403c7ce4e2b870e)) (q (w 0x5fc7288437024e 0x3f7271cc4f10a66 0xd7464f837f01d6 0x395437e86f51c82) (w 0x298471c85990a3a 0x10dc299870b024e 0x38e60bf84f11ca2 0x407a7d3ca611f2d)))))))) (q (q (q (q (q (q (q (w 0x3fae1298a490772 0x7547b54ff78552 0x19944d0826ca023 0x3e5c1298a4906fe) (w 0x1994136501d80be 0x21f46e388b8a03f 0x408e0838ad4a043 0x40844b585a1203a)) (q (w 0x5fe0bf8e390a52 0x1c2c2918a611f25 0x4076215844a9c73 0x14ca7e8cfd11141) (w 0x40860bf8e3901de 0x4096472837f1641 0x21cc0e48edf07aa 0x120c6b850278a46))) (q (q (w 0x1acc7258b83038e 0x193c0e48def0d5a 0x22a443088b10856 0x1f726b8c8a51156) (w 0x1dc46ec87430d5a 0x120c64e88751aba 0x40ae5668332a053 0x91c215864f1b2d)) (q (w 0x29241ac87f51026 0x38c079902b06fe 0x408481385331ae2 0x36bc4bb4d9782fe) (w 0x85c37687bd150e 0xe3c19b835d010a 0xf6c7de83d506fe 0x246443d81c9038e)))) (q (q (q (w 0x257c49d900d064a 0x39446cb88b7129a 0x27345dd47bd82fe 0x38e429988b11232) (w 0x365e3de85a102fe 0xd641238db50c61 0x7241ea837f0e82 0x22c449a88750c9e)) (q (w 0x365c2d0902712d2 0x1ef60bf8e510f7a 0x28847c982531711 0x28326cbc2a9154e) (w 0xe3c0568d5d158e 0x175c2418fbd158f 0x7246ec83db07aa 0x316c4728d9710e6))) (q (q (w 0x257c4a089130b42 0x1ef4294852f12b2 0x239a3dec17f1ca2 0x365e36f87150a1a) (w 0xe1c46f8d8b11cd 0x365e8068d970e8e 0x2eec2d089cd1161 0xe3c8144bbb9b2e)) (q (w 0x7240e38fbd07aa 0x379a6cbc93510ea 0x1ab41ed85d70906 0x1d0c71881c90722) (w 0x136c2538ffb0e8e 0x365c28685110dbe 0x1b9c1994db5a00e 0x25a47c9c50d1bcf))))) (q (q (q (q (w 0x2f826dacdb5116e 0x94c31888130bf6 0xcdc10b8265048e 0x2ad444945fb922e) (w 0x317c04c82e717ae 0xf541bf87410bf6 0x7247e08b4305c6 0x22c449a88750c9e)) (q (w 0x36d425485a112d2 0x2eec1b287211232 0xd451c4bd78a66 0x2a641ab8817152a) (w 0x1994575826f04da 0x23943a3832506fe 0x16842868c5b0dbe 0x51c5eb852f12b2))) (q (q (w 0x49c08f8123028a 0x39443de81070082 0x38e4813414582fe 0x28e6215893c8f7b) (w 0x365c19986e70a16 0x3bc4be8d71200e 0x2f862d0896a97af 0x39443de853317ae)) (q (w 0x25823dec14502fe 0x28e42884e398a5e 0x28e65f0897d12d6 0x38e43de8107024e) (w 0x5160bf8e51028a 0x2a1a0bfc21f0ecd 0x3ac7a647bd847e 0x38e63858a6117c3)))) (q (q (q (w 0x38e47a6cc5110cd 0x14a421b870b1286 0x71c67e4e399ca2 0x1ab407588670ad6) (w 0x31bc1cc886b0e86 0xd7446c83290e2a 0x23dc71c837f1642 0x23e4385852914c2)) (q (w 0x1b5247cce51120a 0x1f5451e84cd0d2e 0x3ac5538aeb012e 0x1aac48382a90cca) (w 0x2084627874911b2 0x29245f047d580be 0x23fc29987d506fe 0x2a9e0a284f111f2))) (q (q (w 0x51455380ef11f9 0x148c47c88fc954f 0x2f8663188fe91f3 0x1b8c3a38efd0c65) (w 0x10ac67ec50b0dbe 0x23f429788f70c9e 0x219c47c88ff17c2 0x5147288905154e)) (q (w 0x2a9e56a88fe91f3 0x23f42978d8b11ed 0x41c09388ff154e 0x514728890511f2) (w 0xfdc0758f4c91f3 0x10dc28e8e5509a6 0x148c2948a6111fa 0x168447f870b024e)))))) (q (q (q (q (q (w 0x51441088f90b32 0x15ac80141459ca2 0x249c49e887d11f3 0x23e2553c7490956) (w 0x3f1c43288df11b6 0x1d2438a84ab154e 0x3f1c47648f98e8e 0x23e43a3871512fa)) (q (w 0x1c547e388e491f3 0xdfc47c874712c2 0x395407883f691f3 0x3b447c85990a3a) (w 0x2984720835d086e 0x394438585230a52 0x3d429948f9863a 0x2f860a288f9154f))) (q (q (w 0x3c44078a01102d 0x14bc0768a3b01c2 0x38407888129b17 0x362c2d08e399476) (w 0x23e60a28be111f2 0x2f86116823b1025 0x362e116823b102d 0x13d247cc14311f1)) (q (w 0x3b4433856b1286 0xd7447e843706fe 0xc7438585230a52 0x3b47a64efd9ca2) (w 0x2a9c29788fd09aa 0x23e40a28efd11fe 0x8b411d886a828b 0x5160a1814491f3)))) (q (q (q (w 0x3bf607580df0035 0x6dc6df830f1825 0xf541e983331616 0x3bf443b8fc10ace) (w 0x13d427b8c9b0806 0x25c1bf80991286 0x23a41548b210772 0x10dc49b864f139a)) (q (w 0x148c2948a6112b6 0x20c44a389710e16 0x1d8c3d4824c8807 0x1d046b683589287) (w 0x355c1e94d6d86fe 0x6c6b6833704a6 0x10ac07980e319fa 0x259449b85330c9e))) (q (q (w 0x20c47f54d57829a 0x192c3184f4d8552 0x1ea4356840f049a 0x1dbc3b187d70f96) (w 0xc3c0148e310ece 0xccc19b86e10dca 0x3bf443b8fc10ace 0x135427a8c9b1e9a)) (q (w 0x10ec2978a5312b6 0x25944e688e91aae 0x251c4b8833d0806 0x278413244039236) (w 0x18cc1238aeb0f97 0x10ac28786e70dc6 0x22cc41889370c9e 0x17cc6df4d5792ca))))) (q (q (q (q (w 0x2a47178bcd12de 0x251c1ea83d305c6 0x3fae5758e2e9f8f 0x18c418783111285) (w 0x3fac4b785f30dd2 0x3f1c1c787410e7e 0x5bc418891b003a 0x2a41728bcc8e7f)) (q (w 0xdd27e3c3d507a6 0x2bac13242098412 0x1f6437582092007 0x2ecc44a8fc706fe) (w 0x4cc39f801b04a6 0x24044188947067a 0x6a104c32502de 0x192c4b78a8d1fd6))) (q (q (w 0x82610488310c92 0xe1c76f8e311f7d 0x5bc10488e90e2a 0x82648089470266) (w 0x5741ed809f02e1 0x1d9c60987971f86 0x1b8418780291c62 0x2734199833714a6)) (q (w 0x16ac10488771f82 0x256c26a8ad50b4e 0x51c4b28d570a5e 0x41c093811f0246) (w 0x39444b888b30806 0x514480891b128e 0x826078801a813f 0x1c2c530840381c2)))) (q (q (q (w 0x8ec00d473f954e 0x94c80d4a53845a 0x3840788a530036 0x27c0a2873f00be) (w 0x12c44ae409f8286 0x68c0fb83c6828b 0x22a480588ae83ef 0x403c43f44b19162)) (q (w 0x25d409388bb1b8e 0x304e07888028e7f 0x21fc50085991caa 0x258c21b873f01da) (w 0x49c291852914c2 0x2a5239fc9750e16 0xd4c1a8802f099a 0x17c575826d04de))) (q (q (w 0xbac1e343518246 0x94c1158bb304ca 0x1994575826c9aaf 0x8ac55182649f7f) (w 0x200c7fb88f09fd7 0x50c07580df139a 0x13c46e3853310fe 0x25d4728873f1072)) (q (w 0x400a7fbc09f1212 0x18cc12389e11072 0x51c28786e70dc6 0x10ac32781070246) (w 0x25fc4b1852f127e 0x7247b78a48828f 0x3cc071887f1006 0x3fdc4b1814701de))))))) (q (q (q (q (q (q (w 0x25d4728873f12da 0x21fa0a3c09f1212 0x258c26a80ed18a2 0x51c45d8aa70a5e) (w 0x242439f896d12ea 0x23aa04fc09f1ca2 0x37d459d4147939a 0x12d42ec473f8dfa)) (q (w 0x37d605685d6954f 0x175c2418987158d 0x16841ed8fbd07aa 0x12246864ac78392) (w 0x105c32f84589ca3 0x327c10889fc9fef 0x49c2718edb1c82 0x84639083250e16))) (q (q (w 0x403e24189871419 0x3d44338c6311f9 0x264561501b81da 0x21844e68864a043) (w 0x40b61c388e4a04f 0x40be26a8bd1167d 0x10042b08cc51169 0x409a818c4f709ea)) (q (w 0x404c4af50339382 0x13be2ae84eea027 0xfd22aec1970a19 0x40de070903581e2) (w 0x1c240938b6f1bfa 0x3be62bd8ef8a073 0x1c8413f8e41193d 0x49c5b7503b864a)))) (q (q (q (w 0x40f6266846096df 0x3ee267ec4ad19f9 0x327a81fc8731ff6 0x9bc0a7823f023e) (w 0x2bac02c81e11532 0x1c847208ac1012e 0x410633083251cd2 0x316c4428d1f1775)) (q (w 0x3f242d08def0956 0x2eec62d88de9777 0x316c6044bbb9f92 0x16848068fc91776) (w 0x41045ddcfd11f92 0x10dc5b7833d0266 0x14c2104def813e 0x19845488b1d17aa))) (q (q (w 0x2c766f780ef0472 0x193c6f7c42b19f9 0x24e4821c5a12083 0x411e4b38977208b) (w 0x27c21b8b6f163a 0x22147f888e4963b 0x3fc62d08c5b11c2 0x23c7848edb078d)) (q (w 0x41260208043011a 0x198c54680eb14ad 0xfd2825c05f01be 0x49c5b78a6101d6) (w 0x25740838354a09b 0x25c0f080ef029e 0xc9473487211582 0x22d482689cd11d6))))) (q (q (q (q (w 0x2c7402f80df2096 0x40fa1aad049013e 0x36d4083835d1386 0x371c8164b1d8b42) (w 0x2c741928fb12066 0x12c67fa90130962 0x16408f85fb18bd 0x1d0454a835d0132)) (q (w 0xf546cb832506fe 0x3f0417189cd11ce 0x21d43278b430392 0x24d44b48945122e) (w 0x27047fd4b1d9162 0x41c1ae837f1c96 0xc947d8c5a11b6a 0x3cc1c38a1aa05b))) (q (q (w 0x3ec419483272066 0x22da258c4b1205a 0x2c726b8c5a11ae2 0x27c21b8b6f0962) (w 0x35c37f44b1a092 0x9bc23181050c32 0x291452380bf1c5e 0x53c19287211642)) (q (w 0x416331805f024e 0x95c28b8b011c5d 0xd741ac86fd0e7e 0x3ec602f8127029e) (w 0x41471780e30421 0x41247d881f7148e 0x41602f8127029e 0x2572108c0e31f11)))) (q (q (q (w 0x21e410888b51b8e 0x27c0938a61020a 0x53c05f8a449f13 0x106c52b8d09023e) (w 0x198c546846108be 0x2b1c4b34fb180be 0x25dc4a4891f10f2 0x3e2421c8fb1209f)) (q (w 0x412404f83550962 0x10041108b3286ab 0x25a44ac88930c9e 0x16846a744b1926a) (w 0x327c3ec837f0962 0x53c07581072076 0x25c02c81e101be 0xc9473487211582))) (q (q (w 0x237c6048dee8963 0x3f242d08c5b201a 0x168467e44b18962 0x22c4604c64b0856) (w 0x12c46a7c8b71152 0x25a44fd88928963 0x412407784b093f7 0xd5404f843716de)) (q (w 0x40cc1c38d3e8963 0x353c2588b1d205a 0x412404f843716de 0x199451944b186aa) (w 0x10e402f860b01d6 0x27c06f904d01de 0xd6258ec4b106aa 0x18ca0fbcedb03ee)))))) (q (q (q (q (q (w 0x404c6f7c5f30c96 0x29841088b6f0852 0x53c0fb824706aa 0x49c04f84b100be) (w 0x6cc7b74f89963a 0x41c806c14f06ba 0x21cc8138ad5064a 0x33f480384a7158e)) (q (w 0x3fd42d090130c96 0x18c43a09028a05b 0xd6c54a82470132 0xf546df832506fe) (w 0x27340e48b4311ce 0x40a680388751f7a 0xd44819ca9914ad 0x38c091866515d6))) (q (q (w 0x2b1c8138325201a 0x40a42d08cfd094e 0x192c2f9805f200e 0x116c08f8f1486a3) (w 0xdfc25a87d906ba 0x34fc19283d50bae 0x21ec4e685a10392 0x10e402f835112d2)) (q (w 0x3c56332903c86a3 0x3e24816904906a1 0xd54258805f163a 0x19942304351813e) (w 0x7241aac5d7096a 0xd4445888610b42 0x17c58e8f890872 0x204a1a8c09f0962)))) (q (q (q (w 0x1a4c3308b8f151a 0x33142bf85931e52 0x3fa47b544b192ce 0x1bac3788ac1029e) (w 0x14442158932963b 0x40545104f6b95aa 0x1bc40998ac11fd2 0x7840d9870b0dd6)) (q (w 0x23aa7c4c09f029e 0x53c0c18f89198a 0x168462d8f6b020e 0x1bb404f80df0962) (w 0xaa27f4c70b0dd6 0x1bc456080970282 0x403602c803f0dd6 0x316c472900b11bd))) (q (q (w 0x1c2c7f4900d1f92 0x40bc2b08cc49fd3 0x25dc4b4893b0b42 0x1c2c3758fe912be) (w 0x108430e4fe986a2 0x410c4584421971e 0x1c2c7f488b71152 0x295a7f4c35101de)) (q (w 0x198c34b8b8f151a 0x41c0208ad512ba 0x17c06f86ed1f12 0x2212805c5a1013e) (w 0x2b543318d1f1512 0x402c47288eb11c2 0x1684376833d0266 0x106c4084d1f98b6))))) (q (q (q (q (w 0x25dc331845f151a 0x117c5468ee4a017 0x347c2584ee58cc6 0x3bc38586eb0dda) (w 0x22d2258c05f01be 0x402c258881b1dca 0x27c7f4805f01be 0x12c61a8870b0872)) (q (w 0x10044fd827f1f29 0x353c49a8fc912b2 0x40347c44d1f8e16 0x33f4083842b11be) (w 0x347c2d08f6b18b6 0x2cbc49d4d1f8c96 0x3b964af89691a9f 0x117a68fc70b1a3e))) (q (q (w 0x3d944fd83fb0cca 0x17c21c809f1f92 0x3efa4fdc70b1a3e 0x3e24560804106ae) (w 0x3d9602f86eb0de2 0x3fcc7c4c5611691 0x316c7b288e51fe2 0x347c19e813313f6)) (q (w 0x41c41a8b1c93f7 0x257c4e6886f11da 0x347c02f809f13f6 0x3d947e8486f8e16) (w 0x347c385886f116e 0x12c61a880ef0962 0x21be0e48c9d158d 0x3fd4809903f200e)))) (q (q (q (w 0x347e563887293f7 0x6cc4a789131282 0x106c7cc811f029e 0x17c331845f151a) (w 0x3fd4809814513f6 0x10e404f833d0266 0x51625883510e16 0x3d9652480e31025)) (q (w 0xd5c409822f04c9 0x3cc3858f65023e 0x25c1178dfa9f33 0x47c09183571026) (w 0x3c247cc80591eca 0x239c1ea82e306fe 0x3cc4e681c91686 0x1bc4376896710ea))) (q (q (w 0x193c67e4dfb8e16 0x21bc7ccc86d1ff6 0x1c2c8038dfb0b42 0x3ef46b583d490df) (w 0x71c0e48db51f82 0x25a449d887b0b42 0xcf4099886f129a 0x35c4458486f8e16)) (q (w 0x117a437c70b10de 0x413c6b5c4170cc6 0x27c0a2886f00be 0x12c41a8870b0872) (w 0x21be02f8d6a828b 0x4cc4a78d6915a9 0x3fd42d0809f067a 0x1c2c25889fb00be)))))))))) (q (q (q (q (q (w 0x401c2538d1f06a2 0x404c2d0864b19fa 0x12c41a8870b1fea 0x15846e6494f828a) (w 0x9942fd82171b82 0x17cc318824705c6 0x91c1ac811f0282 0x365c7e087410c62)) (q (w 0xdfc1ed85f3122e 0x21d40e4864b07aa 0x27ee0798f648bf7 0x17c4fd8357203d) (w 0xf6c1bf82e30bf6 0x25a443a81c907aa 0x1c2c377809f1162 0x253c0a284b106a2))) (q (q (w 0x29241bf902a86af 0x17ee07180f3101e 0x199457580552065 0x10408f81231a3f) (w 0x2b1c436805f0bf6 0x192c67e84a70856 0x1edc6d745fb8b42 0x2b41c78781066e)) (q (w 0x175c7de83db07aa 0x17ec4a6887b0392 0x17ee2d08439200e 0x35c40e4805f06a9) (w 0xd5c2d085fb10c2 0x1c2c21c809f129e 0x5160a284b106a2 0x41321a8c05f1a3d)))) (q (q (q (w 0x371c43c435581be 0xfd21abc95d116a 0x2d147c08a611e9e 0x96c384812716de) (w 0x392402c8f668963 0x1c247e48325162e 0xca450d45fb84b6 0x29841af8edb1e9e)) (q (w 0x1b7c28681071f02 0x17ec2d08fcb18b6 0x22c22fdc25b0e12 0x96c38485fb1fa6) (w 0x1c2482484b101de 0x3f3a2fdc09f028a 0x27c38490490962 0xf541928b2a929f))) (q (q (w 0x22c40e489cd11ce 0x2b1e12d870910ea 0x96c595ce491ecd 0x18147f14d1f8e12) (w 0x16441680971ad3 0xd6c08f8d1f00a6 0x96c384835f1c92 0xc9463c88a09a3f)) (q (w 0x2b1c2d0894f1a3e 0x27c38490490962 0x195c6f88a78929f 0x3f2a563c25b0e12) (w 0x347e2d0850d0dbe 0x5162fd894f0289 0x4142fdcdef1205 0x7dc1238b6f0852))))) (q (q (q (q (w 0x49c04f805f029e 0x2dbc1aa84370e16 0x416482809f0e16 0x75479b837f0fa9) (w 0x23dc02f814f03c2 0x23f481185a12082 0xd423eac5a101de 0xd424a7c11f0246)) (q (w 0x38c4358a490346 0x253c02f8821029e 0x219c63188fd01e6 0x168482088f70faa) (w 0x2414082843911fe 0x3b72082c821013e 0x51441081050962 0x3ecc4b04105813e))) (q (q (w 0x38c7a841459172 0x2dbc1aa8a61028a 0xd4604f870b024e 0x3e9c3eac1071fbd) (w 0x35ae082835101de 0x2c7413686651775 0x29240ea8a471aae 0x3e5c0a7801304a6)) (q (w 0x35ac04f833d0266 0xd443ea810506a2 0x29247cb47d5820a 0x41c15480970772) (w 0x16402f8fab1472 0x4141a887d5007e 0x1bbc77a47d581de 0x3c241ae8a490ac2)))) (q (q (q (w 0x3f74184837f0baa 0x3cc07181b30666 0x41c7c94a39829e 0x168445c81451472) (w 0x17c5eb4a3992d6 0x5144b585a11472 0x41404f83510faa 0x3d3c19488a6828b)) (q (w 0x1c247c08dfd06be 0x41c68f435184b6 0x4124258896b06a2 0x41404f81450e12) (w 0xd463858354828b 0x4160828145120d 0x5164e68f4d11d1 0x2b5449b81071dfa))) (q (q (w 0xedc4744355a082 0x7544e68a49012e 0x20c40a78efd03c2 0x2ac3c7879c83ab) (w 0x11c22683d51f76 0x143c0838d6d03aa 0x4cc49b864f0856 0x16ac26a816f067a)) (w 0x2404459895b06aa 0xf0c09f020a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1823994135250616324),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(23,8560226109437932511365),(42,8560248627436069265541),(45,905319193217540233),(48,900803498022609028),(66,1824000733125787664),(73,1139539363417579677),(74,15906586797),(75,95668115996806),(79,9371954915070881226905),(93,127557375934609),(103,382836206641291283),(130,628941246887245580885130469473),(151,819742003801809042),(152,963857191877664914),(162,67707262313785217096876085),(163,125356808634421),(164,13423091849),(169,15287704142901535907499496604191399952),(180,120409074008211),(190,22838394147670992534588661047346903572227323732101),(191,119988322805685196995969042),(195,8117553783565672751244),(227,436900845800628241),(234,4543794596629094673384585739108405),(240,2832499568442749145483590453678687967368765527),(242,1139534414273028249),(251,5152341173533782967171392526844054),(260,8264956585625143885920),(262,1053968771944571045),(264,968391030155264153),(280,12148121763),(303,1035927981531652258),(316,262463237301822896466661883908),(317,737829794609565677363315097612),(319,102815948365981),(326,128655344099495),(329,31435797993662952409227300),(340,102816619552918),(342,486445391383437348),(343,609131789255712062669834403863),(347,54429986775078),(361,9372008967614943248592),(374,869292046472691846),(378,12953567405),(381,3837386693624382169126),(424,76775054659769703767187609),(427,8412670159699074383969),(428,104465886920854),(432,1053962173263609884),(439,4501271293853754957843),(441,104466155389082),(444,1805986334616305680),(458,14610172621787475927056),(464,193137991266184148706750873616),(484,391847256133115929),(500,89070240825411),(505,887298196832829572),(506,109412279795844),(507,950348591616016516),(508,1022406185653944452),(513,1008905833206194272),(518,11953868503918762827780),(519,11953940561512800755716),(527,1053968221517553861),(528,71335183677961896250147016),(529,125358017413317),(530,1026937276696404100),(531,1026937276964839556),(534,179226167279687),(535,179227241021511),(536,179227241136199),(538,14362935495),(539,15436677319),(540,15436792007),(554,74357535088955371766227094),(564,14942340130748496445506),(565,968378385771675801),(566,923326993851793540),(569,9076622340864584392851),(570,139103590695093),(571,986377388634980484),(572,1058434982672908420),(574,128657491853447),(577,53332622811168),(582,663550369827195340507324743684),(598,83019436843078),(599,77077323008161509486805144),(600,628943363688170165234767700102),(601,139104060407995),(606,1513254010118275088),(607,1513262256791060496),(609,139105066270805),(616,1008921229187940496),(624,14942268070955837972498),(630,9224480046622621212819),(631,963886882651070610),(650,999917878962077846),(653,1144019321196298385),(679,50033483800605),(686,423386199232077855),(702,128657693253660),(711,130307496640556),(715,9298154428528259072029),(717,262472608284899501994368417808),(726,12913153249393756520478),(727,12913288357932669026334),(728,12913288357382577635358),(736,77078245480473182778556550),(737,1008928926708973726),(738,1144037465621479582),(739,1144037465621446814),(740,1144036915530088606),(765,8412580045369557647398),(772,1053968771944571042),(799,9076870067985174937766),(800,1071984270166769830),(802,1071983719337238694),(821,1148553157460549782),(822,549500184615862322),(856,572024230066503727),(858,1648378493627318318),(859,1648386740300103726),(865,1144045712696983726),(927,7969961814379738636420),(934,77078282373961882101276822),(940,140203706269886),(941,7674638256168789745804),(943,30225580658762185879732228),(944,14352044320389790793794),(945,1769950939722170372),(946,222849155601905811259270512644),(947,1787965338231652356),(948,1805979736741134340),(949,14794766178158820032578),(950,1783468336479453200),(951,1842008533760098308),(952,1842015131635269648),(955,3252489),(956,3350793),(957,193141617416327579002919297028),(958,3219725),(960,1751943139087859728),(961,1765453937969971216),(962,14757800630218742456338),(963,212945636025510547506212257796),(964,15052948535398095282194),(965,3763523139640452431888),(967,3252503),(969,3350807),(970,3219739),(975,2498849),(977,3252517),(978,19949194683203774027284484),(979,3350821),(981,3252519),(982,3285287),(984,3350823),(985,3219755),(986,83021651206199),(989,33551602663466231138893870),(990,139103590695045),(991,3350833),(993,8523395679932774949014),(994,89070240825423),(996,3252549),(997,792724803009552434),(999,3252551),(1001,1148555356886458502),(1003,14610298737421724516418),(1004,135252682399907),(1005,14647120165776485146642),(1006,15053020595190753755202),(1010,3187039),(1011,3187055),(1012,3219805),(1013,14499618272979467206722),(1014,29017724934956364115181584),(1015,9076798001593970114583),(1018,900808995714924616),(1022,774708206148550700),(1025,1144003375592931454),(1028,1026909785281298532),(1031,729668911339962396),(1032,1035916984536039526),(1033,963859390498111574),(1035,954852191243370580),(1039,837765198806908986),(1042,126456052408487),(1045,1148557009711120606),(1046,810737003167514676),(1060,729666712316706840),(1063,1139548708125474840),(1077,864780198695960640),(1079,8449581680389965529241),(1080,1139515171880214682),(1093,819744202422255670),(1095,3984965149813551734820),(1107,138549337931908),(1110,7822243745500931227794),(1121,1126002723126517919),(1124,139104060448925),(1134,8634089657920746111004),(1137,9076798001594171441305),(1146,1139532766214004890),(1148,864790645331607616),(1149,572010484829167638),(1158,1139531664889217068),(1159,1053962173800874068),(1160,8080516166485946712196),(1162,34088551882774),(1164,139102516633757),(1166,172883715272957970601425180759861584084996),(1168,135802438246554),(1170,549497985189953586),(1172,1148524020402372762),(1174,619040748924423076706566578330),(1175,37887054540070218333315048551659732996),(1176,1148555358832754760),(1185,19949268479188367631859716),(1189,123616244075262640916799518),(1191,534854479687661688733016711302),(1193,7010587004609114628248),(1195,463922444504809545),(1217,12148162597),(1218,8449599696438547857609),(1219,436899197472735261),(1220,436893149487693853),(1221,423386197889835030),(1222,436896996973273119),(1223,5010225645840593347850853730533508),(1224,127005875372168),(1225,9261278953130149126304),(1226,1013405584475791494),(1227,12148162733),(1228,1139540463466602721),(1229,2877912777172151681040),(1230,130857723289773),(1231,3691421732),(1232,11878801470),(1233,1139548160517742805),(1234,262470492037476332791580999684),(1235,17614319690375003757726382732043501572),(1236,139104999973083),(1237,16980590821),(1238,14831755346),(1239,139104998842453),(1240,864796144299327633),(1241,8707655931444088512657),(1242,16980598910),(1243,450613),(1244,77077212341178725563400278),(1245,3959857188),(1246,9408740302525538148403),(1247,1764762774112797123438590556241924),(1248,53330676531229),(1249,105009870544925),(1250,574457375023249633394255765602),(1251,1013431976714305681),(1252,53330676531225),(1253,71335257271255916770336908),(1254,483381),(1255,127554490146961),(1256,13221142610),(1257,127556302192804),(1258,127556302176295),(1259,1013416030708703366),(1260,106115624181920),(1261,1787965339506991108),(1262,55528894382125),(1263,1067482317055287474),(1264,11073396786),(1265,128106527227976),(1266,23576710020813959689478148),(1267,106115624067225),(1268,1013405584475758726),(1269,12550840484),(1270,9076798002144061595846),(1271,1044931882184147077),(1272,1139548160517644445),(1273,35737349365785),(1274,572010485164728352),(1275,100065961246871),(1276,1108016365720871078),(1277,64685390518142605898989654),(1278,9335160511064274591922),(1279,436900847075991581),(1280,436900846606229533),(1281,9076770979996407218326),(1282,69823350890544),(1283,17114833132),(1284,139104999874717),(1285,9076761955202818662552),(1286,262470492037476332792386404368),(1287,572024229194063927),(1288,1004422574141300882),(1289,130857454665921),(1290,1031434827734499481),(1291,130857723297985),(1292,8302007716801951219848),(1293,837758600931737658),(1294,900819442350571592),(1295,8449631219982644854916),(1296,954858789118541908),(1297,56631627382820),(1298,8560302678878136615048),(1299,53332018757661),(1300,139105000005805),(1301,11878793260),(1302,869294245496012936),(1303,42207978913407579235229093628992741542),(1304,5839167556),(1305,574473094970082794893887996036),(1306,16980590765),(1307,12148048035),(1309,1482915),(1310,70126110063690805182267524),(1311,106114751643782),(1312,8560190076241860485272),(1313,869295345141858454),(1314,9076622340864248823952),(1315,105015240040582),(1316,104465886896278),(1317,106115154436246),(1318,869299743993495686),(1319,12282405028),(1320,34088551882790),(1321,1008905833407463520),(1322,986391134744920196),(1323,574469467638996418572978274436),(1324,1148555359906439351),(1325,824255499839234184),(1326,1139515171880190106),(1327,1044925282630762540),(1328,135252212474006),(1329,8560320698775009566884),(1330,8412580045369423429668),(1331,12953452703),(1332,1044941228570157192),(1333,77076917049169904617586839),(1334,855786745819775126),(1335,8523368657784919367830),(1336,9224480051571094864050),(1337,128105184821300),(1338,140204712976574),(1339,140204713017564),(1340,1044962119425228936),(1341,139104999809221),(1342,1148518522240098454),(1343,127555496943752),(1344,139103791874221),(1345,139105000063069),(1346,139104999022685),(1347,139103590695076),(1348,1139538264443338925),(1349,1062977070912282820),(1350,1044961019913592968),(1351,16980476101),(1352,15369347208),(1353,127555094233224),(1354,74355948493304302486552710),(1355,1107991623756079254),(1356,127555161317512),(1357,1148524020670529670),(1358,1013430875927609497),(1359,436899746758762521),(1360,55529297059885),(1361,97318390186118),(1362,572024229395619902),(1363,114905475416096),(1364,16845856894),(1365,1040435979809603747),(1366,9408852905719020109974),(1367,1148555359034204350),(1368,1148522920890466438),(1369,12550840493),(1370,1126002723462176941),(1371,65289927305007552445276183),(1372,8523395679382683590806),(1373,968378385771675798),(1374,8707908163813708046537),(1375,1044940128723001480),(1376,9224214310602354712733),(1377,75564763632451740893315206),(1378,9076770979992178516051),(1379,1040457420286083208),(1380,69822948237334),(1381,140203303501999),(1382,69825297104947),(1383,571991241496346666),(1384,5704810549),(1385,468414498119122961),(1386,51682885672982),(1387,139653010940059),(1388,499958389490360388),(1389,35738288791561),(1390,8191345281056015605917),(1391,1256547180077105168),(1392,486445941273698340),(1393,129756332368048),(1394,9408947490659057287351),(1395,1062978720045375689),(1396,129208187396292),(1397,11879563398),(1398,129757876101283),(1399,990912329042010308),(1400,10805059646),(1401,9076811514592278274246),(1402,1139541563380924624),(1403,1148557008972873936),(1404,1044961022799683717),(1405,1040457422299799716),(1406,8449599696438547857613),(1407,797232802361991302),(1408,1004400035360940166),(1409,1044961022799298693),(1410,311984466277949306299178270736),(1411,14832353435),(1412,1126006022265561242),(1413,31133492715770148257153028),(1414,57430876315712655801376914),(1415,9076838541684915880082),(1416,1040457422434017446),(1417,495453140528439366),(1418,9076766458802244731033),(1419,74355837812839861101658246),(1420,10133700633),(1421,8560320698774203957381),(1423,129757943038145),(1424,968378386040152217),(1425,139650460008501),(1426,391847256133091353),(1427,129757876101284),(1428,6174711859),(1429,74357461126318347542134918),(1430,55531511914569),(1431,55531176370249),(1432,1004356049392238624),(1433,468429892288544804),(1434,454916894383218717),(1435,53330676228118),(1436,436901396898586646),(1437,7969961829224420925593),(1438,486445941273698372),(1439,50583374045252),(1440,35738288889881),(1441,53330676416541),(1442,118209782268051),(1443,15369412786),(1444,6174728277),(1445,50583239565348),(1446,486445391383535689),(1447,1582191373794443236556237485244420),(1448,8255144021),(1449,70125851980432551737630896),(1450,70126220906306276448305305),(1451,16577372324),(1452,55531042127945),(1453,1130507972357013670),(1454,35738087776288),(1455,8707921676260649337003),(1456,55531042054180),(1457,1112510068736827588),(1458,30240126844950),(1459,76473782453511249480925252),(1460,9194176537),(1461,6174711861),(1462,995381289220677764),(1463,628947897159993720095179727001),(1464,139104999932109),(1465,139104798605517),(1466,140203236540614),(1467,30238247641096),(1468,83018967040070),(1469,1044945626281066649),(1470,279253416822579247),(1471,105014568083506),(1472,1751936541212688388),(1473,53332421566534),(1474,8560149538347186053256),(1475,1044945626281066641),(1476,13490241681),(1477,127006143783075),(1478,842269898952695948),(1479,1062977070778040453),(1480,131403183644834),(1481,9224389968582155886770),(1482,1144045712361414830),(1483,1031445275377049801),(1484,12953567392),(1485,140203236565190),(1486,1062977070240997552),(1487,125909249663177),(1488,47834460635158),(1489,609138438938069845619039060134),(1490,129208187396260),(1491,15772459172),(1492,463918596079820822),(1493,12953321617),(1494,7969961814378463568008),(1495,963875879548264512),(1496,1148522920622030982),(1497,842273747243393177),(1498,869299743725060230),(1499,8560284664479895593158),(1500,9076793500193768792262),(1502,1107989974220161199),(1503,8560262142083443769353),(1504,7674750854956036792460),(1505,1148544912062808209),(1506,995415926924337330),(1507,584368453558938537349526339626),(1508,127558718357677),(1509,1071983720276877478),(1510,237708063293524588113074257936),(1511,7969885235041178214486),(1512,29319919527919614859747397),(1513,314468810017979606455774724112),(1514,1044961020786090148),(1516,130856716443824),(1517,140203504656567),(1518,1058450378587562157),(1519,8191327264457341984921),(1520,963869837133758550),(1521,855784546460819582),(1522,995408229403304106),(1523,1148553159742546110),(1524,9335106465118356217914),(1525,968378385771675807),(1526,14831755317),(1527,547232368000786663275567980689),(1528,1126004372998037667),(1529,1013431976714756297),(1530,1148541614803312841),(1531,105565599039541),(1532,9076766462650871070867),(1533,486445941139071012),(1534,8449410519962276364451),(1535,9408965512754617630815),(1536,1076417492459208742),(1537,869285998554652805),(1538,423386199433338905),(1539,8781695141208057897161),(1540,55313042184290300435554377),(1541,495453140528439334),(1542,59380540940324),(1543,3286111874179291240596150509764612),(1544,1013430876934242449),(1545,9371761230047716982910),(1546,70126147164364328548991108),(1547,50583239729157),(1548,1148555360443285599),(1549,631424986975459798688125607961),(1550,122602056810528),(1551,2251600032976984778332598683672619),(1552,76775202215699644771213341),(1553,1053962173263855674),(1554,1139531664486514732),(1555,138554170360012),(1556,53330676391953),(1557,1053962173263740972),(1558,1053962173263904832),(1559,1135006623913361540),(1560,33551602663459632055566352),(1561,1053962173263806516),(1562,139102986338356),(1563,6174711827),(1564,1139541013557887076),(1565,1139541013557887020),(1566,3800295016303744548899),(1567,314468810091802611547631894544),(1568,16980345005),(1569,468429892288585764),(1570,463926291855884326),(1571,3763460089245669244944),(1572,314468810091802614296880889902),(1573,123314344747336099095494722),(1574,8560320698774204096645),(1575,572010484828979259),(1576,53332018872349),(1577,32039744327098153717481476),(1578,1053962173263822902),(1579,1008892082800304153),(1580,117658348617879),(1581,572010484829003835),(1582,9335119980317432512564),(1583,14610393306415957008400),(1584,688333048816540436867087261714),(1585,53332153114653),(1586,8486466100308254302237),(1587,8486511197877514706973),(1588,869295345007591558),(1589,571992890763616281),(1590,1062976521022054601),(1591,69825498406943),(1592,6510305365),(1593,8117288055794293727372),(1594,954862087989035154),(1595,106115154313350),(1596,69825297129531),(1597,9076843046387409870887),(1598,1139548160517693653),(1599,8523825231),(1600,235228555994759614008261795844),(1601,69827175915551),(1602,2028451433748555577857617632034820),(1603,25692736069540179337207812),(1604,688333048816540419273290604562),(1605,6376087637),(1606,52231164649497),(1607,1139548160047939757),(1608,35738087579673),(1609,696387),(1610,12913153249393488076830),(1611,1328598176239861764),(1612,2150173130585465960775638837641244),(1613,5704925261),(1614,6510207008),(1615,75566940325728392431321220),(1616,5704917069),(1617,100063745957947),(1618,572024227046498351),(1619,99516675235864),(1620,34636764012569),(1621,102266729373754),(1622,32644834507279763174400009),(1623,14462819353826146312208),(1624,53330676416537),(1625,1107989974220161047),(1626,1139548708125704244),(1627,1139541008322428956),(1628,139104126533676),(1629,1139541009933041716),(1630,1013431976714674336),(1631,1139541012483932224),(1632,139105067180132),(1633,1139548708125802560),(1634,139105000005852),(1635,32439284260889),(1636,549473243359535130),(1637,15053097153635639902267),(1638,1031449119036588164),(1639,119686534126683053747322905),(1640,1148542164492017842),(1641,6174711875),(1642,819754649997312054),(1643,6510313551),(1644,1008905833205727260),(1645,13466600604851732316226),(1646,572024230267805751),(1647,125906229543085),(1648,1071983718397567139),(1649,140204243247326),(1650,3837386685926659637270),(1651,486447590608248900),(1652,549493036313624595),(1653,549493036313698323),(1654,99516675235924),(1655,53332488216599),(1656,5704810515),(1657,1035927430969999388),(1658,76774906833566600851537992),(1659,6678496062888065990684),(1660,3984965149814021595204),(1661,12953428128),(1662,55313042188794999373226054),(1663,572024230268117079),(1664,631424986975536369779744694342),(1665,572024229194113079),(1666,1769950941131726852),(1667,980480551153514194351503556624),(1668,887309743919513732),(1669,1058448727910678691),(1670,25390246441303525124358148),(1671,1107986125795147926),(1672,69826370846771),(1673,68916889258320926755881160),(1674,8560302678878136598664),(1675,819743653069250706),(1676,609131789255712046175146475545),(1677,21103563479053288078062407182604320830),(1678,38387305919409498479984711),(1680,571992890495377430),(1681,138550948388987),(1682,128654404575399),(1683,1126004372997906579),(1684,55528894382085),(1685,1148555360443162791),(1686,53330676531231),(1687,53330676473887),(1688,139102516625466),(1689,139103590645886),(1690,1108012517295702182),(1691,16980443365),(1692,53328260309014),(1693,572010485164728400),(1694,16980345051),(1695,102261359853621),(1696,959368987359330362),(1697,16980476139),(1698,106115154288774),(1699,16980476115),(1700,139104999923925),(1701,16980336853),(1702,4058752127208774099017),(1703,8486403049913739567189),(1704,9372008966515230269648),(1705,423386197889835033),(1706,4058752127208035762198),(1708,91270471360521),(1709,999917878962077719),(1710,314473947325474125028840947728),(1711,990910679707459780),(1712,572008833883758630),(1713,51682885673030),(1714,74356907868128918665347224),(1715,9335115478367811109028),(1716,74357461265937083420426403),(1718,453131393782626154921828335679),(1719,15570616453),(1721,2576128490155799620174094575067152),(1722,752161617823416390),(1723,486445941139087396),(1724,1787984581832908837),(1725,23576488691419069599055876),(1726,16980476091),(1727,2150175605558407404426254113759280),(1728,47833453846550),(1729,99517815881786),(1730,104465885880343),(1731,4990007617582793537179848369430674),(1732,14462814860124271362078),(1733,954862637879017556),(1734,2150158270771006118231381603663876),(1735,29140413898787),(1736,8560226109437932765329),(1737,8154442784059604672688),(1738,130855843995824),(1740,53332622319625),(1741,140204511649951),(1742,1148555359906701527),(1743,106114684526745),(1744,130856984846512),(1745,869290396399935622),(1746,1108014716520554662),(1747,129208120172745),(1748,139104999809181),(1749,139103724937412),(1750,17114833116),(1752,119989614136321549866778628),(1753,468429891147571236),(1755,1044945626281050265),(1756,55531042054197),(1757,1040435979809603750),(1758,127006345191602),(1759,468430992672432175),(1760,14610258206123582955552),(1761,7969817686545936883848),(1762,2555776747748960717204518735167497),(1763,53332018634781),(1764,68614657803417266240544902),(1765,887266307975061540),(1767,1148555359705112759),(1768,16980475997),(1769,6778429485),(1770,968391031162069145),(1771,4460688068078809726915169061851819083729092626),(1772,572010485097168925),(1773,55529028624429),(1774,486445941139349572),(1775,486445941139087405),(1776,631420150498008126055739801686),(1777,15369412771),(1778,2150158270771006118245676060352542),(1779,679989),(1780,16845996219),(1781,75565981279679744934830142),(1782,76472970819351034809909448),(1784,9076838541684244783250),(1785,127554490237073),(1786,436900844190040081),(1787,1026937276964839561),(1788,972865490711134341),(1790,127005875265686),(1791,1148553159809654974),(1792,1148553160010981566),(1793,40134322102277),(1794,74357719596934553291792550),(1795,117658147291287),(1796,16980418724),(1797,1044945626281050257),(1798,1144045712898310318),(1799,572010483352526877),(1800,572024229395415071),(1801,970583378695953346030840692752),(1802,1148555360443285679),(1803,1148555360443310255),(1804,106115422937264),(1805,1144042962843959422),(1806,544758907139085341769740632196),(1807,2048733843352207351870953382608905),(1808,1067478470241067140),(1809,4807505549160268381303404256886916),(1810,16980590685),(1811,1026920231715242012),(1812,1031448573777617077),(1813,1135009369202106431),(1814,1044961019443609733),(1815,125907571703941),(1816,572024229798092847),(1817,119988322805685196995837956),(1818,1108012514208530582),(1819,1031438677367636101),(1820,117659892129878),(1821,127554959843461),(1822,127555161342085),(1823,140200014921903),(1824,135252212596871),(1825,1148553160883134647),(1826,1076489519128772784),(1827,116561924391109),(1828,1107986125593821343),(1829,572010484829044798),(1830,262473817026211141840735059986),(1831,463926292795432998),(1832,32946327961800136819097604),(1833,436899746289295377),(1834,999917328065290387),(1835,36876296268389996135145517),(1836,1108016365787996323),(1837,1044961019846492293),(1838,8560226109437932273733),(1839,1044931881580241029),(1840,1044941227429077125),(1841,9076798002144061472947),(1842,12214255644),(1843,125907034874022),(1844,135252481073327),(1845,8560190061397178253444),(1846,64986884071755370049175686),(1847,8191322751510859112615),(1848,121502813560905),(1849,139105000055013),(1850,1107991623756079270),(1851,1044945627421900945),(1852,127008962560183),(1853,1112518865903722660),(1854,3837377684774920298501),(1855,436896996301971481),(1856,139105000054957),(1857,9224430485583491866778),(1858,74659729681894429093560452),(1859,463926292661215268),(1860,76473671250628700692717641),(1861,8560302670631463493768),(1862,119687235161515096971542558),(1863,140204578537530),(1864,1139540462795399294),(1865,129208119943341),(1866,436884901942714397),(1867,138554371776730),(1868,628947897418140034792131305635),(1869,9371972910221762240575),(1870,212949262803023434589264822288),(1871,16980590827),(1872,986392784549593245),(1873,6899875013320668119180),(1874,121507108528181),(1875,1581216),(1876,1148553160145223870),(1877,140200685863046),(1878,1652863947285708816),(1879,69827176415279),(1880,140203504943294),(1881,16980467932),(1882,486445941139349577),(1883,59380406591561),(1884,1148547663123841200),(1885,14647012061241271492645),(1886,74357424408490929508909206),(1887,130857454641328),(1888,21103725760616665366375855197088481352),(1889,14160724053),(1890,139102985896021),(1891,1139534411319984213),(1892,869297544165146778),(1893,1139536614571860141),(1894,9335106465120168362038),(1895,69822948237350),(1896,16980590797),(1897,1139541012483776675),(1898,15369429173),(1899,35738087776304),(1900,486445391383273517),(1901,1107988324952621206),(1902,69823362154000124820070464),(1903,69823350923296),(1904,1139539363417989148),(1905,90716957892709),(1906,8486466160788306182245),(1907,1107991623756079127),(1908,193138595360105026403212443664),(1909,74357461333496025029214354),(1910,626473226154834541713504747720),(1911,990910679573217413),(1912,5071211538142560840257239671783586),(1913,15053110669932885622814),(1915,436884899660742664),(1916,9335106465120168443968),(1917,1148556460290687180),(1918,1008895387510186080),(1919,193138595729071435273348448260),(1920,9408965512754617884891),(1921,76473192162263870943240276),(1922,9335047913369357680668),(1923,139102516387966),(1924,12752183431),(1925,1148549307223376006),(1926,1108004270019068039),(1927,9408947487359112798391),(1928,70730204146716229030150216),(1929,1148555359436939479),(1930,972888033719361672),(1931,9224480048271284650147),(1932,628940038847004806276113907838),(1933,1148557008570163405),(1934,1148557008570065101),(1935,1053968771273293926),(1936,8634058123378244501636),(1937,1053962173263945860),(1938,101553347939368097936900112),(1939,1053965472738410592),(1940,1053962173935091798),(1941,8302034750498034753696),(1942,9224371956933029716122),(1943,9224480046622352752787),(1944,76776124651994072762384510),(1945,9372085528807870210174),(1946,70730720768154582065520804),(1947,855784545118765200),(1948,1108012517295579315),(1949,9408947465916823945366),(1950,76473192175779618567659616),(1951,75566940564456010818404535),(1952,9076843046384524746928),(1953,9334975834339407011985),(1954,9335106465118087782454),(1955,1148557006153900166),(1956,140203236311206),(1957,76775423635187974798934142),(1959,65289041663107793333305477),(1961,127558852468869),(1962,140203706007647),(1963,140195182403647),(1964,9408947463717465038992),(1965,77076953924640905016508550),(1966,9076843046385531412643),(1967,9335083949869669654692),(1968,1071986469257224337),(1969,130857723297937),(1971,1040432129840840838),(1972,1053967671761666148),(1973,7822320263809481760790),(1974,1053962173263577112),(1975,12818325536),(1976,8228112653018759348398),(1977,1008921229187940529),(1978,1148553160883396823),(1979,869290396399902854),(1980,42208120937321059761590064915854639254),(1981,1148522371134759059),(1982,9408947493956786774206),(1983,1062977069368483985),(1984,127006345191574),(1985,9076843046387611787414),(1986,1044961022799282309),(1987,76473192162267170082062360),(1988,14831771733),(1989,8264916019689566937125),(1990,619044375259119521631046877318),(1991,626472015716206251760535412870),(1992,75566940483364826897465478),(1994,963859391236481110),(1995,138549338022041),(1996,4665449440169710553151893402214428),(1997,123157785346101),(1998,9297861628024106688577),(1999,9335092958719265833160),(2000,436900847075991583),(2001,414377900465790981),(2002,837758600931737653),(2004,139104999932077),(2006,76473081517833174044442821),(2007,572010483352559645),(2008,609135718301478805002182140038),(2010,84022336950295508084260887),(2011,963840145755758654),(2012,572010484829167686),(2014,69825498456095),(2016,434195),(2017,14610172622886114959389),(2018,8523301086194496446517),(2019,237708063994631475549702422552),(2020,117660227125301),(2022,1007669),(2026,6641557535997004234804),(2027,125356808290357),(2028,48967251736141598829322302),(2029,54709870785287513069592638),(2031,9298122900026627465238),(2032,864790645130338368),(2034,40878446636900676106797467525312462980),(2035,9335119983066211582004),(2037,6383321136662450339974),(2038,35737148063761),(2039,9334908288042517422237),(2041,139104798605485),(2043,8449581680390435315910),(2044,7379400247656378327068),(2046,76776124651994073097543806),(2047,64683877601354501627150358),(2048,14757638469841804517394),(2049,747687708701294726),(2050,21103482312272440646536698535075889168),(2051,117656267792451),(2052,436901396898914366),(2055,144295842370688728500011128116725315510288),(2056,783714856385847430),(2059,21103969142102153035277333898054844432),(2060,139103590645947),(2061,7084364959956171677760),(2062,3837386685926861209608),(2063,110512731111560),(2064,75564763632451740893233169),(2065,83019436843093),(2066,64987585048016421076328506),(2069,69825297104949),(2072,76473782273356817750368308),(2074,896315842521931922),(2075,109413554995353),(2076,628943363688170165234767929497),(2080,6752080344761529720905),(2081,6752080344761731047497),(2082,564561110957194481574668410967),(2083,569521334739100244403555172449),(2084,1144049558168723591),(2085,69218973071701503730983046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480438,get4 s2480438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c1aacfeb1f15 0x48c4188efd066e 0x25ba3cec05f03aa 0x20c40f0879d2096) (w 0x4144b289711166 0x786077809f06a2 0x317c32582e70451 0x9341ed83d50c62)) (q (w 0x1f743d78fc30d5a 0x1dbc00389db0f42 0x38c427b80291702 0x1b8437286e7061e) (w 0xccc19b856f0ace 0x842003cfc116d6 0x846385812714c2 0x8a66b68af1029d))) (q (q (w 0x1e760838de70a1d 0x4104215864f0452 0x18cc3568d8c8453 0x12040148b0b0c5e) (w 0x8a4023844b089a 0x10ac82083370b4e 0x6a114cfc10c9e 0x253c07180f3028a)) (q (w 0x259421c8229126e 0xcf4003895b0422 0x20c448d8947013e 0x78443b89711202) (w 0x6a003c1051166 0x1c246fe835f0652 0x25c6b487d8828b 0x51408f81230036)))) (q (q (q (w 0x1c24418805300b2 0x48c7b3414584b6 0x53a0eac83103aa 0xd5400d41e183ee) (w 0x47c09180f3066e 0x25bc597895b03c2 0x3f1449b84351a6a 0x96c384890103aa)) (q (w 0x20c4258814512ca 0x27c08288b3000e 0x4168228966800f 0x24d40768b3510e9) (w 0x3a1c6c5414592b2 0x7561238265042e 0x786687824705f5 0x48c7278aeb03a9))) (q (q (w 0x24ca0eac0e103c2 0x3b40ea886d1402 0x192408281450b42 0x353c4af41058cc2) (w 0x414772897683ab 0x29146e141058cc2 0x78657583050246 0x20444048c090fe9)) (q (w 0x2a6411d823d17c2 0xc7408281e104de 0x2dbc824800701c2 0x822082c09f086e) (w 0x10ac5d0810714c2 0x25c44ad893712ca 0x1c0708b6f020a 0x3a12082c437013e))))) (q (q (q (q (w 0x5144b380f10cc2 0x7de38580e117c2 0x8f433080f11829 0x28040768f988413) (w 0x8a682185a11266 0x82411481d512ed 0x21b20eac6ed03ee 0xcea0fbc0ed1402)) (q (w 0xc7408281d514a6 0x40d2082c00701c2 0x7560938b6f14c2 0x784519823b04dd) (w 0x7867d8831d0cca 0x38482481d50872 0xbee082809f000e 0x2a3420d804307e5))) (q (q (w 0x38422f8a33142a 0x10e4078866506ab 0x1c08282fb0e16 0x41245954105813e) (w 0x3d4082870904b6 0x2982082c007063a 0xbee02988130282 0x7de2d0904103ed)) (q (w 0x94c58b8c4f11d9 0x2a541bf81f71022 0x410449941f7863a 0xbec2d081f712be) (w 0x17c02c8053007e 0x10ac200844a83ef 0x24dc4b2896f0c96 0x7dc17dc97112b6)))) (q (q (q (w 0x2dbc02380071daa 0x27c082805f086e 0x8220fbc00701c2 0x2042258c6ed00be) (w 0x411c0a282291476 0x14c02384b105f6 0x7dc070870b00be 0x3f920a2c105000e)) (q (w 0x2c5c08f80971d32 0x96c54a8d0f1c92 0x3d40a287092072 0x41401f805300b2) (w 0x416003831d013e 0x168482081e111ed 0x20840ea843911fe 0x38408289051202))) (q (q (w 0x23fa0a2c09f000e 0x1c0a2870b2036 0x2dba0a2c1051202 0x10dc82188ff0e16) (w 0x24140a2805f11ee 0x5160828901013e 0x27c0a290391db9 0x3d40828901000e)) (q (w 0x85c4dd4007800e 0x33146e9897a820b 0x200c4788bb3113a 0x260426180eb139a) (w 0x25b406f8b490ac2 0x25d46e3887f06a2 0x22ea0a2c007013e 0x1c2c0ea41e181da)))))) (q (q (q (q (q (w 0x7545a4896c83ab 0x25d40f0887f0ad6 0x51445d809f01c2 0x27e0038963000e) (w 0x2de4524414581de 0x3cc19988030dce 0x10ac1ea837f01c6 0x24fc21b8dd512da)) (q (w 0x25fc07a88bb0392 0x200c10b8a5a83ab 0xb8c07180f3066e 0x7240ea805f07b6) (w 0x22ec0a2887f12ea 0x1c484809f01ea 0xc2402987ca83ab 0x1f641ad811f1006))) (q (q (w 0xb8c1ea837f1f02 0x754384825b07b6 0x25d40a2887f0392 0x27c07a88bb1212) (w 0xe1c45e4007800e 0x1cf4318409f871a 0x100444641458dd2 0x30dc3b141d5912e)) (q (w 0x12ac61841e199a6 0x7de68187490e22 0x1c5428e85991a05 0x1bc466a8d8307ea) (w 0x8a619083230dfa 0x346c3e685690fd5 0x129c21787110e26 0x141c7db8fb9154a)))) (q (q (q (w 0xb243d5824e85f7 0x17dc15b87d70e8a 0x122c2b186dd0bea 0x100430b8b2d0c2a) (w 0x12c6624844686a3 0x35f230bc0a91be9 0x3c3fa47a18d4a 0x27f23eac695002e)) (q (w 0x408d494f863e 0x1e0c3b681e10f1e 0x241a0f0ce5319de 0x288c1a84a33a032) (w 0x28e63908fa886a3 0x23a24a5c1bd1295 0xc7c7c74a5b8e42 0x2c762bd8f3c95e3))) (q (q (w 0x1a2a595c6f11cc5 0x288c2038b6f99b6 0x1aac5d14b79981a 0x1b8456687450b32) (w 0x1c1c1a58347048e 0x8cc12188109747 0x34143738fa29777 0x394c0f08783068e)) (q (w 0x1f0c0838ba283c3 0x19a472647c38866 0xc5c5fd87450c2a 0x2e8e37086e5062a) (w 0x13cc240894b0fb9 0xb242b085d10baa 0x1c443898345198a 0x2b343a4870f0dbe))))) (q (q (q (q (w 0x3b025ebc38d0e8e 0xf625fdc7110e76 0x30c60e88c0985ce 0x1d1480b86ad16f2) (w 0x288c200840717f6 0x2de62f9864b0b3a 0xe343a484ab17ad 0x2fee056899a97af)) (q (w 0xaf41608d110689 0x2fee2d28bfb19b7 0x5a519c5611465 0x343e19681611d06) (w 0x243a61dc68f1875 0x1cc42bf8d1b8d1e 0x145268fc7331da2 0x6a40b64d35824a))) (q (q (w 0x135426c811a9a9f 0x2dbe2428b6e9aaf 0x1b4a6b4c57b083d 0x1ed428b4d6b9ee6) (w 0x203425c87708f6b 0x18b425cc6b50f76 0x142c3a485d70592 0x1c443898345131a)) (q (w 0xe3468186e10dbe 0xcac4fe4d6d8b42 0x353c1bd49fd8c0a 0x2adc3a34d4f86ea) (w 0xabe1578914956f 0x1d1a6b8c68f1e4d 0x2dac2b485cd1aba 0xf4c1ea82e505ce)))) (q (q (q (w 0x8bc4454d8d9f7a 0x1a4c3308a87171e 0x2e3e6628f450bfe 0x30a63b18c290f05) (w 0x349c5c78dd31d35 0x22f43908d8d06fe 0x23046e38863139a 0x222a5c7c8bf118e)) (q (w 0x227c51d80f101c2 0x2e3e0038b8f1b2f 0x222a175c2eb1d45 0x22f413f80df01d6) (w 0x36be6e38863139a 0x227c4cb80f119a9 0x232c5c788831b5e 0x8e473d4b8f800e))) (q (q (w 0xd4632883509b5f 0x359a6dac9b7171d 0x12a43a44d678cc2 0x17fc5434dcd8956) (w 0x384c3888c4a9bab 0x46c041808119de 0x1dbc3b487630f22 0x37be06f882c9bcf)) (q (w 0x37d611e823f045e 0x26b639089ad1989 0x37d44d6833b1141 0x2b241a383090dce) (w 0xb241bc49ad871a 0x1b7c6ab87450f22 0x22326fdcdcd09ea 0x74472983d905ce))))))) (q (q (q (q (q (q (w 0x37ec59483449cc7 0x398e1c68cef1cc6 0x1bdc38f833b18b9 0x398c2b08cc51ace) (w 0x26b609989ad1bea 0x3f6a6fac9c110c1 0xe344d68df51476 0x22d43288ba2935b)) (q (w 0xa6c6bf4ba39152 0x10043088ad90ad2 0x22d45d1865103c2 0x373445288811152) (w 0x16942ce83150dca 0x1b843a282c9159a 0x3b41c6834b068e 0x33c46f34ba38266))) (q (q (w 0x10041a8821b0446 0x229444088a9116a 0x4cc5d180ed1b9a 0x203a5d1c507071a) (w 0x28ec07084f50ad6 0xd1c6f3c0f10dce 0x3c41144e63871a 0x3847ec42298676)) (q (w 0x41c51d82290476 0x26b45d18df51cc6 0x14a44d6c38d000e 0xd125d1cb8f1b6a) (w 0x3ee43a48acd0c5a 0xbee1c685a105f6 0x22c407689c110e9 0x14cc21d838d05f6)))) (q (q (q (w 0x2e8e5c78db51746 0x15fc2c98dd51865 0x359e35282391ace 0x1dc26eac27f1bdd) (w 0x3124625844f15b6 0x7ec1648ad903c2 0x3b3c6378d030e8a 0x10041c68dcd0e2a)) (q (w 0x3ac6ea41e18ca2 0x10041a881e11142 0x2e8c0998d67116a 0x141c5c7838d1b9a) (w 0x14a46da88a9114a 0xf645fd85d883c3 0x21840e4856b1402 0x2e8c1478db503c2))) (q (q (w 0x7865c7838d1b9a 0x78411a81430451 0x3f6a0f0cba3000e 0xbec45880ed0462) (w 0x36d40f085330876 0x7865d18b8f071a 0x228c1a8ca3b1fc1 0x7866da81e115b7)) (q (w 0x28ec07080f1102d 0x7845fdc8af1747 0x2b42ec41e19b6a 0xba26eac1d107b2) (w 0x1efc4a583d90c2e 0x7da3dfcdcd1896 0x1d240e8842b0592 0x35b417d898d1f72))))) (q (q (q (q (w 0x7de1c68dcd0b42 0xb9c1728adf0235 0x3e8217dc3d31a5e 0x37ec1a34adf8b4a) (w 0x2b7c5948d6d868a 0xe344408c310266 0xe348048bd69bdf 0x1f0e3e188b697af)) (q (w 0x1b8456690170b32 0x288a6fac8a5071a 0xe3417d4dfb8446 0xbee28388811156) (w 0x398e2f9824b2009 0x398c45b865d16a9 0x136408984f707f6 0x37d41a2834705f6))) (q (q (w 0x37bc2b48bd7116a 0x22ac4528133135a 0x44e1c688811862 0xe342d081f71ac1) (w 0x375456f8d6c83ef 0x26b659482fb871a 0x17d46818ac50dd1 0x16943df4ac58e22)) (q (w 0xb243df4b298106 0x2de43e147bf8e92 0x100445487bf0b32 0x14000822709ee) (w 0x1e9c594811b1aae 0x41c5628c4b0f26 0x22941c68345068e 0x2b32000c8b11156)))) (q (q (q (w 0x359c45a80012012 0x15842b58ff310c2 0x22c4089828f135a 0x4cc6da88a503ee) (w 0x65c7838d03c2 0x8a2089c0ed1bcd 0x3b440788750476 0x7da08dc0e11476)) (q (w 0x15ac08d85071f6e 0x44c1a382fb020e 0x4003838d0266 0x7ec1274001971e) (w 0x46e3258b128227 0x2b6a0f0c6ad0ce5 0x22ba000c0011b6a 0x45d181f7936e))) (q (q (w 0x9fc4534001971e 0x2734477422981be 0x25446c6889a85f7 0x8a23c9c38d124e) (w 0x21f43c982fb01d6 0x1e4e07688b88453 0x241c46a822910fa 0x1e9e1c683d48453)) (q (w 0x235470789b715b5 0x258400080070452 0x19446ef40018002 0x1e640ae81748453) (w 0x1efe2ec80ad06f2 0x3ea44688dd31105 0x37643df8561198a 0xe441c7809f0e42)))))) (q (q (q (q (q (w 0x3f041ea83db139a 0xcda3e1c1c9118e 0x218a4d6c76d1af2 0x1c00080ef0f86) (w 0x108c6af47c3936e 0x2b1607780008847 0x1f0c56280f510c1 0x1c6cb8e0f0002)) (q (w 0x26dc46a47c38f86 0x22e400387c3158b 0x8ec45347c38f86 0x1f0a594ca3b1627) (w 0x1e22000c00101ea 0x277444347898ede 0x44db88be8f87 0x194456c4b55800e))) (q (q (w 0x45aa88a2971f 0x100a000c00106a2 0x26dc4674b559476 0x30c6003800117af) (w 0x30c45aacb551165 0x86461440018002 0x30c64db88d69853 0x287a003c001000e)) (q (w 0x3846094d0381e6 0x1c45d8c139476 0x37946bf40018002 0x13dc48940079a5e) (w 0x1d1a6b0c3ef07d6 0x26ca6b3c7130b3a 0x243c40b86a702fa 0x9fc5ee8d2706ea)))) (q (q (q (w 0x1c845608ab51442 0x3ea441e417d864a 0x2046448d989367 0x1d8c3ba878d009e) (w 0xc445ac84f70816 0x31825acc6e7061e 0x110c21f85d71f72 0x2e043c687c7081e)) (q (w 0xc4427b80230ec6 0x26ca630c6e7061e 0x26ce00085610e42 0xcda644c9db0661) (w 0x58c0be88911dd2 0x12d4465832506ee 0xe341c782e3015a 0x1c841ed85d906fe))) (q (q (w 0x214447281cf1392 0x335c4e68fbd16d6 0x1efa0bec0011ac2 0x3f041ed8dd9071e) (w 0x214443981cf1392 0x335c4e6817d16d6 0x26ca0bec0011f7a 0x331442b83370442)) (q (w 0x44e688430e42 0x2d6463049b38ac2 0x27241998b37071a 0x26cc630c1cf027a) (w 0x846bd49b38ad2 0xe3c19b813d014a 0x73c4e483db1adb 0x5f44d988511282))))) (q (q (q (q (w 0x5f60008d611f7a 0x26ce09e8d5907b1 0x88462f90211129 0x331429f896f159a) (w 0x20c44a3816f0ae2 0x20c63f885610e42 0xf6c09e80a518bd 0x276c4188c5707aa)) (q (w 0x233c64d84f70052 0x26dc19b8b6b0dce 0x256c4e688e90666 0x5f442a89471236) (w 0x15a45b5417d8002 0x25cc42d892718c2 0x5f44b0817d0002 0x20c6353873482fb))) (q (q (w 0x15fc630c68f1ed9 0x35666d487330e62 0x35e62c9857f1ed9 0x16526bfc40709f5) (w 0x15fc0c34d8d978a 0x1a5414082b2830f 0xccc75d83368503 0x1bfc2b08ec29b6b)) (q (w 0x379e03281709bcb 0x36363998ed11b19 0x37be26b84d902b1 0x37d66628fad1b55) (w 0x1ba268fc7211a3d 0x4ea731c9db0fb6 0x102c4ed4e7b9b32 0x3a8e39087329d07)))) (q (q (q (w 0x4dc09e8b591205 0x164c2bf8c2c96b3 0x269e10e89a69d83 0x1f8a76ec07710d5) (w 0x110c25e804f0ef2 0x176409e80a71942 0x28cc5ac4ee589f6 0x26dc56688d90b9a)) (q (w 0x23cc5b58333139a 0x448088fd108a 0x1a8c39a4b5982fa 0x3bd635586d49dd3) (w 0xae277ec2c70c61 0x28ac34f8bf11dba 0x28cc4818221110e 0x2dac2b588671a4e))) (q (q (w 0x85c5ac837f0e42 0x5f448088fd066e 0x3c92519c17d17ee 0x2d663b88c3f0fc6) (w 0x5f60be8a33120d 0x7240fc8ca71075 0x328420485d9190a 0x216480b8e3107fa)) (q (w 0x211c426860b1b56 0x1d1c27d83fb15be 0x2122204c4f50dbe 0x2102519c22d0476) (w 0x1914123825b068a 0x2de4355884b10b2 0x1d1c3a28853165a 0x1b9c36f84d510ae)))))))) (q (q (q (q (q (q (q (w 0x21346ea84f50812 0x28ec6534409908e 0x15ac642c83b16f3 0x34c51944098812) (w 0x210c18e88710676 0xdfc1c683871082 0x5f441f88550812 0x1a7439b44098002)) (q (w 0x22d276ec593194f 0x27244594f2596c2 0x24c6d48ef09e7b 0x22c43338cc50e16) (w 0x2cb42d08c49116a 0x229445985d50bb2 0x3c927a6c3250e42 0x1c847a68561198a))) (q (q (w 0xe1c1c7889f1142 0x73c79e837f071a 0x15fc56e4f259166 0x2b746d48c3295bb) (w 0x1a3c5af4f3d8e42 0x3d3616c86c296bf 0x12d44588b5f1e79 0x19942ea85d90b42)) (q (w 0xc943908ac115d6 0x1a3c39a4f519036 0x3cf62b087211e7a 0x20b425a805708c1) (w 0x3ee47f785d70852 0x3cf445885350b42 0xdd41bb8ad71ea2 0x228419287211a4e)))) (q (q (q (w 0xdfc1c68387113e 0x3c94454866507aa 0x22cc20481cf0002 0x8c7724d2782fa) (w 0x3c962b58a27027a 0x10240e78d2710c2 0x266a693c17d1166 0x27242044ca5994a)) (q (w 0x3d465b482689e7b 0xe447b2c99b07b5 0x3dce0e78c9d071e 0x17647b980ad07b5) (w 0xc744cb4f73839e 0x1ccc3908c249f17 0x3e4e65884089f1f 0x1124227864f0861))) (q (q (w 0x1126052813c8863 0xe4464e8f651f26 0x3cf420481cf071e 0x1e3c08e8b369ecb) (w 0x17542d0838d18be 0x73c64e8391186e 0x102479e81cf1fda 0x7c3bd4f939eca)) (q (w 0x9c434282a6803f 0x1c8418f83750e6a 0x32ae6558864854f 0xb9c09e801f054e) (w 0xdfc0e78c9d1962 0x15841c78391070e 0x3d947c985690ad6 0x7e79e84091a4e))))) (q (q (q (q (w 0x4da153c3230ff9 0x400a79ec70b1966 0x32645a84f659c92 0x3e4e51d8cd89933) (w 0x349a7ccc6df09ed 0x294a7d0c01f1f26 0xdfc438833b01a6 0x31ac474831f07aa)) (q (w 0x10246938fa10382 0x164c774401f803e 0x2f6416c89ca8813 0x216a250cbe50942) (w 0x3dc45349cb9392 0x21f413f80e517cb 0x3dcc477856b1a4f 0x3ba642d83871136))) (q (q (w 0x1c2c1ae8107166d 0xe44c74f73863a 0x3e741ae82a916ae 0x25ac7ef85a1020e) (w 0x2354477831d1ee6 0x3ba4147885b106e 0x272c1bf838d070e 0x40be801f1172)) (q (w 0x1a6e34d86da931f 0x1ce41e684f1131d 0x27ac527809e931f 0x73c77249cb842e) (w 0x272e4e5898e9dd3 0x13ea5f2cbe510f9 0x27046424f738052 0xf3439c80011396)))) (q (q (q (w 0x30ca4e5c9cb1392 0x206c0b18ac31e86 0x9c7744ac38e42 0x73c2b58173144e) (w 0xddc5ee8ac2804f 0x9a20b9c721064a 0x25c17882d50cca 0x40c445489e50132)) (q (w 0x331445a821b190e 0x11c0108ee90ac2 0x5cc4408137027a 0x54401388611582) (w 0x1c84192837706ea 0xe3c1c888a1113e 0x85c1bf8387071a 0x22ac40d88b9131e))) (q (q (w 0x5f4000883f039e 0x272c39c83cd09e2 0x44e5883f1392 0x1ce41e684f102fa) (w 0x3b3c63d8744804f 0xb560e5878282e7 0x27aa4c7c2c11335 0x23a44b9801f042e)) (q (w 0x13c40be88b3070e 0x7e0138739079a 0x3e4a4e5cc5707a9 0x215400f89cb02de) (w 0x13c40be88b30002 0x7e0138739079a 0x8d4116823b0ff9 0x153426c815c804f)))))) (q (q (q (q (q (w 0xb401d8d149583 0x2f7611d880e9587 0x193c21587410c69 0x1d046aa4635a082) (w 0x315e820864f0856 0x2d145758a3304cd 0x28ce385831d1c92 0x2a1a63dce5d0c21)) (q (w 0x3162643c6971332 0xd7c824865b1466 0x1c2418e825b1c92 0x316626a89569467) (w 0x34561f683f10c5d 0x2022512c6651449 0x3c40708b2f1476 0x1cee39d862e9cbb))) (q (q (w 0xfda71cce5d1c71 0x412453080f101c2 0x149c38581271676 0x2b4052844c9cbb) (w 0x14c402f8a249dd3 0x3d0e3138439127a 0x40da604c1c51811 0x1c2c0938e5d14c2)) (q (w 0x38451d87f49cbb 0x3e763428c0c9f27 0x3e3637986051f19 0x3ed27d0c0df1fa9) (w 0x33f43748ba10b56 0x18727d1c4d5067a 0x3e9e33086971332 0x1cee36e873b19f9)))) (q (q (q (w 0xc3c3c887ad0499 0x1ba47d18c451c62 0x17cc21584d5067a 0x33f6092814e8f5b) (w 0x9bc1678aeb13d2 0x199402f853104d6 0x109c23882d29f47 0x10e47d1823b1c42)) (q (w 0x19942648a251d16 0x2892169c05f0a62 0x3840134fa98872 0x3eb62c3872e9f57) (w 0x39aa7d9c23d190d 0x94c1334fb59ade 0x3eee21c845c9f6f 0x19945758e0b012d))) (q (q (w 0x382c12b82669c17 0xaa7dfc66515d6 0xae03382230092 0x1b6436d868f0d85) (w 0x3f2e53d84269f8b 0x3f3e12b82611f89 0x343e6878729002d 0x18427e8c02913b5)) (q (w 0x93a7e9c3eb07e2 0x2f927eac36903fe 0x333a5f2c87d01ca 0x63c5e64ccf8372) (w 0x3f6e2c58ea29fb3 0x213a7eec57706c1 0x1a7c51a87370b0e 0x1a3c2bb8f6c9fbf))))) (q (q (q (q (w 0x1c8439887331da2 0x1a3c2bb8f689fc3 0x3f8e39887331da2 0x3b442ab867b18a9) (w 0x21c41ba87330e62 0xdfc04f8721063e 0x161c35387369fcb 0x1c7438f83609fd3)) (q (w 0x223476987d49fdb 0x3b4e7f48fec8fab 0x3c4600b800f1e21 0x30aa7f7c71f0d3a) (w 0x6e416a4ff18d46 0x3fce3428b4c85ab 0x35f27fac6770c11 0x1c2c58a4ffb8d3e))) (q (q (w 0x1c4c36f8c98962b 0x3eac5274c998e22 0x400e0838ba09f57 0x315e62b8d850c69) (w 0xd1a6c2c1c1026d 0x3f4419950059a0a 0x4b404b5009866e 0x323c441500b8082)) (q (w 0x276c27c821f0ac2 0x26b480483371d36 0xe441c7873918be 0x22f439088c1118e) (w 0xccc373838d070e 0x231e62e873489f3 0x3352647c05904c9 0x1a5c74b4cd5863a)))) (q (q (q (w 0x163e305858e9d2f 0x19aa7aec7091eb9 0x1c1479d466b8e0a 0x3dd63818f749e77) (w 0x2c727bec7031ef9 0x3b47d04b1d8b06 0x37260208dc89f43 0x2aaa765c57f1d95)) (q (w 0x1c147874aab864e 0x3ce63788f389e1f 0x3d023a6c7050e99 0x4c7f54f418de2) (w 0x347e48c8d1e9fd7 0x2c5a72dc23f1cb5 0x195c7c14b179c82 0x170638285c08caf))) (q (q (w 0x3d3a79fc7091e7d 0x1c2474c4f4f8012 0x2dbe2528b6e9d33 0x3e327b2ce411ec9) (w 0x3d41aa4f838dda 0x12e625584b886ab 0x3f3a015c4050055 0xfac8044f8d84b6)) (q (w 0x402664e900e9f9f 0x1efa5acccd716b1 0x125439b47bf857e 0x1c6c50444958926) (w 0x337e18f8cde99af 0x2c5a7acc7051eb1 0x1c2432b4b17864a 0x223e328888e8caf))))))) (q (q (q (q (q (q (w 0x3e321aac05f06a9 0x19347444f8d84c6 0x30a610f8c289d13 0xf541e980a91fb1) (w 0x38451d87fc9fb3 0xd1a806c0f11566 0x403e0ca8191159a 0xc4c38a8fd51d9d)) (q (w 0x320c37083469fab 0x16c22d418b8316 0x40567c28c14a027 0x405e0078019193d) (w 0x2c92277c0dd09dd 0x1ddc0274d119a22 0x3e2c6928358a033 0xe40698478a037))) (q (q (w 0x406c19d8a3b1e12 0x1c8418f837510e2 0x19fc1098608a037 0x4ac01c8c9e8c13) (w 0x1c2c19d8a3b1e12 0x1c2471a467f9576 0x32ae1c38caa9c6b 0x328e46d87151945)) (q (w 0x5ec810c56702b9 0x1e5c62f806502e2 0xe447e081c11b6a 0x31fe3708c7e8f2f) (w 0x6460c880c71d39 0x36d6384825b06c5 0x3f5435a87b11019 0x2b3c3a282c90ce2)))) (q (q (q (w 0x1ba27eac3131d9e 0x38459450279aae 0x2b0c1aa5029949e 0x24e21aac5310cca) (w 0x216a561c64f0c96 0x37cc58b5029a052 0x196c12d8e99045a 0x3b407080f1101e)) (q (w 0x16458b4e998e12 0x3f40748848a05b 0x40c634e884ea05f 0x1eb2819c41f0a09) (w 0x232239dc42b0e76 0x1d0431747ad8d3e 0x40de2158c59206b 0xd62800c7692001))) (q (q (w 0x316408387411aea 0x35d61bf842b1742 0x17c5908dbd1f51 0x3e8c21c4fa98a62) (w 0x14c402f8a2514f2 0x40e601e83f294f3 0x25c02c8b85029d 0xee41db8aeb13d2)) (q (w 0x2e160ee8dc293d3 0x40ee3328aeb1531 0x340e3318d0314c5 0x40f619d832119d9) (w 0x141477780e707e5 0x38767778e1ca07f 0x229a6c0cd811649 0x2b22822c0e901fa))))) (q (q (q (q (w 0x6a55bc715156e 0x3602823c0e701f2 0x1cac37f4d818222 0x412e34c861ca093) (w 0x41363c087df097d 0x1892538c72914e1 0x27dc2af504f8d32 0x85c19b49f78a3a)) (q (w 0x414e34e890ea0a3 0x40ca82ac71d1639 0x40ce37a871d0e3e 0x402282bc67b06f5) (w 0x104479150098d5a 0x354a791ceef0a0a 0x18047c84d538b42 0x8f431086ed0de6))) (q (q (w 0x279282cc4170cc6 0x17524f2c0a505ca 0x2d3a82dc7211c4a 0xd141a3824b0492) (w 0x417e18e846aa0bb 0x2352830c84311ce 0x24ea831c38d2052 0xc9432586511b7a)) (q (w 0x25ac39d897ca0cb 0x24f445c8b211b7a 0x23bc1bf9065064a 0x1cee831838710b6) (w 0x17cc21590352081 0x2c846de895912be 0x23944999065064a 0xe1c1bf873b10a2)))) (q (q (q (w 0x1cee4bc838d11aa 0x3ea281ac05f14fd 0xdfc4779063864a 0x216c1c688d5070e) (w 0x7c428473b8e76 0x419e39c83cd0002 0x2a0441e473b8e76 0x132419b82210cca)) (q (w 0x210a834cdb91096 0x1cec1c390671fc2 0x406c091816ca0d7 0x38451d80f11222) (w 0x5b678480ed10e2 0xd52488cb2f11bd 0x179c2cc8d630852 0x41b67c485310992))) (q (q (w 0x4184836891111d5 0x17cc81b491182da 0x2c846de88b1116e 0x4194454832506fe) (w 0x28d4446503786fe 0x40dc6dc83370442 0x3acc7f350378e42 0x21842c588c91d42)) (q (w 0x24447d49036a0c3 0xdfc1c3873b20d6 0x25da81bc32520ce 0x2c846de89671aea) (w 0xc941bf83330dca 0x23247598c389aeb 0x24e2836c58b1d42 0x40dc45a8d751f52)))))) (q (q (q (q (q (w 0x1cec8358911064a 0x35d6833837f070e 0x23ac81bcd3f1141 0x419c83589111aea) (w 0x244639d838706fe 0x220a6bac38d1fc9 0xcdc11086651502 0x41ae6dc88c50992)) (q (w 0x244474d8d75113e 0x1cec1c690670e72 0xf6c2158ee89223 0x36f44ac81c512be) (w 0x41944998b21135a 0xc94489894110a2 0xe3c1c890671f52 0x5b4457832512ba))) (q (q (w 0x232c428838711ca 0x24441bf873b071a 0x3acc82988c89aeb 0x35d478288731d42) (w 0x244447288cb064a 0xdfc1c3838d0e76 0x212239dd0670b96 0x22e2488c0110012)) (q (w 0x19944f44d75a052 0x24f441b85311f52 0x27a61928d751b72 0x35d474dc9cd1a7d) (w 0x216c833897913d2 0xba43cf81d293d3 0x2d3414d8e868f3f 0x3ba46d0884a9dd3)))) (q (q (q (w 0x1aac1718a3310b2 0x20f438a874507a6 0xf347f08fdf1086 0x41a48334a338e72) (w 0xcc43708c829b43 0x3ea61108fc707aa 0x215c5198da1107d 0x28ce4f4873b20ce)) (q (w 0x1edc0e9808305d1 0x8941108b810f36 0xf546d980a9043a 0x3004369408387a6) (w 0x1aac61d86d683a7 0x17b42bb85990e92 0xf5417181b3153a 0x1e6e264853107a6))) (q (q (w 0x41323dbc68f1fb9 0xb943c584471942 0x71420086511dd2 0x2cbc7d58c01836e) (w 0x3e4a650cdcd0b96 0x15dc6c94da181e2 0x368454e85310992 0xf5417181b31942)) (q (w 0x3e643a24ca187a6 0x2cbc600899b0582 0x37342e581c5036e 0x364e1e983d50802) (w 0x3a2c81d803d0489 0x17c53c8a81170a 0x22a429884c90cca 0x916650881b1b26))))) (q (q (q (q (w 0x10e471c835510d9 0xf340768e5d1d32 0x40b445043558e72 0x1c54384825b1ece) (w 0x3ba40c48c83116e 0x37341e983d51f8e 0x310445488811036 0xd54430858b03ca)) (q (w 0x22320c4c5cb048a 0x24ba0f2c86d0f5a 0x6dc3cd87450582 0x89411086e1038a) (w 0xf4c1ea8fc11b72 0x20a122c3370666 0xd566d982211112 0xa0439b88c91fb9))) (q (q (w 0x21a404142819fd2 0x33c42e583550f5a 0x2b32041c6510802 0x88417283311fb2) (w 0xd561e98dcd0b96 0x20c1aa879b03c9 0x1cec8338189048a 0x2642041ca3313d2)) (q (w 0x62618e8e350282 0x6241698e391271 0x20cc72e83d305c6 0x419c51980830e76) (w 0x266a0c4c3cd0e72 0x1d141608fc31d76 0xf5437081c5036e 0x22d419b833307a6)))) (q (q (q (w 0x1cec4a4891f0312 0x326464141898106 0x225c7e383d503cb 0x62443c858b1882) (w 0x27a4041891f1292 0x20e39d90670b96 0x192c1e982910525 0xc4c7ea8acf0be6)) (q (w 0x3f7c421883d0e2a 0x626833885b1fc2 0x91639990310e6d 0x365a0c4c1891081) (w 0x62483388d520d6 0x2c4a149c73b0106 0x17c7d180e11532 0x3ba449e8f430cca))) (q (q (w 0x1ba2169c2e3106e 0x16b420584d51a0a 0x1ad423385f515b2 0x249c2e5874705a6) (w 0x101c344861085a7 0x1d121aac6dd1aba 0x1fec405835505a6 0x6dc1bc80850f06)) (q (w 0xf4c1ea88b905ca 0x249c6e68c09136e 0x6dc66d899a85a7 0x37341e983d5038a) (w 0x25aa169c2d306ab 0x3a2c21983fb1462 0x24f4298805f144a 0x1924325865112fa))))))))) (q (q (q (q (q (q (q (q (w 0xb043cf42d385a6 0x16b605487451906 0xb4c43e89b70f25 0x1cec041818920ce) (w 0x2cbc60042d38526 0x15dc5a9479387aa 0xb8c0d98a9d0f37 0x1e4a3cfc3d307aa)) (q (w 0x3f523c9c3d31b9a 0x26dc454480b8e2a 0x14c43cf48c99b42 0x10cc458479f8992) (w 0x19943cf492f916e 0x419c2e587931192 0xa4c39d80830312 0xa4c39d835505a6))) (q (q (w 0xf540c58fc68313 0x419c2e582d39b9a 0xd560c482930e76 0x62c3708b7d1799) (w 0xf4c1ea80a90b5a 0x419c2e583551b9a 0x6260c482930e76 0xa4e4328bdd13d5)) (q (w 0xd560708a3b01da 0x16b643087ad1101 0x409a3c9c7211fc5 0x2b2476787450c56) (w 0xb940db8fc30f1e 0xc4c38a83d307aa 0x25243c988eb1016 0x1cec04188d112f2)))) (q (q (q (w 0x3da23c9c18920ce 0x28d47f485770e3a 0x1e4c44b89791882 0x225a3c9c18920ce) (w 0x25e42c58c4105a6 0x624468879310f2 0x1cec83385cb0106 0x62633290348107)) (q (w 0x25745d18dd3115d 0xb047e6874485a7 0xf540e281b71336 0x2e8c4a088af07a6) (w 0x20c428873b05a6 0xb4e0418960838b 0x1cec83385cb1f51 0x2e8c457895d1282))) (q (q (w 0x1cee0418851038a 0x162c39d8c411121 0x714439906705a6 0x104c82741c58106) (w 0x1cee10f833685a7 0x3ecc6439051107d 0x1e4e42d81c520ce 0x1e7e38f85771989)) (q (w 0x25ac49e8c5712f9 0xc9459090631b7a 0xe341bf88d511de 0x23263c99067070e) (w 0x25442e581e51799 0x2b420f2c3d5124e 0x3f0c6ba89419f9e 0xf5417382e503ca))))) (q (q (q (q (w 0x2544464906707a6 0xb8c11e826e83cb 0x23244db83d31172 0x1e4c0e2866100be) (w 0x33324a4c1e511aa 0x22e410480f101c2 0x79446a8949136e 0x79641b8793038a)) (q (w 0x8e45ea83fb15a1 0x337c45c42098cc2 0x320c4c742098412 0x82447787150e8a) (w 0x226c1e983d50152 0x71446481e512a2 0x82632f8d3683cb 0x419c34b8a8f1f4d))) (q (q (w 0xa020f2c1e5038a 0x1a7c17c87371d4a 0xa047ed885e8503 0x252610b8a229193) (w 0x415a4c7cc8d131d 0x1a3c1b049e98e52 0x9461288214944b 0x263e3a2898f0e8d)) (q (w 0x1ccc7688fdb0f6d 0x3f923dbc7210e62 0x41c1bf838d2036 0x28ce0e08d8507aa) (w 0x29e664c87ed0e8d 0x28ce00f8a330f6d 0x266c3dc89411155 0xe441c780a505d2)))) (q (q (q (w 0x7041ea83db027a 0xba414085ac85d3 0xa06519801f051e 0x13e61c684f9113d) (w 0x331445a8c0d116d 0xa7414c8561066e 0x1e5a2d6c17102ea 0x7041ea833318fe)) (q (w 0x3ba470f47979926 0x40845a447b9814a 0x22ac3c181910f2a 0x36d42d680c70f2e) (w 0xe3c05284f9064a 0x41c1bf838d0722 0xba41ea83db027a 0x1c841b281c11b0a))) (q (q (w 0x232444041919466 0x227c192906089f3 0x321c83688788b5b 0xccc10b82210612) (w 0xe3427c85ad066e 0xa04519801f06fe 0x358453c45ad8322 0x2a40dc84f905ca)) (q (w 0x16b46e683d307aa 0x13c451982810322 0x28c20c8c01f0b96 0x23ac47688e70f72) (w 0xc7471a8abb1336 0xe3c04f80a51f66 0x2384083837f0722 0x36141ea83db027a)))))) (q (q (q (q (q (w 0x64400f81c118d6 0x28d43d68ed28503 0x221438a8ca489f3 0x29e227ccdcd09f2) (w 0x2b3a2d6cdcd1926 0x16b2464c31904ea 0x172c27c88e185ca 0x7c1ea80a90372)) (q (w 0x6441408cab07a6 0xba43cb88a08503 0xba6140819118d6 0x85c1108c8711d5) (w 0x22843d68337110a 0xb0453c44f990ca 0xf543a288a50152 0x27346488dcd07a6))) (q (q (w 0xba427c83870e2a 0x7c2e581910502 0x326c56081748323 0x1ee420742818ade) (w 0x91c51886350046 0x2aec1ac897d12d6 0x1e64140899b1b7a 0x235462f83790f92)) (q (w 0xe341c8838f014a 0x4f44a8810706fe 0x7046c283d507b6 0x2d5c3ec42818322) (w 0xa0446a8be5045a 0xdfc1b28191063e 0x3f4419b4281871a 0x333c22483da85d3)))) (q (q (q (w 0x2b4401482e91af6 0x22e449383370666 0xa04224c19112a2 0x226a140c391071e) (w 0x7c2e58d2711c2 0x7040dc83d30152 0x15be0c8828107aa 0x11241728c99131d)) (q (w 0x7040dc856f124e 0xa041e983d50152 0x6444a8801f0b96 0xa040c88e2a8503) (w 0x1d1416085ac8893 0x7c2e588ef0e2a 0xf4c05482810322 0x11241ea81b90382))) (q (q (w 0x21ec78988748323 0x1aa140c87f10ee 0x9615282a3004a 0x3272035c55b1421) (w 0x2f02151c947039e 0xdfc557444995d6 0x1d542de8f0a8ab7 0x32cc56a456f8eae)) (q (w 0x1bd45568ebc8b5b 0x271a31ac5b90dd6 0x26523cbc9950b12 0x16243ac85eb0d82) (w 0x10431a47ad898a 0x16e43ac87ad0d7a 0x304422485368c6b 0x110421647b980ea))))) (q (q (q (q (w 0x32a2220c6370c62 0x66c2ae4637831a 0x25061928db491c3 0x263e38d872711dd) (w 0x36b434785771e51 0x2abc4b58ed10e62 0x1aec7934a11931e 0x1d5c3aa8ed10b7e)) (q (w 0x29e638189731467 0x14ec21b8b190a31 0x187c31286f90826 0x8f43308e97164e) (w 0x25e2547c46f0266 0x2a3e3818a8f1da2 0x1af4300825f1ea1 0x3df466882e30d82))) (q (q (w 0x2e941bf8c2707b6 0xc7c11e8e090cc2 0x3bc40498594953b 0x1d546d685bf0d76) (w 0x2a3c54e89790eae 0x73c18f870309e2 0x3ad2547c37f14f2 0x16c42eb84bd088a)) (q (w 0x266c3fd87df0d0e 0x2941bc8781141a 0x6441ed813d18e2 0x15a46bf4445839e) (w 0x29e45478445888a 0x2a3e1c5838906fe 0x34cc1718b9d1865 0xf6c2df86bb0cc2)))) (q (q (q (w 0x1d5c3aa8cbb116a 0x22e44598445039e 0x1c0c1bf8191151e 0x1652222c38b0712) (w 0x3b442df86bb1e8a 0x23543ab87551b5a 0x324c2224a8f8e06 0x11161bf84f1151e)) (q (w 0x308c34e8a830ba9 0x1d542cc85bf0d76 0x23a447781cf0eae 0x28444c78703088a) (w 0x1a3c794444586fe 0x36b47688731178a 0x25ac45888e7063e 0xa8c2224a83931e))) (q (q (w 0xa8e1bf8a831422 0x73c1bf83251e79 0x11164c7837f14f2 0x16fc35d8ed11845) (w 0x263c47787570eaa 0x1c141bf8a83088a 0x29e62b58174888b 0xdfc50884450545)) (q (w 0x11162df8adc8547 0x25ac1bf8aaf12e5 0x198477489789507 0xf6c137893d1336) (w 0x2ca404c80511f7e 0x402c4be88a715d6 0x1f6471f812d0256 0x254441b8abb1b7a))))))) (q (q (q (q (q (q (w 0xdfc547c31d0e06 0x2a0c0e788d512d6 0xa8c1c183850702 0x131c0614a839172) (w 0x6cc575807100a2 0x4b409588a72016 0x2aec3ec8e3f151e 0x14618e8703106e)) (q (w 0x1c643e858912e5 0xe141c1837f00a1 0x23543928723184e 0x22e44b58a830702) (w 0x389460e40518546 0x233c0e78a838eae 0x6442618aaf0e06 0x2a7618e8f3c951f))) (q (q (w 0x28ce55787031465 0x1aec556c017202d 0x36a46d6875517ce 0xe0454e8a8e9577) (w 0x73c5194a8f86fe 0xdfc0c884c3151e 0x2a3e26b84f49467 0x34cc4408ee91169)) (q (w 0x175425e85611882 0x1f8c23f83db0bae 0x16fc35d87711866 0x1d5445b80990b32) (w 0xe0c53a85c10eae 0x22ac40d8703070a 0x22cc0e78381113e 0xdfc0c884c3155e)))) (q (q (q (w 0x22ae02882a31466 0x28ce34e858714ed 0x259254ece011e52 0x2aec43a8a9d1402) (w 0x1d5c3aa85990d76 0x6445f187050986 0x22ac45888cd063a 0xa8c1c0837f00a2)) (q (w 0xe044c78c1a80a3 0x2b542cc87ac8547 0x2ca45f28d0b0032 0x3dec7508375104a) (w 0x44441b837f02de 0xe04477831f131e 0xa8e46a82a30e02 0x4441518d8510f9))) (q (q (w 0x2cdc4b942a391aa 0xa8e15188d50222 0x1aec61385890f71 0x7a426787551c02) (w 0x141c278856f0112 0x32ca2b7c705106e 0x2b523dcc31d06fe 0xdfc3dc88ab9832)) (q (w 0x2aee1518705153b 0x1664811831d06b9 0x309c38288370f5a 0x4da3d6c7230e4a) (w 0x1eb44b981cf0f72 0x2aec151870506fe 0x21f43dc8d848f5b 0x22e415187050f5a))))) (q (q (q (q (w 0x19d47a242a380a2 0x2ab23d6c7330e62 0x28cc62a47b988fa 0x16646028aad8d76) (w 0xdfc3ab87551c02 0x315255dc1910986 0x3b44398867b178a 0x2dca56ec3751b5a)) (q (w 0x3e2453b4b138b0e 0x388a5a9cc550d1e 0x5ac04b805d0016 0x17ac2f3819f0a6e) (w 0x1d6436386c50d82 0x1e7c2da855f0e5e 0x2b745898b530aee 0x1bc42788133103a))) (q (q (w 0x141c38084390dde 0x2df66c287b695bb 0x301461185991d61 0xe041bf8b1316fa) (w 0xdfc56e89a90222 0x2aec0c88ec70986 0x1eb450088629577 0x30140c884c3119e)) (q (w 0xdfc3ab87550b32 0x1d6256ec1910986 0x175443185990f5a 0x233c0e78e2518a2) (w 0x1eb60c884c309aa 0x24c2e18b910eb1 0x21c41ba89df02be 0x2e16399857f0e62)))) (q (q (q (w 0x1a7c5c2868f17d1 0x21925c2c7330e62 0x13c46c688e918a2 0x2e140c884c309aa) (w 0x2b7437887ad0702 0x130c283837f1576 0x19d43dc47ad8322 0x2f9c55dced10e62)) (q (w 0x2a7256ec7550e66 0x1eb438281910986 0x3f6c6c288608f5b 0x2a7459b88b2953b) (w 0x1eb41c081111142 0x29da54ec0510546 0x30ca59bc69d0b26 0x38043aa86bb1466))) (q (q (w 0x1c140c884c306fe 0xa8c3d68a9d113e 0xdfc5414a3380a2 0x73c44f87050986) (w 0x1eb454e8a331166 0x1460c880510546 0x19fa151c38111a9 0x88c30947ad863a)) (q (w 0x2a764db80509467 0x156c4b54b8591aa 0x2f066e2813c8ab7 0xf6c18682bf0c6e) (w 0x25cc0e78bcd8666 0x254402881910ab6 0x1834207455b867a 0x25044be863118b2)))))) (q (q (q (q (q (w 0x15c429f8ad5020e 0xb1c15f83db039e 0x1fc43e383a30596 0xa41748b810f82) (w 0x23bc19b8ad11936 0x1b94186830f0622 0xdfc0c8833316d6 0x1354470833d124e)) (q (w 0x2e140b7855b00a2 0xc3415f8bc08747 0x25440c8833313e6 0x156c26a88e10382) (w 0x2e1419e83a310fa 0x27344c743a380a2 0x233a1d1c0510746 0xe8c2618aaf153a))) (q (q (w 0x2f322adc37f0322 0x251c028860d8322 0x6441d184c3155e 0x156e2ad833d06fe) (w 0x2a740288c9d0c19 0x26dc306455b8ab6 0x156e2ad894500a2 0x4e42208a7512e1)) (q (w 0x1dbc3c887d1023a 0xa416582c70ed2 0xc4427b8b05066e 0x1b9c185830d061e) (w 0x246c4a383330dca 0x73c0e581b900a2 0xdfc1d181910ab6 0xd8c7f48d24823b)))) (q (q (q (w 0xddc33e8e071e52 0x239c700875506ea 0x2334184830d0e0a 0x47455789b70666) (w 0x130c028837f0266 0x358a08ec1910746 0x26dc30684a70952 0x1d547008aac8883)) (q (w 0xe8c1bf81910986 0x192c6ef8882894f 0x29dc46886850d3e 0x2c4c5a985770f3e) (w 0x233c53a88d3094e 0x129e1d1805106fe 0x110608e844100a1 0x474199830b094d))) (q (q (w 0x129e22081cf00a2 0x41c33584f911d1 0x1fc42b8853f15aa 0x35845688c9b05d2) (w 0x129c199830d16d6 0x135422081c1039e 0x14419784f1023a 0x1a8c54540518746)) (q (w 0x277c70d411d94f6 0x3b44398857705d3 0x22ea1d1c31f0e66 0x130c1d18441936e) (w 0xe04478898106fe 0xe8e028819111ae 0x58c76882e90e61 0x110418f88711b1a))))) (q (q (q (q (w 0x130c1c088f10746 0x235c278837f1302 0x179a174c19100a2 0x3adc49f43a38992) (w 0x1a1434b897b17e6 0x260434e868f1e96 0x25b2253c19100a2 0xdfc26182e90f5a)) (q (w 0x13e602881911302 0x26042618bed0e5d 0x64402884f91176 0x386c2bb84a68ab7) (w 0x25d42ad868f0d3a 0x1440c8896d1302 0x129c0e7860c894f 0x22ec174833d12aa))) (q (q (w 0xba6028819109f2 0xba2253c1071b69 0x1444c084c3135e 0x28444b940518322) (w 0xba602883d5039e 0x15e43cb86bb1bc1 0x32f227cc995138e 0x1aec3dc855b8b12)) (q (w 0x13e43a945718ea6 0x25cc55887030b72 0xef41df883712d6 0x21f402883d5039e) (w 0x162602889c889f3 0x308a174c4f905d1 0x1aec2ad88dd1e5a 0x1c0c2dc875310ca)))) (q (q (q (w 0x6a44d8881e89f3 0x367427c8aaf05be 0x162447483d50366 0x6a602883cd11ce) (w 0x6a227cc9c912e5 0x6cc2ad41a985d2 0x219447485b907aa 0x1c9c74789c911ce)) (q (w 0x13d20d4c0510352 0xdac0ac8def0a8a 0xb543b887951996 0xf4c08482bd0396) (w 0xd1c1a28cc707aa 0x3bea16ac31300a2 0x1c0c5578e010c6a 0x249c16a88d485d3))) (q (q (w 0x1fb20d4c1a912a2 0xaf40dc81cb039e 0x2b541a583d507a6 0x6a446a811100a2) (w 0x6e618e8e408353 0x21f40728b290675 0xd6a0d4c1a9063a 0x3fcc4b341cb8776)) (q (w 0x12c024905c85ab 0x156e02883d48a8b 0x3caa2d7c7fb0b5d 0x22e2306c4c90b72) (w 0xba44b54635958a 0x263c47783bb0ade 0x18d40998333061a 0x19c410242e99172)))))))) (q (q (q (q (q (q (w 0x13e22b7cb0b0c62 0x1440d4887d05d2 0x3ad454284fa8353 0x2192174c6510802) (w 0x4445928b7d0626 0x13e60c88ec700a2 0x18bc2928429095d 0xba42f9864b10da)) (q (w 0x3c6c3cf8360895f 0x1e5c25788788f2f 0x16e46ce8ce30d56 0x13e443a82810e06) (w 0x218c2e584c30266 0xa060c881a91d8e 0x21e439789991bc9 0xc143cd44af996e))) (q (q (w 0x2b2c7ad852517ea 0x3eea27cc6650992 0x2ec45758bc300ba 0x1a741b08e010786) (w 0x28c42b083fb14ee 0x2bdc27c88751692 0xc7438286650372 0x12bc174886d0992)) (q (w 0x1c140c88ec70986 0x6e614081a9063a 0x30e2257c1a30789 0x27246b844f98d1e) (w 0x130c768873100a2 0x130c399857f0322 0x272c0dc81a90322 0x17aa028c0510372)))) (q (q (q (w 0x20ac36086c7132a 0x2cdc3478c330b6a 0x1c142c58a771036 0x14443081a90502) (w 0x13a42df89f68373 0x6e42c488b28503 0xc3445e405180a2 0x38945b541b98616)) (q (w 0x1440c881a90986 0x1440e0855a80a3 0x6a634e8fac80a3 0x141c1df89a91bc1) (w 0x1c0c2dc8ce3155e 0x13a43dc47978352 0x6b421b851d0dfa 0x1e5c25783c50c1a))) (q (q (w 0xb7c6718f130352 0x2abc2dc87031056 0x1e5e3328af68c1b 0x9b20b5ce5502d5) (w 0x2b8a3cdca47016e 0x1a9c3ea479f899a 0x2ac470a47ad911a 0x3b1c43f47c1812e)) (q (w 0x16242ad89750382 0x1460c880511302 0x406a0c8c2490f49 0xc941bb867f1c0e) (w 0x162607b8cf68ab7 0x19fe07b80e51005 0xab23d2c2251b61 0x1c6c66242ad8442))))) (q (q (q (q (w 0x1fb611782668fab 0x412a3f8c25b1e91 0x1664288482b883e 0x105c5ea48dd820e) (w 0x2fe2470c6650472 0x1bdc3ae49458652 0x263e074802692ab 0x25824cac6990db5)) (q (w 0xe04592499980a2 0x3ab435b49a98626 0xc741ad44ab8956 0x10ac3278632935f) (w 0x7bc7bb8000938f 0x24560cc89149397 0x82e103820b06b5 0x8f44fbc66104dd))) (q (q (w 0x186630c86fe9423 0x23aa518c7250abd 0x263c5274a859446 0x1c1432d8ae4931f) (w 0x1bdc25683629517 0x1a6a1b1c7050eaa 0x94c7f544ad8cc2 0x1d2415f8d5c8d37)) (q (w 0x45c6234a9d8e86 0x23e2556c50d0a16 0x11ec3544aaf81d2 0x147c6af4acb88de) (w 0x2abc82888a295cb 0xda41628744955f 0x1c6c0be42c58732 0x2e245d84399936a)))) (q (q (q (w 0x2a1a585c70506b6 0x3e1a589c2330c02 0x1bec23a4b378af6 0x2cdc6624b53968e) (w 0x5f62e5873902fa 0x29ec268808b1729 0x5f41818d510da6 0x1bcc2ff883f0c4a)) (q (w 0x2a1c34b8b530cc2 0x10ec2e582170e72 0x3ec41d417d90b6 0xdb40aa876694f7) (w 0xf5c17282910eda 0xe1c38a8c6f1812 0x29ec0e489eb1086 0x2d4c42b82230436))) (q (q (w 0x419c10b884d108e 0x215a5a9c5cb10b6 0x2d4c41f822102fa 0xdac0ca874682fb) (w 0x1c140e5439b8736 0x2d4e1928dba8397 0xcda517c709145d 0x5f651c883d02fa)) (q (w 0x376442d87bf0ac2 0x3f044e08fbd07b6 0x2734421884b0392 0x35da426c855109a) (w 0x5f442d4a398ca2 0x21544e688431096 0x5f42c8885a82fb 0x5f63c9884d1076)))))) (q (q (q (q (q (w 0xdfc1c68dbd1081 0x1e4c07d883b1382 0x2134190902e909b 0x1e4c0be883f10aa) (w 0x2df64e0883a82fb 0x1e4c1c389c114f5 0xc7c42688549703 0x213642a8b811086)) (q (w 0xdfc1c689411081 0x210c2888e4b020e 0x10cc42985a1139a 0x20fc0be88550852) (w 0x16842884941909a 0xdfc253850c9703 0x168467f87490dbe 0x190442986fb0d56))) (q (q (w 0x197412d8a2f0c86 0x21543c987390e12 0x21020bec94102fa 0x213441f817d136e) (w 0x129e39486fe82fb 0xdda426c4cd0db1 0x3d5c288494181a6 0x28be0888d811aaa)) (q (w 0x2e16433868f1d81 0x297e10b822114bd 0x2e5602581cd0275 0x33725e0c6bd1c85) (w 0xe5c55b4bcd8e2a 0xfcc1fb8504956f 0x11f400c800f002e 0x2f8e4da873297bb)))) (q (q (q (w 0x3c825fac9cd1109 0xcc2208c4190822 0x34468b44198372 0x19845444bf9827e) (w 0xf7c0f68a4c9513 0x48428c4c0187ce 0x3d046de412189d6 0x1c543744c118cb6)) (q (w 0x12742134c19861a 0x16fc0004037806e 0x1276274851315e6 0x197602f865d04d5) (w 0x28be327842b145d 0x2d041ed83911ad9 0x1a640074af38382 0x1a3c4d14c1b8d1a))) (q (q (w 0x2fcc2d984110e3a 0x14640d98b189347 0x10dc6f686eb1326 0x138c41a89a31dda) (w 0x182c07a885915ca 0x25dc8198cc49327 0x8c467949939326 0xcec1908cf29347)) (q (w 0x257c028885895cb 0x3d625f9c0fb01da 0x30761938253191e 0x3c4623c22d1021) (w 0x216418e833b01c2 0x3a44084c5780a2 0x26ca63fc22d0476 0x4dc083835906fe))))) (q (q (q (q (w 0x216412981c110b2 0x3f407a80e91022 0x241407d887b18fe 0x26cc62b895e9367) (w 0x3f440849b3920a 0x2fc7e2897c98af 0xeb451f826307ce 0x2d141d783b1176a)) (q (w 0x20d401c8811128a 0x293c51d870b1366 0x20d44eb8c6698ff 0x20440688a4b18ee) (w 0x31fc4af8a3b19e6 0xc7419d8039106a 0x160c39949b39366 0x26cc0748c4693af))) (q (q (w 0x26ce18e833b0072 0x5b60b687210ab5 0xaae15582cd0511 0x2eea2adc56b153d) (w 0x25dc43d8ae501ca 0x3a451d8c569497 0x2b9618183de953f 0x1ac25ddc31f168d)) (q (w 0x1e043b085b1073a 0x120420787c70fca 0x110c053810d0046 0x31c45a885d50ab6) (w 0x15ac09e8137144e 0x176413b84b8881f 0x16942ce8acf0e8a 0x20422adc7150e8e)))) (q (q (q (w 0x21640708a3b01e2 0x3a41188c568d63 0x1f9638e8e9e8ec3 0x20462c385771e3e) (w 0x1c7c38e869d1e3d 0x2044623c7330e6e 0x24b2408c97112fa 0x27ac1d48b0713d2)) (q (w 0x202c4bf49e9863e 0x319419d820d19a2 0x26cc469887b12be 0x2a6c12f8b88960f) (w 0xc84405897f0766 0x257c174893b160e 0x20d478f857f0af6 0x26cc469860b06fe))) (w 0x27a44768ed11022 0x2b944be828f0e62 0x202e4be87310d1e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(3,2150175605558407404426254113759277),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,123153825833025),(18,663568504858214719061443706896),(19,99516876472364),(21,3726571090403085459461),(23,8560226109437932511365),(27,125358554259597),(40,5704785945),(42,8560248627436069265541),(45,905319193217540233),(48,900803498022609028),(53,122606016749714),(56,1135028615890337820),(65,8412670130557251231768),(66,1824000733125787664),(73,1139539363417579677),(74,15906586797),(75,95668115996806),(79,837769594772398143),(93,127557375934609),(103,382836206641291283),(130,11073445941),(137,1324114368627269669),(141,60480052568134),(142,9335178528762728587469),(144,9076770979995400216723),(151,819742003801809042),(152,963857191877664914),(162,314468205850267247214774861862),(163,125356808634421),(164,13423091849),(169,15287704142901535907499496604191399952),(180,120409074008211),(181,549710364511261551708943384731),(182,1139515171880231093),(185,4990047236500343923828955613192247),(190,8523404651941750906904),(191,119988322805685196995969042),(195,9335038892430503157900),(196,110513066713241),(197,571991241227771935),(200,2089251613885956403127497076654084),(212,139104999973069),(220,102266795630643),(226,1026937271796375576),(227,436900845800628241),(229,1148520721599053990),(233,71335183439204038474481702),(234,8412616112100734443564),(240,38387896264766051968630826),(242,954832945695694872),(251,116560312827959),(260,16980418761),(261,1107989974220054691),(262,1053968771944571045),(264,118211795673241),(276,486444289992597549),(280,12148121763),(290,139102986108952),(296,8338730058269066559651),(303,1035927981531652258),(316,262463237301822896466661883908),(317,737829794609565677363315097612),(319,102815948365981),(320,5172633493307874108342654270357656),(326,128655344099495),(329,6678451023594197041180),(337,1135007166018084923),(339,6678527593585029709868),(340,102816619552918),(341,1053939631060721826),(342,3984960646213118894125),(343,4990007617582793217391283436707893),(347,54429986775078),(354,572024226845179951),(361,1044961021390299300),(362,71637267491291341035053129),(372,1139548151456899145),(373,842269349196890252),(374,869292046472691846),(378,12953567405),(381,16912957493),(424,105565264224320),(426,99516070445084),(427,8412670159699074383969),(428,104465886920854),(432,1053962173263609884),(433,631421358132398008641660837958),(439,4501271293853754957843),(441,104466155389082),(444,1805986334616305680),(458,14610172621787475927056),(460,9335183027963034075189),(461,572024226845179935),(464,193137991266184148706750873616),(465,1013431976714764489),(484,391847256133115929),(500,89070240825411),(505,887298196832829572),(506,109412279795844),(507,950348591616016516),(508,1022406185653944452),(513,1008905833206194272),(516,1139548160047816861),(518,11953868503918762827780),(519,16617317553994381932070272602304913433),(520,8634058128326315778182),(524,102266795630628),(527,1053968221517553861),(528,71335183677961896250147016),(529,68916889258322026468835528),(530,1026937276696404100),(531,1026937276964839556),(534,179226167279687),(535,179227241021511),(536,12027664489611946131464),(538,14362935495),(539,15436677319),(540,15436792007),(544,139650057355319),(546,9408979008708549238941),(548,62871558931741159854276742),(554,74357535088955371766227094),(564,14942340130748496445506),(565,968378385771675801),(566,923326993851793540),(569,9076622340864584392851),(570,139103590695093),(571,986377388634980484),(572,1058434982672908420),(574,128657491853447),(577,53332622811168),(582,663550369827195340507324743684),(586,16980254925),(590,74357018553099709329178777),(592,71335257428897847452237997),(595,9076856554436439793842),(597,4649079464410648657936),(598,125908041466029),(599,7084410014100092207265),(600,21103644626024374687107802692175020078),(601,139104060407995),(604,2251609940124851391568268228935710),(606,1513254010118275088),(607,1513262256791060496),(609,139105066270805),(616,1008921229187940496),(624,14942268070955837972498),(630,9224480046622621212819),(631,117661972979867),(636,139104127500388),(650,999917878962077846),(653,1144019321196298385),(674,2089281329887582030427580067422217),(679,50033483800605),(685,172880392020404529587778050855211899396128),(686,423386199232077855),(695,1193231442701663504209699769335614898807390212),(696,5172633493308058589295838173069469),(702,128657693253660),(708,6678496062889743712284),(711,15906676780),(715,9298154428528259072029),(717,262472608284899501994368417808),(726,74355948493304298526662741),(727,14757962765303624187934),(728,12913288357382577635358),(736,9408965495708496035974),(737,1008928926708973726),(738,1144037465621479582),(739,1144037465621446814),(740,1144036915530088606),(765,8412580045369557647398),(772,126459139874987),(774,77078356178957523251364022),(779,53332622581777),(780,75566940555438365129195685),(794,16912924852),(795,4228112409),(799,9076870067985174937766),(800,1071984270166769830),(802,1071983719337238694),(811,127008962437270),(814,1040442025982591129),(821,140200283398294),(822,549500184615862322),(831,1144013822027341950),(845,824253850504642696),(856,126455984734232),(858,1648378493627318318),(859,1648386740300103726),(865,1144045712696983726),(925,3557138437),(927,7969961814379738636420),(934,9408969999860027023510),(940,140203706269886),(941,7674638256168789745804),(943,30225580658762185879732228),(944,1035945024431693926),(945,1769950939722170372),(946,222849155601905811259270512644),(947,1787965338231652356),(948,1805979736741134340),(949,14794766178158820032578),(950,1783468336479453200),(951,1842008533760098308),(952,1842015131635269648),(955,3252489),(956,3350793),(957,193141617416327579002919297028),(958,3219725),(960,1751943139087859728),(961,1765453937969971216),(962,14757800630218742456338),(963,212945636025510547506212257796),(964,222855202075917003447540531204),(965,3763523139640452431888),(967,3252503),(969,954846692409614360),(970,3219739),(971,1148557008972677321),(973,8560149529000330535046),(974,83018966941749),(975,129755862401169),(976,139103590375597),(977,3252517),(978,14647169694375189192722),(979,69823350890528),(981,3252519),(982,9335119974268909715500),(984,3350823),(985,3219755),(986,609133602681357536389220491319),(987,139103321939996),(988,9224480051020600803506),(989,33551602663466231138893870),(990,139103590695045),(991,132044846312885652373828300879791919439890),(992,77078245480457787938046086),(993,7084324398970008150066),(994,89070240825423),(996,3252549),(997,792724803009552434),(999,3252551),(1001,1148555356886458502),(1002,140204712960220),(1003,14610298737421724516418),(1004,135252682399907),(1005,14647120165776485146642),(1006,15053020595190753755202),(1010,2072811),(1011,3187055),(1012,3219805),(1013,14499618272979467206722),(1014,1044961019443855523),(1015,9076798001593970114583),(1016,140203236311223),(1018,900808995714924616),(1022,774708206148550700),(1025,1144003375592931454),(1028,1026909785281298532),(1029,619039541031648153447460282413),(1031,729668911339962396),(1032,15435874400),(1033,963859390498111574),(1035,954852191243370580),(1039,837765198806908986),(1042,126456052408487),(1045,70730720768154582065520845),(1046,810737003167514676),(1048,1139548159443837101),(1060,729666712316706840),(1062,1071984268153323665),(1063,1139548708125474840),(1077,864780198695960640),(1079,8449581680389965529241),(1080,1139515171880214682),(1093,819744202422255670),(1095,486444290798067748),(1107,138549337931908),(1109,77078245480459432440274966),(1110,7822243745500931227794),(1121,1126002723126517919),(1123,76473782494107425654079540),(1124,571991241496305699),(1134,122605680648262),(1136,125908377215149),(1137,9076798001594171441305),(1146,1139532766214004890),(1148,864790645331607616),(1149,572010484829167638),(1158,1139531664889217068),(1159,1053962173800874068),(1160,89070643503128),(1162,427876053152079903),(1164,139102516633757),(1166,172883715272957970601425180759861584084996),(1168,135802438246554),(1170,549497985189953586),(1172,1148524020402372762),(1174,619040748924423076706566578330),(1175,7416487432919978786868),(1176,1148555358832754760),(1184,1126004372998078611),(1185,19949268479188367631859716),(1186,1108003718585311379),(1188,90716622331972),(1189,15089873544343584096289),(1191,9335160511064274591925),(1193,7010587004609114628248),(1194,9408947493956987895987),(1195,463922444504809545),(1217,12148162597),(1218,8449599696438547857609),(1219,436899197472735261),(1220,436893149487693853),(1221,423386197889835030),(1222,436896996973273119),(1223,117110270763052),(1224,127005875372168),(1225,5132019150152138785796162760122470),(1226,1044961021591658672),(1227,12148162733),(1228,138552692711449),(1229,2877912777172151681040),(1230,130857723289773),(1231,3691421732),(1232,11878801470),(1233,1035927431708196892),(1234,262470492037476332791580999684),(1235,144296506903552030783294527351347000524804),(1236,391848905669009433),(1237,16980590821),(1238,30528254934611600903225360),(1239,1107989974220185766),(1240,864796144299327633),(1241,126456119599206),(1242,16980598910),(1243,450613),(1244,77077212341178725563400278),(1245,3959857188),(1246,9408740302525538148403),(1247,1764762774112797123438590556241924),(1248,53330676531229),(1249,105009870544925),(1250,574457375023249633394255765602),(1251,463924643527991334),(1252,53330676531225),(1253,9371729704300569567366),(1254,483381),(1255,127554490146961),(1256,13221142610),(1257,127556302192804),(1258,127556302176295),(1259,139104999973077),(1260,106115624181920),(1261,1787965339506991108),(1262,55528894382125),(1263,1067482317055287474),(1264,11073396786),(1265,128106527227976),(1266,193140409191569816914415919108),(1267,106115624067225),(1268,619041656651832484551779066028),(1269,12550840484),(1270,9076798002144061595846),(1271,1044931882184147077),(1272,1139548160517644445),(1273,35737349365785),(1274,572010485164728352),(1275,125905893884040),(1276,1108016365720871078),(1277,64685390518142605898989654),(1278,9335160513813053661347),(1279,436900847075991581),(1280,436900846606229533),(1281,9076770979996407218326),(1282,69823350890544),(1283,17114833132),(1284,139104999874717),(1285,9076761955202818662552),(1286,262470492037476332792386404368),(1287,572024229194063927),(1288,125906229526664),(1289,130857454665921),(1290,1031434827734499481),(1291,130857723297985),(1292,8302007716801951219848),(1293,837758600931737658),(1294,900819442350571592),(1295,8449631219982644854916),(1296,954858789118541908),(1297,56631627382820),(1298,9335119974269178839068),(1299,53332018757661),(1300,139105000005805),(1301,11878793260),(1302,869294245496012936),(1303,9408303396187145691161),(1304,9408839397670125191322),(1305,3984965149814423920645),(1306,16980590765),(1307,12148048035),(1308,486444289992597540),(1309,1482915),(1310,70126110063690805182267524),(1311,106114751643782),(1312,8560190076241860485272),(1313,869295345141858454),(1314,9076622340864248823952),(1315,105015240040582),(1316,104465886896278),(1317,1035927426943451164),(1318,869299743993495686),(1319,12282405028),(1320,34088551882790),(1321,1008905833407463520),(1322,986391134744920196),(1323,574469467638996418572978274436),(1324,1148555359906439351),(1325,1139548709467193402),(1326,1139515171880190106),(1327,8559901795280186941477),(1328,135252212474006),(1329,8560320698775009566884),(1330,8412580045369423429668),(1331,12953452703),(1332,1044941228570157192),(1333,77076917049169904617586839),(1334,855786745819775126),(1335,8523368657784919367830),(1336,9076856556085707235506),(1337,128105184821300),(1338,140204712976574),(1339,140204713017564),(1340,436895895246839834),(1341,959366236633006104),(1342,1148518522240098454),(1343,127555496943752),(1344,139103791874221),(1345,77078356178969066444955680),(1346,8412553023771659157540),(1347,139103590695076),(1348,139103590695085),(1349,140203236540599),(1350,1044961019913592968),(1351,6174761045),(1352,15369347208),(1353,127555094233224),(1354,74355948493304302486552710),(1355,1107991623756079254),(1356,127555161317512),(1357,1148524020670529670),(1358,2576138394885039722830921868754960),(1359,126458132865126),(1360,55529297059885),(1361,97318390186118),(1362,572024229395619902),(1363,114905475416096),(1364,16845856894),(1365,127006345191587),(1366,252568180981081323446043262992),(1367,117110874611776),(1368,1148522920890466438),(1369,12550840493),(1370,1126002723462176941),(1371,534855084482621869633850269751),(1372,8523395679382683590806),(1373,9335178536459846762674),(1374,8707908163813708046537),(1375,1044940128723001480),(1376,10404346509174138716187),(1377,125357748199527),(1378,16912924725),(1379,1040457420286083208),(1380,69822948237334),(1381,1135037413527871660),(1382,69825297104947),(1383,571991241496346666),(1384,5704810549),(1385,468414498119122961),(1386,51682885672982),(1387,139653010940059),(1388,499958389490360388),(1389,105563384447028),(1390,9408979025753059868850),(1391,572010485164548127),(1392,486445941273698340),(1393,129756332368048),(1394,1581246),(1395,1062978720045375689),(1396,129208187396292),(1397,11879563398),(1398,129757876101283),(1399,990912329042010308),(1400,76473634730982207393046662),(1401,38386272762113288078336025),(1402,1139541563380924624),(1403,1148557008972873936),(1404,1044961022799683717),(1405,1040457422299799716),(1406,8449599696438547857613),(1407,797232802361991302),(1408,1004400035360940166),(1409,1044961022799298693),(1410,311984466277949306299178270736),(1412,1126006022265561242),(1413,9408744801734233473158),(1414,57430876315712655801376914),(1415,9076838541684915880082),(1416,1040457422434017446),(1417,139103590326435),(1418,968374537145335961),(1419,1107988324952621200),(1420,10133700633),(1421,8560320698774203957381),(1422,1139539363417989216),(1423,129757943038145),(1424,968378386040152217),(1425,139650460008501),(1426,391847256133091353),(1427,129757876101284),(1428,138550613155986),(1429,999917878962077875),(1430,55531511914569),(1431,55531176370249),(1432,1004356049392238624),(1433,468429892288544804),(1434,454916894383218717),(1435,9335106465120168116248),(1436,436901396898586646),(1437,7969961829224420925593),(1438,486445941273698372),(1439,50583374045252),(1440,35738288889881),(1441,53330676416541),(1442,118209782268051),(1443,15369412786),(1444,6174728277),(1445,50583239565348),(1446,486445391383535689),(1447,1582191373794443236556237485244420),(1448,8255144021),(1449,1040435980078080166),(1450,123155570753588),(1451,16577372324),(1452,21103644608691702278857179956028620816),(1453,1130507972357013670),(1454,35738087776288),(1455,9335110974766774091947),(1456,55531042054180),(1457,1112510068736827588),(1458,30240126844950),(1459,76473782453511249480925252),(1460,9194176537),(1461,6174711861),(1462,995381289220677764),(1463,4021867639112643133484),(1464,139104999932109),(1465,139104798605517),(1466,140203236540614),(1467,30238247641096),(1468,12147990552),(1469,1044945626281066649),(1470,5756068751471416950808),(1471,105014568083506),(1472,572010484829044758),(1473,53332421566534),(1474,9335119975917640220700),(1475,1044945626281066641),(1476,13490241681),(1477,127006143783075),(1478,842269898952695948),(1479,499958389288804420),(1480,131403183644834),(1481,9224389968582155886770),(1482,436889297707253777),(1483,1031445275377049801),(1484,12953567392),(1485,140203236565190),(1486,1062977070240997552),(1487,125909249663177),(1488,47834460635158),(1489,116560380502100),(1490,129208187396260),(1491,15772459172),(1492,463918596079820822),(1493,12953321617),(1494,7969961814378463568008),(1495,963875879548264512),(1496,1148522920622030982),(1497,842273747243393177),(1498,869299743725060230),(1499,8560284664479895593158),(1500,9076793500193768792262),(1501,15369461941),(1502,1107989974220161199),(1503,8560262142083443769353),(1504,1148553160413372599),(1505,1148544912062808209),(1506,995415926924337330),(1507,584368453558938537349526339626),(1508,127558718357677),(1509,1071983720276877478),(1510,69826370822199),(1511,7969885235041178214486),(1512,29319919527919614859747397),(1513,314468810017979606455774724112),(1514,1044961020786090148),(1515,123157516910645),(1516,130856716443824),(1517,140203504656567),(1518,8634067138275356352716),(1519,8191327264457341984921),(1520,963869837133758550),(1521,16980344958),(1522,138550613131292),(1523,1148553159742546110),(1524,9335106465118356217914),(1525,968378385771675807),(1526,14831755317),(1527,547232368000786663275567980689),(1528,1126004372998037667),(1529,1035927430634455105),(1530,102266124541996),(1531,105565599039541),(1532,12215132311),(1533,116558500888628),(1534,8449410519962276364451),(1535,9408965512754617630815),(1536,869297544232116358),(1537,869285998554652805),(1538,423386199433338905),(1539,8781695141208057897161),(1540,292768063659679761),(1541,495453140528439334),(1542,59380540940324),(1543,3286111874179291240596150509764612),(1544,127006345191600),(1545,139650124685438),(1546,70126147164364328548991108),(1547,50583239729157),(1548,572011034249224245),(1549,130307497607301),(1550,9408663733091710558361),(1551,2251600032976984778332598683672619),(1552,76775202215699644771213341),(1553,1053962173263855674),(1554,1139531664486514732),(1555,138554170360012),(1556,16118471640268921975052724639839272978),(1557,1053962173263740972),(1558,1053962173263904832),(1559,1135006623913361540),(1560,139650191573045),(1561,1053962173263806516),(1562,139102986338356),(1563,6174711827),(1564,1139541013557887076),(1565,139104127500332),(1566,3800295016303744548899),(1567,314468810091802611547631894544),(1568,16980345005),(1569,468429892288585764),(1570,463926291855884326),(1571,139103657754726),(1572,314468810091802614296880889902),(1573,123314344747336099095494722),(1574,8560320698774204096645),(1575,572010484828979259),(1576,53332018872349),(1577,32039744327098153717481476),(1578,1053962173263822902),(1579,8486461640143698804838),(1580,463922444504834121),(1581,572010484829003835),(1582,9335119980317432512564),(1583,14610393306415957008400),(1584,9335119974269178806296),(1585,53332153114653),(1588,869295345007591558),(1589,571992890763616281),(1590,1062976521022054601),(1591,69825498406943),(1592,6510305365),(1593,8117288055794293727372),(1594,954862087989035154),(1595,106115154313350),(1596,69825297129531),(1597,4706034071859358215387355275894882),(1598,1139548160517693653),(1600,235228555994759614008261795844),(1601,69827175915551),(1602,99516003090456),(1604,1787965339506868228),(1605,6376087637),(1609,696387),(1610,12913153249393488076830),(1611,1328598176239861764),(1612,38387933104198907553398812),(1613,5704925261),(1614,6510207008),(1615,75566940325728392431321220),(1617,102266796236867),(1619,16980345037),(1622,32644834507279763174400009),(1623,14462819353826146312208),(1624,53330676416537),(1626,1139548708125704244),(1627,1139541008322428956),(1628,139104126533676),(1629,1139541009933041716),(1631,1139541012483932224),(1632,139105067180132),(1633,1139548708125802560),(1634,139105000005852),(1635,32439284260889),(1636,549473243359535130),(1640,1148542164492017842),(1641,6174711875),(1642,99517815881782),(1643,140204712829085),(1644,1008905833205727260),(1645,571991241227903023),(1648,1071983718397567139),(1649,140204243247326),(1650,3837386685926659637270),(1651,486447590608248900),(1652,549493036313624595),(1653,549493036313698323),(1654,99516675235924),(1655,53332488216599),(1658,76774906833566600851537992),(1660,3984965149814021595204),(1661,12953428128),(1662,7969961801734012739720),(1663,572024230268117079),(1664,631424986975536369779744694342),(1665,8449568162991530254470),(1666,1769950941131726852),(1667,980480551153514194351503556624),(1668,887309743919513732),(1670,25390246441303525124358148),(1671,8043699253277296402579),(1672,4685968438514153873433),(1673,68916889258320926755881160),(1674,60480119693379),(1676,609131789255712046175146475545),(1677,9335119974269716103252),(1678,38387305919409498479984711),(1679,139100771557460),(1680,571992890495377430),(1681,138550948388987),(1682,128654404575399),(1684,55528894382085),(1685,1148555360443162791),(1686,53330676531231),(1687,53330676473887),(1688,139102516625466),(1690,8191327264457341788313),(1691,16980443365),(1692,53328260309014),(1693,572010485164728400),(1694,16980345051),(1695,102261359853621),(1696,959368987359330362),(1697,16980476139),(1698,106115154288774),(1699,16980476115),(1700,139104999923925),(1701,16980336853),(1702,4058752127208774099017),(1703,75565907348601459046580370),(1705,4685909891718998056985),(1706,4058752127208035762198),(1707,10256772556582583205911),(1708,1139548155215544344),(1709,999917878962077719),(1710,314473947325474125028840947728),(1711,990910679707459780),(1712,1736771),(1713,51682885673030),(1714,74356907868128918665347224),(1715,69825498669118),(1716,9335106469518751998149),(1717,71939794175231499683070152),(1719,15570616453),(1720,9335119977568653639776),(1721,2576128490155799620174094575067152),(1723,486445941139087396),(1724,9335106465116410019864),(1725,23576488691419069599055876),(1726,16980476091),(1728,391851654649405465),(1729,99517815881786),(1731,4990007617582793537179848369430674),(1732,14462814860124271362078),(1733,954862637879017556),(1735,29140413898787),(1736,8560226109437932765329),(1738,130855843995824),(1739,100065826226228),(1740,53332622319625),(1741,140204511649951),(1743,106114684526745),(1744,109963310735432),(1745,869290396399935622),(1746,1108014716520554662),(1747,129208120172745),(1749,139103724937412),(1750,17114833116),(1751,1112518865903722669),(1753,468429891147571236),(1754,1040435979809603734),(1755,1044945626281050265),(1756,55531042054197),(1758,127006345191602),(1759,468430992672432175),(1760,14610258206123582955552),(1761,7969817686545936883848),(1763,53332018634781),(1764,8375812720143709257879),(1765,887266307975061540),(1767,1148555359705112759),(1768,16980475997),(1769,6778429485),(1770,436899745752399889),(1771,4460688068078809726915169061851819083729092626),(1772,572010485097168925),(1773,55529028624429),(1774,486445941139349572),(1775,486445941139087405),(1777,15369412771),(1779,202679577364086801),(1780,16845996219),(1781,75565981279679744934830142),(1784,9076838541684244783250),(1785,127554490237073),(1786,9335178528212838416584),(1787,1026937276964839561),(1788,972865490711134341),(1789,463926291520135173),(1790,127005875265686),(1791,1148553159809654974),(1793,40134322102277),(1794,74357719596934553291792550),(1795,117658147291287),(1796,16980418724),(1797,905319193620234374),(1798,1144045712898310318),(1799,572010483352526877),(1800,572024229395415071),(1801,970583378695953346030840692752),(1803,1148555360443310255),(1804,106115422937264),(1805,1144042962843959422),(1806,66498890031626628634001542),(1808,1067478470241067140),(1811,1026920231715242012),(1812,1031448573777617077),(1814,1044961019443609733),(1815,125907571703941),(1816,572024229798092847),(1817,119988322805685196995837956),(1818,127005875388566),(1819,1031438677367636101),(1821,127554959843461),(1822,127555161342085),(1823,140200014921903),(1824,135252212596871),(1825,1148553160883134647),(1826,1076489519128772784),(1827,116561924391109),(1828,1107986125593821343),(1830,262473817026211141840735059986),(1831,463926292795432998),(1832,32946327961800136819097604),(1833,436899746289295377),(1835,36876296268389996135145517),(1836,1108016365787996323),(1837,127558718242949),(1839,1044931881580241029),(1840,1044941227429077125),(1841,65965413987461547400737329301910863876),(1842,12214255644),(1843,125907034874022),(1844,135252481073327),(1845,8560190061397178253444),(1846,64986884071755370049175686),(1847,8191322751510859112615),(1848,121502813560905),(1849,139105000055013),(1850,1107991623756079270),(1851,1044945627421900945),(1852,127008962560183),(1853,3579091706258489786385),(1854,3837377684774920298501),(1855,436896996301971481),(1856,139105000054957),(1857,119989614221898740826284083),(1858,74659729681894429093560452),(1859,463926292661215268),(1860,9335164947036621152329),(1862,119687235161515096971542558),(1863,140204578537530),(1864,1139540462795399294),(1865,129208119943341),(1866,436884901942714397),(1867,15906676954),(1869,12483076149),(1870,212949262803023434589264822288),(1871,16980590827),(1872,986392784549593245),(1873,16980345019),(1875,1581216),(1876,1148553160145223870),(1877,140200685863046),(1879,69827176415279),(1881,16980467932),(1883,59380406591561),(1884,1148547663123841200),(1887,130857454641328),(1889,14160724053),(1890,139102985896021),(1892,869297544165146778),(1893,1139536614504374429),(1894,9335106465120168362038),(1895,69822948237350),(1896,16980590797),(1898,15369429173),(1899,35738087776304),(1900,486445391383273517),(1901,1107988324952621206),(1902,16980222109),(1903,69823350923296),(1904,1139539363417989148),(1905,90716957892709),(1906,3579082728196762968068),(1907,1107991623756079127),(1908,3800484189480675581997),(1909,74357461333496025029214354),(1910,626473226154834541713504747720),(1911,990910679573217413),(1913,15053110669932885622814),(1914,1062977069368344687),(1915,436884899660742664),(1916,9335106465120168443968),(1918,4058752127208773902383),(1919,193138595729071435273348448260),(1920,9408965512754617884891),(1921,76473192162263870943240276),(1922,9335047913369357680668),(1923,139102516387966),(1924,12752183431),(1926,1108004270019068039),(1927,1148542163887808695),(1928,1053962173263970376),(1930,972888033719361672),(1931,9224480048271284650147),(1932,628940038847004806276113907838),(1934,1148557008570065101),(1935,1053968771273293926),(1937,70730277996751719241498825),(1938,436895895246839833),(1940,1053962173935091798),(1943,9224480046622352752787),(1944,76776124651994072762384510),(1945,9372085528807870210174),(1946,70730720768154582065520804),(1947,855784545118765200),(1948,127008962437299),(1949,1148520721598955670),(1951,9224412494277075681463),(1955,1148557006153900166),(1958,1144045712696983723),(1959,7969853718641088053381),(1960,8560081975006120378393),(1961,127558852468869),(1962,140203706007647),(1964,1148518522240049296),(1965,77076953924640905016508550),(1966,1044962120432017571),(1967,9335083949869669654692),(1968,1071986469257224337),(1969,130857723297937),(1970,9076622340864584482952),(1971,1040432129840840838),(1972,1053967671761666148),(1973,7822320263809481760790),(1974,1053962173263577112),(1975,12818325536),(1976,8228112653018759348398),(1977,50583239434245),(1978,140203706245335),(1979,869290396399902854),(1980,42208120937321059761590064915854639254),(1981,1148522371134759059),(1983,1062977069368483985),(1984,127006345191574),(1985,69823841719803698333499526),(1986,1044961022799282309),(1988,14831771733),(1989,12282405037),(1990,9372085514511668535461),(1991,139102985338924),(1992,75566940483364826897465478),(1994,963859391236481110),(1995,138549338022041),(1997,123157785346101),(1998,130299040931876),(1999,9335092958719265833160),(2000,89070979194932),(2002,837758600931737653),(2005,100617461899308),(2007,572010483352559645),(2008,609135718301478805002182140038),(2010,1044945075854147736),(2011,1044935730676400291),(2012,572010484829167686),(2014,69825498456095),(2015,905324141422559366),(2016,434195),(2017,14610172622886114959389),(2019,237708063994631475549702422552),(2020,117660227125301),(2021,9335178526562430001284),(2025,59380608049219),(2027,125356808290357),(2028,237713202408993703785947955224),(2029,139103321940125),(2035,9335119983066211582004),(2036,139103322087597),(2037,779214005940240520),(2038,1139548708125507612),(2039,9335183035111336116296),(2040,76473302901284455144849452),(2042,1067479570826682530),(2043,8449581680390435315910),(2044,7379400247656378327068),(2045,16980074669),(2046,76776124651994073097543806),(2047,64683877601354501627150358),(2048,163424406938748711977296740356),(2049,83018967064646),(2050,14499438113599665651716),(2051,117656267792451),(2052,1416248422593385538386665881712020217504440336),(2054,102816485154860),(2055,571991241227755547),(2056,783714856385847430),(2057,534852968530387177594783252633),(2058,8560320698774942449828),(2060,1787968635558502404),(2061,9334908288042853114006),(2062,3837386685926861209608),(2063,110512731111560),(2066,64987585048016421076328506),(2069,69825297104949),(2071,959366237305110552),(2075,102266661806138),(2076,887299847174111366),(2078,99516809453652),(2079,66498890031626627358892166),(2080,6752080344761529720905),(2081,6752080344761731047497),(2082,138552760770722),(2083,1008923425392271456),(2084,9076816018191502762162),(2086,29017208394613596604317712),(2090,1139548709266825312),(2092,8449568162992671309958),(2093,1139513516572262432),(2094,2089281327771814240621441486815236),(2095,968378385771700377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480438 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec0e182c50ab5 0x3c7c47685930626 0x1c7c38e8721136a 0xdfc491880b0e1e) (w 0x25f44d988d315ca 0x156e2b086b11022 0x156e2ad8c4712f9 0x1b9c1a282471459)) (q (w 0x234c09e84f5008e 0x202e0e1856b1366 0x20d638f871d1e3d 0x1cc42bb86951e3d) (w 0x25c47f488350e66 0x268c3b0895f1016 0xdfc4be855b1132 0x40522adc6b115ca))) (q (q (w 0x315a3b0c33b0df6 0x20d2405cde301d2 0x1a5c39887370b0e 0x156c4bb883592fa) (w 0x248c73f840e9133 0x22644b881c3129a 0x292c35889b311a6 0x156c4bb880b12be)) (q (w 0x1ac63768ea88ab7 0x6d608681b5026d 0x4dc31b818f1315 0x554067418f821a) (w 0x22c04881f49017 0x6ae0d585c29133 0x24124d1c715141d 0x270443d855b17e6)))) (q (q (q (w 0x26cc46988ed0702 0x264a507c55b120a 0x216459289690a3e 0x160c1c0831301ea) (w 0x24144d988d312fa 0x20d44b849938ab6 0x13243cb4835941e 0x3c7c27984011276)) (q (w 0xe8a525c5610aee 0xba449d43a38a62 0x1a3c78f85b50746 0x25a426a8a4b14ee) (w 0x25fc261860d0352 0x216441a89770106 0x25c44c9895f00a2 0x26cc476897d141e))) (q (q (w 0x1762041c55b120a 0x3f6c4be41a98916 0x3846a742e98106 0x1cc42bb8f1f0cf6) (w 0xc7c1748ea31da2 0x2164041897d0e42 0x241454f895f00a2 0x270c43d42e98ab6)) (q (w 0x1a3c78f857f178a 0x25c46d68ed10e62 0x1440f2897f05d2 0x25f43908a9f12be) (w 0x156c4828083063e 0x20c4db88b68107 0x2940108efe85d3 0x4f41ea83db032e))))) (q (q (q (q (w 0xe8e19b81cf026e 0x2a0a245c3bb1641 0x27041bf897d0e36 0x234c382887b0392) (w 0x2734476455b85d2 0x6aa306c083116e 0x29743ab8ea11642 0xeec39383250e0a)) (q (w 0x172c2ad860d12fa 0x21620d5c2e911a6 0x25fc0d5855b8746 0x20c45b894d1246) (w 0x1ce4000855a8357 0x172c4a689230356 0x6ae04188b7079a 0x38b22adc2530fd9))) (q (q (w 0x3864476460d80a6 0x1b64706879e8fdb 0x20d6266808b0cca 0x20c45b89cd0fd9) (w 0x20e0d589050606 0x20e04182e911a5 0x29720d5c3071499 0x6ac1f342e982be)) (q (w 0x14a45d641ab87c2 0x216601483368fdb 0x14bc437487b95a2 0x22de11c8f5e90df) (w 0x234e1d2832506e9 0x1c1438d83b10ead 0x30dc11289a691db 0x24165a584fb151e)))) (q (q (q (w 0xcda491c2df0d85 0x5fe7e08fc302fe 0x11f2041c0831021 0x2072408cbc513be) (w 0x1440f2493b9e12 0x444a6c81703cb 0x275c4afc0130012 0x21ac4e0801a92d3)) (q (w 0x25a400980110012 0x4c008800910d6 0x272448849699072 0x24435801b0002) (w 0x25a43db80130022 0xdfc1d288370dd6 0x23c40f8f3b1276 0x104021808d010e))) (q (q (w 0x10c76d47b7903a 0x21c40f87b70082 0x1ede40e808f011a 0x20740048cd51c81) (w 0x206c4e687b69277 0xc0c3e5493b9276 0x1edc021830d007e 0x25a63758a348f97)) (q (w 0x1bac4b8cf9d0e61 0x207449d87090106 0x3b5419d8833042e 0x20dc40e893b0de2) (w 0x11f23e5c7cb1036 0xf1c78449778d1e 0x24ec382808d0f96 0x207404787b706ca)))))) (q (q (q (q (q (w 0x1ede4db881a878f 0x26dc1e347cb878e 0x24ee07a87ca903b 0x16645a48515105d) (w 0x3e844078a010ad6 0x6c022804110d6 0x44004893b102e 0x17524bec32f0026)) (q (w 0x1140208b49179e 0x6cc0f1880f0ad6 0xfc020897d029e 0x2449d88170036) (w 0xf1c3db80130022 0x30140888b389277 0x25fe37a873292fb 0x267c01081fb181d))) (q (q (w 0xd241638ced1036 0x14344c586e709ba 0x4dc40780a30b9a 0x39fc0c7897d0272) (w 0x4c00480110222 0xdfc49040a3878e 0x268c40f86eb1bd6 0x234043808f078e)) (q (w 0xb1e3758732831f 0x158441b897f1e1a 0x25f4051882e92fb 0x244400480110036) (w 0x203a051c0131276 0x4473f8b4919da 0x25f61e380130012 0x280c6b28ec3102d)))) (q (q (q (w 0x4c00480410022 0x264e1e3833d008a 0x171427a8551031d 0x1c0c676883915ae) (w 0x17540e18993101e 0x25f441785150b32 0x23402280410f96 0x244400480110036)) (q (w 0x28e05180131276 0x63e60680290c21 0x1eda3e5c1cd1cf5 0x13c473f880f19da) (w 0x4400d85070a6a 0x4c48880a30012 0x13c4676493b878e 0x70c407897d8026))) (q (q (w 0x199418182689327 0x407a4d3c043007e 0x2084021803f0606 0x4400d81cf1367) (w 0x270e00989110012 0x203c051897d0a75 0x24008801b0386 0x206c4e180131222)) (q (w 0xc0c132497d903a 0x196c2a280829387 0xc0c1ee826d06fe 0xfc4118829027a) (w 0x1484413897d0086 0x244449d882f0146 0x7d22a2c013078e 0x234043854501f6))))) (q (q (q (q (w 0x3a3c38182808a8b 0x441c683811006 0xcf402280130012 0x20ca140c46f078e) (w 0xa041ea4a0f847a 0x24008854510d6 0x24ec417897d0026 0xa042bd88368503)) (q (w 0x151627f80a28503 0x30343428735106d 0x1c1c041823d1066 0x20da525c2170dd6) (w 0x2a0e28e85c51b5a 0x23402280411496 0x151449d882f09c6 0x1140208a829497))) (q (q (w 0x292c5ab84e3011a 0xa0449d882f0a8a 0x15161c689c88503 0x29dc39a86eb1ef1) (w 0x292e04680450082 0x15ec2c68d4308f9 0x24ec41784e31496 0x20646ed883288fb)) (q (w 0x20dc23e869f0d2e 0xa06140881b078e 0x10c01f8a2d13d1 0x35f476888110e42) (w 0x2084390831f0e66 0x2444140881700a2 0x11f600980090022 0x2f3435586651425)))) (q (q (q (w 0x1d4c37e8aba9023 0x130c38189b90a3a 0x2402080111006 0x204441780450026) (w 0x17542ec8599096a 0x20460288821078e 0x11402082c70a39 0x1ba43158082858f)) (q (w 0x1be426986ef1c0a 0x268c3558599058e 0x3b147678715179a 0x11f450d88110ac2) (w 0x25f449d882f0086 0xa0440b80a30a76 0x4400d8911078e 0xb1e41b80130012))) (q (q (w 0x1444108217134d 0xb1c40d83c7133e 0x4414088170a76 0x4c48880a30012) (w 0x14ec02889b28503 0x4c48880a309e2 0x1d143598c0e858f 0x4f419f80490096)) (q (w 0x4c0048011026e 0xf1c18b83150dc2 0x209c38380831326 0x288427185210a3a) (w 0x1042cc85a5058e 0x24008801b008a 0x20bc00989110146 0xa04185881b1276))))))) (q (q (q (q (q (q (w 0x234043808f078e 0x13dc2908a20858f 0x4e40248023104e 0x303c047808d010e) (w 0x1d1c1cf833f0f96 0x4400d82c71d5e 0x4c48880a30012 0x1b9c370893b105e)) (q (w 0xf1c1408317062a 0xc562b08dac858f 0x13d42b08ec5106d 0x24a466b806a88fb) (w 0x73c18a85d480d7 0x24008806b10d6 0x147441b85990026 0x1c0c23e8a2109c6))) (q (q (w 0xc4c40f82c71006 0x20bc14083090dce 0x11402089111276 0xf1c047808d010e) (w 0x4c00480110036 0x1efa140c0f500d7 0x2d0c4c383811f82 0x164440781c91382)) (q (w 0x4c00480110ac2 0x36b41e3898d1052 0x28c291882f0036 0x2443582811036) (w 0x1ac00080130022 0xfc4e142c7906e 0xcc410b82c70086 0xf1c140881b0616)))) (q (q (q (w 0x1ac40e8fa08087 0x240088013101e 0x209c59a8a0e8503 0xcec5a4882f0a52) (w 0x205c140856b0146 0x4400d806b0086 0x1652035c0130012 0x3b1450385bf093e)) (q (w 0x14742cc89a31006 0x205c1e380450082 0x28e00980110012 0x20dc0518b49105d) (w 0x1ac37886fd1b06 0x6c140856b02de 0x440048043102e 0x10e1e387b70026))) (q (q (w 0x3a8c035cac91435 0x13d441b85611d8a 0x4c00480110222 0xf82051c4d5078e) (w 0x3b1439c8ea30796 0x23427a8561106e 0x13541e3833d011e 0x28c40a804303e2)) (q (w 0x3b442bb89768147 0x10c26187310e66 0x28c43581e5106e 0x13c400980090022) (w 0x1042938a188147 0x5bc080403f807e 0x2427880110503 0x10c051882f007e))))) (q (q (q (q (w 0x2ac1fe8430858f 0x12c338813d0fd6 0x14940ac882706e2 0x14543e7879506f2) (w 0xb243fc87f70ff6 0x325408485991916 0x3b3c4d18397179a 0x1041898cc71592)) (q (w 0x32641e3882f008a 0x10c2e588291046 0x207c7ed883682b3 0x23c046808702b2) (w 0x28c417803f1222 0x4c163880f0086 0xfe41080090022 0x147437e86f50ae1))) (q (q (w 0x200c2dc87031372 0x20bc0228041007e 0x203c02181eb0146 0x240088013058e) (w 0x257c41c403f9042 0x205429385150b72 0x28c417803f00a2 0x10c022804109e2)) (q (w 0x1bac4eb8836807f 0x10c271851f1e1a 0x23c046803f1442 0x1ac4da4041810e) (w 0x20dc2c189d71d46 0x4407a89110222 0x10c1e380130012 0x23c046803f1442)))) (q (q (q (w 0x1edc020882f010e 0xdfc1ef4009878e 0x4e313870c8023 0x20a01fc6530105) (w 0x189c21b40419322 0x11631386c28087 0x20a035c6270871 0x180c04140878bfa)) (q (w 0x23e313820c811b 0x20a051c6390105 0x18f404141598d7a 0xb1e3218082841b) (w 0x20a18ac6410105 0x189c12f43c78c8e 0xff6313882484bf 0x20a218c6590105))) (q (q (w 0x1c2404144378caa 0x11f632d80828873 0x20a2b8c7070105 0x96c04145fd8e02) (w 0x180e302808284b7 0x20a302c6b90105 0x10cc041462b8d7e 0x97612e80828867)) (q (w 0x20a12ac2550105 0x96404146398c76 0x18ee537808284b3 0x20a31ecb110105) (w 0x2bb4041464195f6 0x191e67080828c87 0x20a329cc6d0105 0x366c04146559736)))))) (q (q (q (q (q (w 0x196e6d580828cb3 0x20a35cca750105 0x369404146bd964e 0x1b0e6d380828d7f) (w 0x20a380cc070105 0x191404147079be2 0x1c265c580828c8b 0x20a386cab90105)) (q (w 0x3bac04147b79d26 0x1fe658780828f7f 0x20a408caab0105 0x195c041463f8c7e) (w 0x20567a980828caf 0x20a40ccf5d0105 0x3e04041481b9e7e 0x207e7b38082903b))) (q (q (w 0x20a410c99d0105 0x3ce404148239786 0x209e4fc8082904b 0x20a414cdfd0105) (w 0x2b1c041482f9f3e 0x20de6fa80829067 0x20a41cc9fd0105 0x36f404149119cf2)) (q (w 0x24ee71a80829253 0x3fd24afcf830105 0x396404149778c4e 0x261e6da808292fb) (w 0x20a0b9c1730105 0x47404149919796 0x1fc63f88082823b 0x20a4c9ca8b0105)))) (q (q (q (w 0x1974041499d9822 0x5f60be80828cbb 0x20a4d3cb750105 0x2d4c04149b39782) (w 0x182631386088107 0x20d24dcc6271e99 0x189c49148358c4e 0x1b041d987588c4f)) (q (w 0x1d2e2cc874a9247 0xd8a4e1cd870a31 0x96c16343639eaa 0x36424ebc47d0872) (w 0x203a4fcc665099a 0x21ac02888171232 0x3c3c4db888a93fb 0x27f45798803141f))) (q (q (w 0xfdc1fc87c507d2 0x3e94004882d10d6 0x26a440949fd905a 0x286638287031116) (w 0x172c2968b1d17b9 0x31ac07d880e9443 0x335464f871b1006 0x27f44a78a1b1352)) (q (w 0x205c1e683f707f2 0x222a525c00900a2 0xdfc1c681072036 0x31ac1ea81371846) (w 0x11e4676880f0382 0x1444fe846d08ee 0x27f64538009079a 0x292a537cdad1005))))) (q (q (q (q (w 0x152c2d8815d1432 0x3b840ba8137018e 0xde43fd87830f2a 0xf6c15f85d9015a) (w 0x175440183d50336 0x29bc58e81cf0ac2 0x11e4028881713fa 0x57645380090f8a)) (q (w 0x11dc23c8a211299 0x212439c800108da 0x1e5600483cd02ba 0x241fb83f9141d) (w 0x1fee3ca88031f4a 0x222c66a8705193d 0x3d4416494d8012 0x1fee0ae88490ff6))) (q (q (w 0x17524fec5210a25 0x1cda507c5a51906 0x28262c88a091982 0x25a50cc009147d) (w 0x2450f40978012 0x28860048a4c943f 0x2a8a51fc0091601 0x2454a4a4b8012)) (q (w 0x29be0048a9a949b 0x2ec253ac0091561 0x245234a838012 0x2a2e0048bb4948f) (w 0xfda236c00908d9 0x2423c43f78012 0x295e0048a5688f3 0xfe223bc00908ed)))) (q (q (q (w 0x241f943f98012 0xbb600482ec87e7 0x31a252ac00914a9 0x2463b4a8f8012) (w 0x2a6e0048c9e952b 0x342254fc00915d5 0x246d14aa38012 0x2ac60048d449557)) (q (w 0x2bfa55cc0091cd9 0x247554abb8012 0x2b460048f90958f 0x1f4a2e0c0090b81) (w 0x2440f47d38012 0x2b5e0048f76903f 0x3d1a575c0091eb5 0x245784aed8012))) (q (q (w 0x2bee0048fb095e3 0x3efa4afc00912bd 0x2470e4aff8012 0x2c1e0048e0a9603) (w 0x1122587c0091a05 0x2481f44498012 0x2c9e00490589623 0x1e6a3e0c0090f81)) (q (w 0x24600479b8012 0x2d4e00490389673 0x2c2a55bc009156d 0x248084b0b8012) (w 0x1046004841096af 0x6aa4e5c0091395 0x15c437f40098012 0xa0c12841ab89c6)))))))) (q (q (q (q (q (q (q (w 0x2f404b42518656 0x2f61f082cf0342 0x19725bac1111591 0xc1c545465d84b6) (w 0xeb456b4b8b87ce 0x2e6e1818a9507be 0x24da5d6c2cd1575 0x17d4200860f178e)) (q (w 0x241427d8b5104e2 0x310434f85610566 0x38244b78221112a 0x246c4a3899f042e) (w 0x28841bb460f8606 0x6b40d083e2920b 0x3e6a5dac12f1763 0x183c4678bc19c32))) (q (q (w 0x183e4ad89730606 0xf125e1cdd11695 0x6c453a82d11506 0x1d543a986d31ec6) (w 0x23a21e2c15908fa 0xc2c18688cf0916 0x25d402888550666 0x25944ad8901003e)) (q (w 0x256c39b85611692 0x29d454f88228917 0x192c49b86b90cb2 0x8844748d77111e) (w 0x1a5c44a896f1542 0x256c00f89750d3e 0x24041cc848b0d0a 0xf5200fc9730c1e)))) (q (q (q (w 0x411a1ccc385036e 0x26ec474448b8e12 0x1a5c4b782211232 0x2bcc0be460f912a) (w 0x36b435cc9750002 0x1a3c58e860f10ee 0x183e1e6891b128e 0x1ae4447c5fd0789)) (q (w 0x2c742c8871d10ee 0x183c1e6891b128e 0x273452d87348d73 0x223a307c60f0d72) (w 0x122c7cd46b98e36 0x246c4a38af310ee 0x1ae44ba800102fa 0xf3400f860f0d3e))) (q (q (w 0x1c844f8417d92e6 0x36fc1e9448b91d2 0x17cc1cc89ad0706 0xe667fd8f9a8707) (w 0x215448d894715e5 0x1aec5738d6a8c1f 0x1f5478e8b1d15ee 0x223e4ba86970cc2)) (q (w 0x183c4478dd312dd 0x3a7a307c399112a 0x1a146bb48cf8e42 0x192c4678b1d14ee) (w 0x1ce4447896f0442 0x22541e6860f0002 0x25ba000cf9b0732 0x183e34286971db2))))) (q (q (q (q (w 0x21dc30789cd0915 0x5f41cc88950002 0x390a000c01f12e6 0x4154398401f8e0a) (w 0x325a0bec69f1882 0x3b3c564824f0212 0x4e40df8b4e8733 0x18143694139827a)) (q (w 0x122e23e83030d1e 0x1fe2307c69315cd 0x10e412d881b09ce 0x21de20b865a9037) (w 0x2f02447cb1d1e45 0x2aea44ac9010606 0xe9458483e105de 0x2f5a177c7211c32))) (q (q (w 0x6a000c001112a 0x22ca00dc0e901fa 0x11f2201c0010806 0x294c7308c0304be) (w 0x5bc00d88ad0202 0x22cc51d840319b2 0x2e2449b48958002 0xf2a467c25f1d0e)) (q (w 0x1a746b8815902d2 0x233c23e86db1426 0x233e04b830307be 0x3e3449b8e8906bd) (w 0x233c576881f106a 0x3444cb833b042e 0x28444b788950646 0x68c04b80b7017e)))) (q (q (q (w 0xc0c1f383df1132 0x256c66c816f0806 0x44598a3b0036 0x6c459440392e6) (w 0x2154028895b0002 0x22cc51d84031202 0x148431d401b8002 0x215623e83148807)) (q (w 0x10a435582470c5a 0xe346c08d110696 0x45aa434b8222 0x5643a940018036) (w 0x225634b86bc8037 0x34da44cc4330241 0x21c37f48b3807e 0x23a630083f8919f))) (q (q (w 0x8bc11f80e314ad 0x1ada480c05f161e 0x8bc5a9491b8596 0x29c45d2861d09ce) (w 0x24de330868d0bfe 0xc0c5c48a8b1339 0x17c21a494784b6 0x2ce24adc7f1103e)) (q (w 0x7b453749658606 0x2c6a4b7cac707be 0x198460a49738cc6 0x294e35583c692eb) (w 0x144c3ac804302b1 0x95423e89d294b7 0x197c5314a71845a 0x2b9e21c8e749577)))))) (q (q (q (q (q (w 0x36da239c32908e5 0x47c3354af78cca 0x15c42198d64961f 0x6840cf8a6c963b) (w 0x1e7c7ce882294db 0x2ce60478cd09047 0xe8e0e78c9d0745 0x18dc7084b55924e)) (q (w 0x366475783a09783 0x2f043c385a1154a 0x26dc370830f0042 0x70c199813d066e) (w 0xe867e08d39139a 0x3cc20b9c39702e5 0x1a5676887330d2a 0x34da5bdc30316f5))) (q (q (w 0x14bc4804bc18cc2 0x2f1e2b087d49203 0xb1e2b88433058d 0x6400b800f0f89) (w 0x2bd63028af48f8b 0x2295c52b0001 0x160c00041eb83d6 0x14b629680008b07)) (q (w 0x22edc5db0001 0x7a4000458b8b16 0x16162c2800083d3 0x22c3c5870001) (w 0x131400045818b02 0x16e62dc8000898b 0x22dac5b50001 0x16f400045b78b6e)))) (q (q (q (w 0x16ee2dd80008b7b 0x22eec5dd0001 0x132400045df8bbe 0x132e26580008993) (w 0x2267c4cf0001 0x179400045e18bc2 0x14c629880008bcb 0x2292c5250001)) (q (w 0x147c00045278a4e 0x7c60f880008a3f 0x22f1c5e30001 0x15dc00045758aea) (w 0x15e62bc80008aef 0x22d9c5b30001 0x77400041df83be 0x7660ec800083bb))) (q (q (w 0x20f9c1f30001 0x17bc00041ef83de 0x179e2f380008bdf 0x22f4c5e90001) (w 0x17b400045eb8bd6 0x171e2e585c68003 0x17122e1c5cb0b85 0x172c26845c58b96)) (q (w 0x14e62e5853889a3 0x7d22cac5cb0b29 0x172c29a41f58b96 0x14ee2e5853a8a6b) (w 0x3c12299c5cb0a65 0x19845e445cb8b06 0x272e04589ca8bdb 0x29b244cc5291131))))) (q (q (q (q (w 0x19945bd4a6d8346 0x1126044844896f7 0x20aa447c52b111d 0x6340c5482b88de) (w 0x63638a839a8317 0x103a162c7150589 0x142b7439b8386 0x286431586d8800b)) (q (w 0x6940f9840f812e 0x1cca2b7c5e70bde 0x16e43a94bc98b06 0x3b442bb87c49797) (w 0x161c6534bcf8e66 0x1f945e7871f0f8a 0x17442b08ca6979f 0x129438e871f0f8a))) (q (q (w 0x15842e847c58952 0x2f3c25287c50e66 0x124400744a58952 0xb1a254c46108be) (w 0x2f7a163c60304aa 0x132436d47c58b72 0x3bb43778752979f 0x179c26486970d8e)) (q (w 0x161c39b4bd78b06 0x17a405f85e697bb 0x300621989fc97e7 0x2af621b80871579) (w 0x2e92252c4a512a1 0x104422c4951847a 0x14ac2d984330d86 0x149422c4c038992)))) (q (q (q (w 0x16f43ac4c078866 0x132c0f98000981f 0x311e36080969823 0x315e41e8051110d) (w 0x116a607c6c9181d 0xd044e3445b8996 0x1a5c30e44cb8dca 0x1c7c20f86f30cc2)) (q (w 0x3c3ca4c658e3a 0x1e5661680170032 0x2a2a633c6f3150d 0x198430e4c6983e6) (w 0x187424c873698d7 0x126633086970de6 0x5c00c8b5318d5 0x319c38f871d0de6))) (q (q (w 0x96c4134c678d2e 0x96c5a28434904f 0x12646334c6b9222 0x319e26285ee8933) (w 0x2c120a9c4a502a5 0x12945a74b05894a 0x1db6252876c969f 0x1e023ebc4a50fad)) (q (w 0x12940424781894a 0x1e0e2528782810b 0x1dc21bcc4a506f1 0x12943ee4771894a) (w 0x1fae25287ea8fbb 0x11a23b5c4a50ed5 0x12945064469894a 0x31b62528cae941b))))))) (q (q (q (q (q (q (w 0xe5262fc4a518bd 0x12944df4395894a 0x314e2528c52937f 0x35ea3bdc4a50ef5) (w 0x12947094c77894a 0x312e2528c4a98ff 0x375a641c4a51c99 0x12947464c87894a)) (q (w 0x323e2528fc2991b 0x35724a5c4a51295 0x12947e34c91894a 0x325e2528e9c992b) (w 0x266a003c4a5000d 0x1294614499b894a 0x26b625289ac9853 0x35ca64cc4a51fb1))) (q (q (w 0x129482e4c9d894a 0x3286252904c993f 0x27924d2c4a51349 0x129400249e5894a) (w 0x2a762528a9c800b 0x5fa1cdc4a50735 0x1294579417f894a 0xe0e252838295e7)) (q (w 0xe8209cc4a50271 0x79445743a1894a 0x32963e487d6894b 0x138c6004ca9881a) (w 0x17f400d4c018ae2 0xc7421c86fe8037 0x32be0aa81749957 0x10cc4fe84311805)))) (q (q (q (w 0x386a4fec4e30ae2 0x2ba4601c5810aea 0x2612659c417172e 0x3cd24c2c4e50aea) (w 0x77c2074cbd974a 0x3306264840f83e6 0x243a665c1ef1489 0x126441b4ccd8aee)) (q (w 0x15dc2c38794906f 0x33462e58732999f 0x209a35ac8070d69 0x2a7c36c48278872) (w 0x17602e826899ab 0x335e38185b90ead 0x25a5e7c665179d 0x133c0004cd985ae))) (q (q (w 0x337e264846099bb 0x3052670c6650da5 0x8f401f8a151606 0x1a3c6664a15810e) (w 0x333639887331da2 0x3312676c69d1a35 0x33b439b4cf18932 0x258439989610e3e)) (q (w 0x77c0f9809699e7 0x340e52586d699ef 0xf9a684cffb12c1 0x1a7c4b04d0b8292) (w 0x342417c84a09a23 0x1cdc38e871f121e 0x34264b08d110e62 0x2c466cc1a319b1))))) (q (q (q (q (w 0x2b8a688c2b90566 0xe146964ae385f2 0x345e23d8594870b 0xf7c1f081df1431) (w 0x5540ab89a49a37 0x40f40728d8a9a4f 0x2a2c0f98a949a5b 0x28640f983e69a67)) (q (w 0xaaa6a1c3b514de 0x1ca41b989eb1476 0xf8450c88c3033e 0x1cca155c31f07be) (w 0x25843908d7d13d2 0xc0c4b747299a12 0x45608a850e9187 0x25be11184050c29))) (q (q (w 0x28bc6a2cba310a1 0x1d047b54d519196 0x192c0888d811aaa 0x35146aec42b0876) (w 0x25744658d5112c6 0x7145cd88fc9aa3 0x31a468d4d6b90a2 0x35448218c69952a)) (q (w 0x172c3a08b409adb 0x258467990432082 0x35ac6b688fd0c5e 0x10ac4ae864b0be6) (w 0x9dc2554d6b9aa2 0x1b7c1b58369032a 0x143c04c82c90dce 0xdfc541862f1ed6)))) (q (q (q (w 0xd7c1ad88e5020e 0x17cc72782470396 0x1c14215843b0c96 0x2574684889112c6) (w 0x6566a88d6b063a 0x362c06880d70a31 0x293c5cd8c690a76 0x2564385843b0086)) (q (w 0x4b42e24d51832a 0x1c7428c8513199e 0x1c2c5dc87390dea 0x4b429d8cce825b) (w 0x303434287310e3a 0x33cc099833b042e 0x10ec021895d038a 0x23f418e819512b2))) (q (q (w 0x2ce2096c9611aa2 0xcec3988ced0d1e 0x16644ff85b89673 0x258c4da8b3893ff) (w 0x256418e8961025a 0x2724667412d832a 0x1c844da871d013e 0x356c09d4b39879a)) (q (w 0x33b429d81cf0aa2 0x35464288731199a 0x73c3428cad0bb1 0x15846a88ccd0e62) (w 0x21444b08cf31672 0x257432585f31746 0x6544ac843b0086 0x26464f4195825a)))))) (q (q (q (q (q (w 0x23940fa83131673 0xdfc39481a30056 0xf9c69683df10e6 0xc0c68488911226) (w 0x21444ae819511fa 0x243a0cac12d1196 0x1c7438f8ced17ba 0x34264b08cad999a)) (q (w 0x33ca0cacba3032a 0x35460e785d90ac2 0xc0c6adca8b07bd 0x13246a888fd1ad7) (w 0x21440ca8933096a 0x2d144ac4d519746 0x15846c58f8d13ea 0x73c4b08cf30676))) (q (q (w 0x2e8c4288d6b11fa 0x35464b18d51063a 0x33cc667871d1999 0x346a679c3cd12c2) (w 0x354467988fd1516 0xc1441a4d5192c6 0x19d43138d1a906b 0x33cc5e786d911fa)) (q (w 0x24cc4b186650992 0x68c0fa4d6b832a 0x34b61f38d2d07be 0x35ac0ca8933106a) (w 0x151447e4d6d9746 0x232c4b18d6b1ada 0x65449988351aa2 0xf622a2cba310a2)))) (q (q (q (w 0x23f41c68cf3039e 0x232c2a282e30606 0x24cc4b188351aa2 0x15165d18851032a) (w 0x13242de85cb0bd5 0xf6c0d981cf0382 0x2a7c18188fd1332 0x21440ca893305c6)) (q (w 0x3332679c5451746 0x2e8c4288999136a 0x99a666c5450e72 0x1aac4e24d51848e) (w 0x17cc36d86d90d0a 0x33cc0ca89330cca 0x1d624e2c95d0c96 0x15842cc872f0d8e))) (q (q (w 0x271425a85d90bae 0x33340e783d506fe 0x2e8c4288999136a 0xf7a4e2c5450e72) (w 0x65449984cd14de 0x271447e8cf30a8a 0x18c410b89d48a8b 0x1b6434286ab181a)) (q (w 0x192c2f985450db6 0x654499866512ba 0x6564e288fd19e6 0x15162bb8587121d) (w 0x207c36c81590795 0x22405b80bf0e52 0x34b41f383df0116 0x1ca60ca847d0606))))) (q (q (q (q (w 0x6c398855119d9 0x232a4e2c71b1b5a 0xe1c1c688e502da 0x258c1ea816d86fe) (w 0x73c4b08195138a 0x32b4099872911fa 0x170a394cd4512c2 0x25824e2c01b0cb2)) (q (w 0x6a394c7291782 0x126439849d58b6a 0x38645368a18995b 0x12443684a6d952a) (w 0x7a404b4ccd8c3a 0xe0e325838283d3 0x33ce39489cd115d 0x193c6a64d2d91ca))) (q (q (w 0x35ae54f86d69a9b 0x20ca6b6c72903ed 0xf4a32bc657023e 0x160c39748338712) (w 0x35ce4da89aa9ae3 0x35d607580df1005 0x2bda6b9cd731301 0xbc412f4d7b842e)) (q (w 0x360659f896c9aff 0x12aa6c2c21b1349 0x349c0bb4d878592 0x1afa6c5c29f0436) (w 0x36126c6c47d04b6 0x207a6c2c6890d0e 0x364618e825b1c92 0x2912549c2591525)))) (q (q (q (w 0x364e3f681271396 0x6641648ad90955 0x2e84727862f15a6 0x10ac2f9840118b2) (w 0x19fe51d867e95b3 0x13ec2b08ec51301 0x15443f781369b37 0x144a3f7c5950386)) (q (w 0x1fbc2928c070bba 0x9ba3f7c5710866 0x200c0168d6f1afe 0x303410b833b01aa) (w 0x28ec1fd84f10fde 0x134c39886851da2 0x21fc5a4896d09ea 0x24fc39985610cfe))) (q (q (w 0x21742618d9b0802 0x100449f86651826 0x25ea3f7c9811b36 0x1fbe3f78c079ae6) (w 0x3a451d80fd1005 0x1fbc6bfc9631ae7 0x366e37d8ad08fdf 0x1c2c5458bbd1571)) (q (w 0x1cd42388d169573 0x1c2c37f8977011e 0x24ec6348c6312da 0x22b426180d701a2) (w 0x3b545278a3b12c6 0x1fbc18e8c131ae6 0x19fc4c0887f1212 0x23c0288d7e811f))))))))) (q (q (q (q (q (q (q (q (w 0x2a7a047cc1310ba 0x96c40d88251c92 0x16440f467f8872 0x23c19b88ba8fdf) (w 0x2ef62bf8ffc9037 0x26d43984be397c6 0x2f8e5f1868f1827 0x22ea68bc6610841)) (q (w 0xc8c4e14d73811e 0x1a5439849c38dfa 0x59404b4695936a 0x3cba0b2c32d120a) (w 0x96c5734d7f8646 0x367650c83de95cf 0x368e2b08e530b05 0x1ad26d2c5a10c2d))) (q (q (w 0x1c44285842f0f9e 0x168455287490dbe 0x2ae05585d0885f 0x27604e80a10bad) (w 0x366422784870f75 0x10a418a8649085e 0x12e42e882470d56 0xb2436f850b0c5a)) (q (w 0x262c08b8acd068a 0x141c80387490e22 0x2862d08aa50e26 0x113c0268003049d) (w 0x32443b987af090e 0x2843c08085155a 0xc5425c86490ba2 0x91c16484290c5a)))) (q (q (q (w 0x1c4435583450a16 0x2b3408b86df0e26 0x401c4c58aa50e92 0xe6a985a10a0e) (w 0x3d407e8a3b1091 0x93e1aa8c848143 0x28ec11e8ad112b9 0xd5618f872113d6)) (q (w 0x10be41f89651145 0x3d4421435586aa 0xd54243c8a111ca 0x37405084ee86ab) (w 0x21c41ba86090dfe 0x121c2178721063e 0x4c1bf83550c16 0xe5c39c833d0a0e))) (q (q (w 0x1f0a06ec003071a 0x121e48183559ff6 0x3a8c25cc68f166d 0x13be4b288511afa) (w 0x1ef44354487890e 0x1bec195832d09de 0x331449b8ef88d6b 0x1ad4277872111fa)) (q (w 0x1ce42838013090e 0x23ac2b08cf08027 0xf940d98d3f0baa 0x168400988d90606) (w 0xe341bf80dd0616 0x4e19e8003072e 0x236443283031b3d 0x18a467f40dd9086))))) (q (q (q (q (w 0x34dc48144878dba 0x259469b885689df 0x192c63180dd09de 0xd0c24381450c92) (w 0x168456a8fb9067e 0x13540018397071a 0x121c28540138026 0x143206ec5a10dc6)) (q (w 0x33fa0a2c6e7067e 0x14441a486df0c5a 0x4c08881450a1a 0x2152009c0030b42) (w 0x1b7c67f833f8d56 0xd2412380130a1a 0x14442148003028a 0x1752285c5a10222))) (q (q (w 0x2ac2ea46298ae6 0x1ad611f89728157 0x2502371cae511b1 0x95423b40d581aa) (w 0xf8c0d9905a8e93 0x1dce42288430606 0x13542798bd11559 0x259437147bd8156)) (q (w 0xe341cb850b0ee6 0x1b8e2d0800306fe 0x2b6c23e835509dd 0x5143b986e311b2) (w 0xe341cb80130a16 0x4e2d0800306fe 0x10f42e843559172 0x120464886e889df)))) (q (q (q (w 0x13cc05585d1090e 0x13542b58d630f7a 0x141c803839d073e 0x5162d08003028a) (w 0x258407a8e7f10b5 0x5161aa8013028a 0x4c43e80fb12c1 0x216a243c14506aa)) (q (w 0x514009887d01da 0x16842438c0506aa 0x18b4089899e828b 0x21436f87af19fe) (w 0x1f2c5b2850d0a22 0xe7c2d0885b0222 0x5140098003073a 0xd561bf8b988227))) (q (q (w 0x2584631887d03c6 0x4c001838d120e 0xd5448344878226 0xd56001838d0026) (w 0xbcc23e825904cd 0xd0c5c0450b842e 0x2bdc49e842b138e 0x85c179850b01ba)) (q (w 0x5141858ad70662 0xc1c689070226 0x1b42001c3550026 0x59c1b940138992) (w 0x51664c89a281bb 0x21e46ed8ffb10bd 0xd5664a885e82cf 0x5120b3c7a102cd)))))) (q (q (q (q (q (w 0xd540b38865058a 0x219c1c68d21022e 0x3a9a0a2c30b0006 0xc0a2816783e2) (w 0x203a0a2c87d0266 0xd560708a3b01e2 0x172a0a2c14510c2 0x1c8439985611692)) (q (w 0x44456488650006 0x51643e81451076 0x142e29584c90bdd 0x1db22e5c767191d) (w 0x12ba371c2e705ca 0x1dce5418a7505be 0x17a23d0c7530eae 0x335c3a98bf30ee6))) (q (q (w 0x7923b9c7030a4e 0x30ec39847bd89e2 0x1d9c3718c8c8f87 0x1f2e4dd83850432) (w 0x13c426184990389 0x139c1fb44c380a2 0x21bc035865690e3 0x25a437c05f0422)) (q (w 0x111a4a0c1ef03ba 0x2c12242c489090a 0x3cc45344898c6e 0x15442e1497392c2) (w 0x262e7c28e848b87 0x53a552c42b19c9 0x262a556c05f0a62 0x1b74318498b8dda)))) (q (q (q (w 0x2c1633088b4959b 0x2d9607180f31025 0x35525c0c0390fe9 0x17ba5e8cce51b0e) (w 0x26ec45a4bef97de 0xa2a542ca23150a 0x48c1ac83b9174a 0x156c1668a9f05f2)) (q (w 0xc9c129822f17fa 0x2e960f289328517 0x2e925f9c257012d 0x24fc5cd88f701c6) (w 0xa2c3fa83291eb2 0x9ba5fec05900a6 0x29f446f8a9f020a 0x38c5d2893f161e))) (q (q (w 0x384194811f1152 0x19245fe8b9b11ee 0x416327864b1272 0x306c2db8a831bfd) (w 0x2e943128dc7127e 0x3cc4c5803b1266 0x2a7c45480eb10da 0x8fc30680f1060a)) (q (w 0x24e414581050fea 0x1924327864b11ee 0x3ac43641059736 0x1fd430682e31686) (w 0x16de5cd88f70516 0x24f4184837f05d1 0x2a8419883d311be 0x2d0c446886d0442))))) (q (q (q (q (w 0x27ba174c2e305f2 0x8ac133498b80a6 0x262c3fa825313df 0x24e41748dd3111a) (w 0xba65cd88f70b6e 0x17cc606868503a5 0x1fd4123823f1272 0x9bc54c826d042e)) (q (w 0x237a0e9c059060a 0x9b44e681410552 0xba454f809704ae 0x27ba0e9c10503a6) (w 0x94c6e9888d05f2 0x14c5fe87f51272 0x9bc54c8b8085d3 0x29f418483328b6f))) (q (q (w 0x53c2968ba5127e 0x16dc54f812303ba 0x2e6c47b81d305d2 0x94c116826a83a7) (w 0xba407887f485d3 0x16de07a81c485d3 0x2ff44f7cf59127e 0x22a418e82e900b2)) (q (w 0x2e6c47b813303a6 0x4cc02c89ee83a7 0xba618e8b9b11ee 0x23c12987051ec9) (w 0x3d407881c50fea 0xc745cd88f70266 0x28740e9866105d2 0x3fec4e688de85d3)))) (q (q (q (w 0x278c6e9893d111a 0x74e17488a903a6 0xc9c60e83051eb1 0x278e1938f5885d3) (w 0x1c141ae89bd0665 0xca427881e5127e 0x23dc07088a9023e 0x38c49949bd9736)) (q (w 0x3f5a4dec1d3137a 0x21ec3af49ef939a 0x239419b8333061e 0x27bc4e6860b11b6) (w 0xa3c0628b0f01c6 0x2e06187875e943b 0xcdc199887b1b72 0x287449580e312c6))) (q (q (w 0x301a062c0c5051e 0x5fa50ec89d1ba6 0x21941ea83d305ca 0xc3c18688db110a) (w 0xd741bf80df0666 0x31450e8705161e 0x31608f8329137a 0x27344788bb31ae9)) (q (w 0x25a0bfc87f113a 0xb244a14a1d8772 0x2ff66a689c7174b 0x7e43728311043e) (w 0x24ac6ba8333066e 0x5fe43f833d02fe 0x49c3858a611ae9 0x5fe43f817f12da))))))) (q (q (q (q (q (q (w 0x149c1848ccb1bf1 0x29846e388030666 0x844093870b12c6 0x250c3738d8e980b) (w 0x33946aa850f0592 0x1b941878bfc980f 0x24ac19e801d0666 0x4004603401d9f82)) (q (w 0x994023844b10b2 0xf4c10b81b705c6 0x29241bf881b07aa 0x10ac4958133067a) (w 0x1e7412981f91f82 0x25b4215801d1006 0x204a00ec17f180a 0x5fe029805913c6))) (q (q (w 0x91c31886ab003d 0x1b9418688e70396 0x6de08283330612 0x34b23cec5270f89) (w 0x49c335879d1b8e 0x6de02181b70422 0x371c4e690251381 0x1f160f289588f3b)) (q (w 0x172a401c059012d 0x1b84188821f1c62 0x172e0fc8333066e 0x26b44b386610ab5) (w 0xb8c17382e50722 0x224c2e583db07aa 0x273447389171766 0x156e4b687c516ca)))) (q (q (q (w 0x21d44e0837f13f5 0x272c0a7852d01de 0x29241dc809700b2 0x23fc33582a916ca) (w 0x156c47f45cb9736 0x21d40e5881f1736 0x3bc0a088b104a6 0x48c19280f516ca)) (q (w 0x25b43e28fc90b96 0x16da2adcb9b11fe 0x4cc2ad88b11daa 0x156e5cd88ff12da) (w 0x30671780c11c6d 0x6dc2dbc0eb10e9 0x3c445884351222 0x31445845cb8ab6))) (q (q (w 0x172c40980e11037 0x156c39c8b9b11fe 0x3d922e5c4351222 0xc9c129822f02fe) (w 0x156c38285cb002a 0x245e4dd88b08b97 0xc14583861b0db5 0x115c7ac8e3f0112)) (q (w 0x2bec331841b1546 0x1c1402f865700d6 0x1ad4409441b8ab6 0x27e47ac86fb0652) (w 0x195c546806b0836 0x156c2e5805f0cc6 0x14c46e385b68837 0x1ac079845f12b2))))) (q (q (q (q (w 0xc9c4c988b11026 0x156c37d831d0652 0x1ac12d445780be 0x115c7ac8b0b13f2) (w 0xc244ee44578ab6 0x106c4b3831d1162 0x224c17c898a8b6f 0xca419388130b6e)) (q (w 0x3d64044895a8b6f 0x374c45845cb8ab6 0x374c4b3461b81e2 0x9bc5f088b10836) (w 0x278e02c8089153e 0x3d6402c83051531 0x38451e49fb8ab6 0x22454f80591026))) (q (q (w 0x278a551c55b1eb2 0x224c4fd8aa30016 0x278e2ad8f590836 0x9bc40982351035) (w 0x278c34d82f71c76 0x3d6404480590b96 0x2e6c47f84570b6e 0x253217bc55b0e72)) (q (w 0x22c438d80e10c36 0xcf4743822112d6 0x2d944ac44578ab6 0x16de49a825308ae) (w 0x85c5f0891711cd 0x11cc19382e90396 0x2d942e5c55b0e0a 0xbdc23e86650b6e)))) (q (q (q (w 0x256230dc41b12ce 0x16dc2e5861b08ae 0x24d423e841b12ce 0xba222bc2f70cca) (w 0x3e5443a45b78456 0x22c22e5c55b036e 0x156c2db85cb1f16 0x11f433284571126)) (q (w 0x38c21342f785ee 0x98436d44578016 0x115c248849b04c6 0x109222bc2f70836) (w 0x29f422b80e315fe 0x156c0058329023e 0x30a20dc2f70836 0xec1f94425899e))) (q (q (w 0x1d5220dc2f70836 0x3d943668a830dee 0x9ac1328705060a 0x106c239817f16a6) (w 0xbde17b855b0e0a 0x3d9410b8be1122d 0x94c0bf81cb11ce 0x1c1417b8015064e)) (q (w 0x3e84430417f8ab6 0x106e23e881485ef 0x17c431984ef144d 0x2cd448184990dfe) (w 0x16642b58105120e 0x10c59d851d0a4e 0x13ac194812711ee 0x2d1412d82470e16)))))) (q (q (q (q (q (w 0x38c47e80df10ce 0x118a22bcb9b02fe 0x17ec331826f0c32 0x4843a680bf0852) (w 0x14a46c98a45148e 0x96c22b805f0fda 0x2d142758945048e 0x2e6c38581270652)) (q (w 0x291c57b445782fe 0x145c0d28afe8923 0x49c248846b0dfa 0x1fb429480390e16) (w 0x10c59d449180a6 0x49c235881d0dfa 0x16de2b58ec28ab7 0x25c02181ef1676))) (q (q (w 0x3d3c0d1825704b6 0x219c029814f0ab6 0x124407988fd01d6 0x49c530845710d6) (w 0x156e5cd817f0e16 0x2e6c29385b710cd 0x2a0c18280c28b6f 0x1d1c2e88909096a)) (q (w 0x16dc28e859916a2 0x124401980530086 0x156c293856b0296 0x3ac43380f311fa) (w 0x49c530845710d6 0xdfc5cd817f0e16 0x2cd454389028297 0x52c23589070df6)))) (q (q (q (w 0x23dc2ad85270836 0x3cc43388fd0922 0x115c43580eb0072 0x1c2c0938a611736) (w 0x2a1c43e414b82fe 0x28044078879047e 0x1f2c45b87fc88af 0x20247e0887b184e)) (q (w 0xfcc23c847708da 0x3ac1f4882d1436 0x1e74439445788ae 0x115c40b88af01d6) (w 0x29840218e6f0b32 0x1bec590870b128a 0x417c108835908d6 0x52c0bf8127103a))) (q (q (w 0x1cfc35a835688af 0x17c3f6852916ae 0x95c23586fb20be 0x5fc093821106b2) (w 0x6dc439435788ae 0x205c457896301d6 0x714385894514c2 0x10a459d85290266)) (q (w 0x417c108860b0c66 0x17cc1ac82470296 0xd5c093881d0c96 0x6de0bf846b0dfa) (w 0x2cec29489bd1b72 0x11ac37e86330852 0x192c2f98359048e 0xd5c0bf8127103a))))) (q (q (q (q (w 0x20b407588608423 0x16640db8a010422 0x192c31984291cde 0x52c53083570be6) (w 0x11ac385894520be 0x49c40e8359048e 0x7bc79b41b782fe 0x1cfc28b8df90b76)) (q (w 0x11ac37e81b70a4e 0x6de0bf870b024e 0x3d3c0f7834d1489 0x6dc38581271bf2) (w 0x53a108c17f0a4e 0x2f7a1a6c05903de 0x2ab41abc1b10086 0x96c1a68a45012e))) (q (q (w 0x84439f8b1504ae 0x5fc38581270a4e 0xd5c04b4211836e 0x1cfc58a825704b6) (w 0x53c6fc805f00b2 0xd5e0db817f024e 0x6cc1bf83d50295 0x21921abc357036e)) (q (w 0x7422bc9cd0cd6 0x724439886103ca 0x52c4de810507aa 0x14a410881b706fe) (w 0x3c458a80eb04b6 0x49c53086f51536 0x148c37e84eb0e16 0x23a00ec17f06ae)))) (q (q (q (w 0x27fc45d446b93fe 0x1c2c00e851d08d6 0xd5c29181e5024e 0x15ac0a58dc702fe) (w 0x3dbc0db446b8422 0x115c43f44918296 0x21cc07881e510c2 0x52c07584910392)) (q (w 0x49c1ab85230422 0x27347d0445782fe 0x1714407866b1436 0x115c40b847708d6) (w 0xd5c291821114c2 0x1c2c00e851d0362 0x115e0db817f024e 0x314696846b10c1))) (q (q (w 0x14a40a587390cd6 0x37c09383570a46 0x5fc5a280e104b6 0x79445d40df88ae) (w 0x40ac062446b915e 0xdfc0a580df08d6 0x7428e85990a52 0x38412d81270e16)) (q (w 0x148c22b81b7168a 0xfd200ec17f06ae 0x96c5308b450836 0xd5c294801d0086) (w 0x760bf81270e16 0x14ca062c0f308d5 0x3d3c28380f31712 0x31600e80c51506)))))))) (q (q (q (q (q (q (q (w 0x37e45d8c5b1141 0x410c4544127803a 0x1644e5814f0a5e 0x22ec09383b9012e) (w 0x2984414870508d6 0x38c2354127803a 0x49c41684730e0a 0xf0406f40c5818a)) (q (w 0x31600e80c5076e 0x94c06fc0f31059 0xdb2093c0e3018a 0xdaa0a5c3670dc2) (w 0x37a0bfc6e50dba 0x318c45741b781c6 0x94c00e82f7024e 0x29240db40c5818a))) (q (q (w 0x2d244574127818a 0x49c457856b003a 0x3160628a4905ee 0x1c1471f86f71155) (w 0x41c09981c51176 0x49e00e88af018a 0x22bc38288fb1175 0x22a45d48910836f)) (q (w 0x9aa1abc507086a 0x20b411f80c117e6 0x198c32b8a8d00d6 0x74283835700be) (w 0x306091811f020e 0x48c04b8a83024d 0x22bc06081c51176 0x2b62093c133018a)))) (q (q (q (w 0x2c2c4ad81d30c9a 0x48c08f8507069e 0x31400e80c1116a 0xf458341d39176) (w 0x2b64454803d93f2 0x141c4ad806b0c96 0x71445d88b50246 0x314457801d0182)) (q (w 0x20b4093808b0266 0x41c0db811f0fb2 0x74a093c0c5003a 0x3040e2812706a6) (w 0x30645780c50266 0x1c1454189551eb1 0x9943348ee2824f 0x49c04c805917a2))) (q (q (w 0x144435585990b46 0x393c21582471aaa 0x141c454895b153e 0x22d40628123020e) (w 0x199400e86490e72 0x20b412980ba824f 0x164297805508c2 0x91c182826c8177)) (q (w 0x1ac05d88a91c9e 0x304062811f0a0e 0x2ee02c88b5003a 0x314091850712b6) (w 0x37a093c127003a 0x1c140938a830fb2 0x30606080c5023e 0x37e12b8a9f04d9))))) (q (q (q (q (w 0x22a441690431031 0x37c02f8053086a 0x29ca06fc01d0a0e 0xedc093c9292086) (w 0x37c62d88a1064a 0x22ec0628123023e 0x49a06fc01d0182 0x22843a3832506fe)) (q (w 0x41c2868c5b0dbe 0x30445d85a1018a 0x2ec40f40c1803a 0x37c04b80590182) (w 0x20b205dc0c50246 0x2a7c060c28b0c1a 0x8bc6f98f5881bf 0x198406f4127864e))) (q (q (w 0x31408f81230176 0x20b458281268177 0x22ec382860b08e6 0x2c1454f8994818b) (w 0x1fc06141278c16 0x133c54f8a91024e 0x1640f782f702de 0xca408f8a7d1eb2)) (q (w 0x22ec0628253105a 0x14c466f40c58176 0x38c252412780be 0x182c582828b105a) (w 0xf0c60740c5818a 0x14b401d846b0c4a 0x37c09181dd1bf2 0x182c05d8b050182)))) (q (q (q (w 0x306062823f0016 0x326c64587eb1b11 0x9343d887dc818b 0x112c35986ad07fe) (w 0x41042d38c450c5e 0x22ec2f9864d0856 0x5044548f591052 0xcf4023805f00b2)) (q (w 0x30445a88a5003a 0x38c416832703f2 0x2f2445c40df81e6 0xd340a78a450dd6) (w 0x20b419380bb0a5a 0x50606f80f301c6 0x252413282cd0429 0x14b43768b6307f6))) (q (q (w 0x25c45c858304a6 0x20b40a08123064e 0x22d406f80f301c6 0x14120dbc0bb0182) (w 0x85c54283fb12fe 0x39a452682d104ca 0x160c129852d036e 0x48c19380971172)) (q (w 0x3cc071882d0282 0x37e05d80c101be 0x180c40882df0c7d 0x141c04b80df0872) (w 0x38c4168253003a 0x37e0a0812301e6 0x133c45c85830bdd 0x14b40a0813f01be)))))) (q (q (q (q (q (w 0x16f462340df8176 0x2a0c37b87550eae 0x22ec38280bb1eb2 0x30409980df038a) (w 0x2fbc0c285ee827f 0x5060f780590186 0x2984416824708e5 0x740a180331c9e)) (q (w 0x27e445481410287 0x133c03580c3006e 0x22d4283895b153e 0x71445d8705003a) (w 0x224060813301be 0x2ec09f81ef00b2 0x20b40378424806f 0x1a6c52581ef023e))) (q (q (w 0x30a037c0590112 0x22a44ad84cf0286 0x7445a85070a62 0x37c0e288bb0e0a) (w 0x7bc02c80c10266 0x22401b8a4b0176 0x1bc1a640c1827e 0x2ec09f80370182)) (q (w 0x53c2149002806f 0x25c02d81ef08b6 0x2ee21a83c680df 0x3062da85770bd5) (w 0xba061c2f915ed 0x1994093402f899a 0x25c0178a3c81bf 0xbe3328a9f160e)))) (q (q (q (w 0xebc5458a19170d 0x4fe4a98920824f 0xf920a0c3251cea 0x15642e241438bc6) (w 0x11220a7c5190a2a 0x33dc1f241b7899a 0xb36535866a83a7 0x1f6a17bc66304dd)) (q (w 0x20f21a6c0cb0222 0x160c776434f9736 0xd5e2bd8aee86a7 0x15ec38f84e51dd9) (w 0xede0d885c286cf 0xf1e440858910bd 0x1ff220dc6931fe1 0x129a212c0e901fa))) (q (q (w 0x2fb4448408d811a 0x3eac62b44499102 0x28ec21244579102 0x116e44884259102) (w 0x180455d445788ae 0xb1e21882c68923 0x115a252c4c90bcd 0xccc22b44a797ea)) (q (w 0x393c5d28d4c8a1b 0x2c5c72487ee8a2b 0x39f428a843904b6 0x1434372830f0622) (w 0x129c192833d1112 0x143622b801d0ca2 0x3d6471f8089005d 0x129c1928457065e))))) (q (q (q (q (w 0x1434446805f0c16 0xbe00e850700d6 0x94c3fe866500a9 0x38c00e850700d6) (w 0x117c10b8dca8a67 0x2164728426b84d6 0x36cc6bb830f0622 0x1994135445f8662)) (q (w 0x22740e2852f0a66 0x115c325806b005e 0x742838133110e 0x1434446805f0c16) (w 0x10c44e78b16805f 0x2234017843904b6 0x37ca017c4a70a1a 0x96c2398b170e0e))) (q (q (w 0x1ff2135c439007e 0x1646f98a8d047e 0xd62286c473162e 0x942154c2a9143a) (w 0x47c04b87fd045e 0x2c0c4e782a90246 0x225c253850d0dda 0xbc44b8661005e)) (q (w 0xbc33088968553 0x38c57c87fc8a1b 0x15660f288908a67 0x744e385f10a66) (w 0x129c017889704d6 0x14341548253048e 0x21bc2ac4533910e 0x225c4438533111a)))) (q (q (q (w 0xc143064533805e 0x22745878f590ffa 0xaa4129850d0a66 0x129c192802f112e) (w 0x1ff411f8e5e805f 0x69c06c8aeb153e 0x19ac692837d059a 0xeec19281cb1c7e)) (q (w 0x1c1449b86610e4e 0x22442538325113a 0x32f20d3c02f18ae 0x18041178f0f09ca) (w 0x22442538661034e 0x69e44e802f18ae 0x3f044a1830f1b1d 0x347c579885e8397))) (q (q (w 0x315c0d3889b1112 0x115c253802f107a 0xb2412641a7910e 0xf4a154c62f0c66) (w 0x3342166c2cb0582 0x1c841ed81c1039e 0x2d0468f885e8a1b 0x26fa286c50d057e)) (q (w 0xc3c1128787014a 0x4dc09e863707b6 0x3f045a08333066e 0x2464444885f0382) (w 0x20f40d388970a1a 0x2244253833d110e 0x115c44d802f18ae 0x69e28f8d5e805f))))))) (q (q (w 0x96a166c2cd0d6d 0x373a22bc2471816 0x33dc2f544a78e46 0xc9c78b450d9246) (w 0xbc1778bf48a67 0x10c409345599136 0x11f436c412784b6 0x116e2ac845a8ab7)) (q (w 0xf7c1f082cf1555 0x2eb446942cf805e 0xf7c1f08bf51612 0xf7a2acc02f1102) (w 0xbd817a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,999917878492004448),(1,69825498636343),(2,17780534069264881301672475809391337476),(3,262472608100382516163746652205),(4,12953542816),(7,128657491853445),(8,12953452607),(9,1071986469257158752),(11,128657491853459),(12,128657491853475),(13,140204511576166),(14,12282175574),(15,140203705983159),(18,663568504858214719061443706896),(19,99516876472364),(21,3726571090403085459461),(23,105565398597676),(27,824257698123489332),(30,7416482926025575112837),(31,15638241382),(32,100617126215782),(33,13423403111),(34,1144045712696524903),(40,5704785945),(42,8560248627436069265541),(45,905319193217540233),(46,8560194570494498078865),(48,900803498022609028),(53,14362927207),(55,4381498185528338874150456417509461),(56,1135028615890337820),(65,855786745819873382),(66,222654191878160),(67,15369789542),(70,9076856545638803193958),(71,17047134334),(73,1139539363417579677),(74,15906586797),(75,11678236816),(78,53332622319629),(79,837769594772398143),(80,117110136258584),(81,131406874599526),(85,53332622934033),(93,74357719574409956944035942),(94,106115624132759),(96,9408979008708079255648),(97,110512529768601),(98,311992929976338367799290773534),(103,382836206641291283),(106,137451705688211),(110,986392784549527711),(111,110514207400032),(130,900820541056557159),(137,684616968858951735),(138,391858252256043027),(141,60480052568134),(142,9335178528762594173030),(144,9076770979995400216723),(147,905329640792842342),(150,68916593961779360332152905),(151,819742003801809042),(152,963857191877664914),(156,163424709612943490551042342916),(159,74658179966225108746682520),(160,7121298999197706797208),(161,8154438267814385418336),(162,702631366697082908),(163,125356808634421),(164,13423091849),(165,34088820228122),(167,628947896864841301967666069601),(169,1866145109454492491650672485441552),(172,17114718310),(174,729663412841750553),(178,9224241334398873657488),(179,12953264224),(180,120409074008211),(181,549710364511261551708943384731),(182,76472380325333905330151487),(185,609136625364445089288950341687),(190,139102516519008),(191,54429986807834),(195,9335038892430503157900),(196,110513066713241),(197,69822679621663),(198,69822948196383),(199,3984965150914137309189),(200,2089251613885956403127497076654084),(202,1026937275420565588),(211,990910129817288800),(212,490945691066671136),(213,9224389968582357172326),(218,30238650376217),(219,110511657197708),(220,102266795630643),(226,1026937271796375576),(227,436900845800628241),(229,2435213441249684283396),(233,869299193499730016),(234,8412616112100734443564),(236,88521357631584),(238,88521357598816),(239,106113677910112),(240,38387896264766051968630826),(242,116556756066369),(244,783714856452989024),(245,106113677893728),(247,88520954880096),(248,106113677860960),(249,106113677795424),(250,5940563246247708852321),(251,116560312827959),(260,16980418761),(261,1107989974220054691),(262,9076870068534930620518),(264,100615582384214),(276,486444289992597549),(280,12148121763),(290,139102986108952),(295,99509694857240),(296,1017916331868324003),(298,11208515686),(300,11745419366),(301,12282290278),(302,100616522457190),(303,819750800901554279),(309,1031427131287216230),(316,262463237301822896466661883908),(317,737829794609565677363315097612),(319,102815948365981),(320,954846693685231645),(325,1044961019913592985),(326,128655344099495),(329,6678451023594197041180),(337,1135007166018084923),(339,6678527593585029709868),(340,88859885128367218314625058),(341,106115624296629),(342,3984960646213118894125),(343,4990007617582793217391283436707893),(347,54429986775078),(354,69822948196399),(355,118210990202982),(358,1648386740300103745),(359,7010587001310646870060),(361,1044961021390299300),(362,71637267491291341035053129),(372,1148518521300607129),(373,842269349196890252),(374,106114751766686),(375,139101174456503),(378,12953567405),(379,1031434827398938760),(381,16912957493),(394,1071984267951915110),(415,108862792130662),(421,572004985794387993),(422,119989208389033215431745559),(423,869295344939532312),(424,105565264224320),(425,626473226154816525665526415456),(426,99516272549916),(427,1139531116745236676),(428,104465886920854),(432,1053962173263609884),(433,77077802506396241289207878),(435,9335079442423094091976),(439,4501271293853754957843),(441,104466155389082),(444,220455168622608),(449,255046175904996590160470843408),(450,53330676506655),(458,1783460091014864912),(460,2576118579381229348582729999130628),(461,247617327481424532671255781401),(464,38386973738387539285483545),(465,436885452101165081),(475,1004424227301351521),(482,9408965512754483429478),(483,774708199839596572),(484,391847256133115929),(500,89070240825411),(505,108312768168068),(506,109412279795844),(507,116009349562500),(508,124805442584708),(510,100067035111527),(513,7933059333877948137574),(516,1139548160047816861),(518,11953868503918762827780),(519,8560226105037402456160),(520,1053962173867958469),(524,102266795630628),(525,9335119980317432447020),(527,1053968221517553861),(528,71335183677961896250147016),(529,68916889258322026468835528),(530,117109531508780),(531,1026937276964839556),(534,179226167279687),(535,842272090660175896),(536,15638012006),(537,118210990497894),(538,14362935495),(539,128108474212454),(540,16577388646),(544,139650057355319),(546,9408979008708549238941),(548,995412077962428460),(554,74357535088955371766227094),(555,824250548412547173),(557,100616857354284),(559,3837377677078271795236),(564,1824016129241743426),(565,1144030865664778292),(566,112710814679172),(569,1107986124788408467),(570,139103590695093),(571,120407396073604),(572,129203489095812),(574,1908838),(577,53332622811168),(578,490949539156009030),(579,954832946501181495),(580,38083487868852574695399440),(581,139103993077862),(582,663550369827195340507324743684),(584,1031441426146427043),(586,16980254925),(588,16980599013),(590,74357018553099709329178777),(592,71335257428897847452237997),(594,999920078052466784),(595,140203504705719),(596,579426064126848921316006887557),(597,4649079464410648657936),(598,125908041466029),(599,7084410014100092207265),(600,21103644626024374687107802692175020078),(601,139104060407995),(604,9335119975919050227736),(606,1513254010118275088),(607,1513262256791060496),(609,139105065934913),(610,14027432032),(612,14027399264),(613,3800421132487614685207),(615,14026940512),(616,941364485729419361),(624,14942268070955837972498),(630,9224480046622621212819),(631,3579091739247060246597),(636,139104127500388),(645,990909029500059744),(646,9408839397669386854496),(650,17115859211763305212382388664364318724),(653,1144019321196298385),(655,119311441764448),(658,119311441666144),(659,119311441272928),(661,119311307448416),(662,119311307055200),(664,119310501748832),(665,9224480048271284691107),(666,977398781111894113),(668,977398780306587745),(669,977397680794959969),(674,9335106465120100548692),(679,50033483800605),(684,9224227821401371148332),(685,130855843790950),(686,423386199232077855),(695,70125815077932806009831520),(696,16577650790),(698,121510733455456),(699,139103053766752),(700,121510732996704),(702,128657693253660),(704,121510330736736),(705,139103053717600),(706,121510330343520),(707,139103053652064),(709,139103053258848),(711,15906676780),(714,8154442781860312612961),(715,9298154428528259072029),(717,262472608284899501994368417808),(726,74355948493304298526662741),(727,14757962765303624187934),(728,12913288357382577635358),(729,122610245099616),(730,140202699612256),(732,140202699579488),(734,140202699120736),(736,1148555358362853520),(738,1144036915529629793),(739,1144036915261194337),(740,1144036915530088606),(749,122610379333728),(750,122610379268192),(751,122610378874976),(752,121510599204960),(753,121510598811744),(754,121510061940832),(755,999920078052524128),(756,999920078052130912),(757,999920077515260000),(758,15369535661),(766,17114783846),(769,15235047526),(770,16040943718),(772,125359560679527),(774,1044961019443748997),(775,1139539913710674121),(779,53332622581777),(787,1144045712696664167),(788,861635587262143582095725035548),(789,16040452198),(794,16912924852),(795,4228112409),(796,131404995551334),(797,7969961829224621981798),(798,1031442525658071142),(800,1031441426146426982),(801,129757741342822),(802,1071974922304405606),(803,1071967224515027046),(809,1062975419899781222),(810,140203102093414),(811,1031424930250555494),(812,140204511060070),(813,139103590449254),(814,905324141422518374),(822,549500184615862322),(831,1126025815219691622),(842,1144053407868625022),(856,140202968072382),(859,1648386740300103726),(860,1148557009039655014),(862,129757741351014),(863,1108014716520022118),(865,129207046316134),(881,1783461189855322142),(896,8781695138458540515430),(900,102815948365926),(902,8191322758109136601190),(916,14228562004),(925,3557138437),(932,986380137414033510),(933,1004372544080166974),(940,140203706269886),(941,7674638256168789745804),(943,30225580658762185879732228),(944,8560320691077555593380),(945,1769950939722170372),(946,222849155601905811259270512644),(947,1787965338231652356),(948,1805979736741134340),(949,1806001730732261442),(950,217706389553168),(951,1842008533760098308),(952,224853215133712),(953,631424986090615133377421058144),(955,3252489),(956,3350793),(957,22971287808256118655918084),(958,3219725),(960,213858098855952),(961,215507366297616),(962,14757800630218742456338),(963,212945636025510547506212257796),(964,222855202075917003447540531204),(965,3763523139640452431888),(967,3252503),(969,954846692409614360),(970,9335106463470297022591),(971,1148557008972677321),(973,1044940128051798161),(975,129755862401169),(976,77078245480477031673372816),(977,3252517),(978,14647169694375189192722),(979,69823350890528),(981,3252519),(982,9335119974268909715500),(984,3350823),(985,3219755),(986,609133602681357536389220491319),(987,129205167038566),(988,9224480051020600803506),(989,33551602663466231138893870),(990,8523522113),(991,74357387415896648360018022),(992,9408965512751194816656),(993,139104999915564),(994,963886877013360705),(996,3252549),(997,240180317295729885812147503108),(999,3252551),(1001,140204511338679),(1002,140204712960220),(1003,1783483732595408962),(1004,135252682399907),(1005,14647120165776485146642),(1006,1837526928123854914),(1010,2072811),(1011,3187055),(1012,3219805),(1013,1769972933713297474),(1014,7933005275836261277832),(1016,140201021595750),(1018,900808995714924616),(1020,9076829505347931750502),(1021,9335011857087903858753),(1022,774708206148550700),(1025,95668116070537),(1028,1026909785281298532),(1029,3136212235147154759699),(1033,963859390498111574),(1035,954852191243370580),(1039,100615918256230),(1040,130857722814566),(1041,9408744797883727650852),(1042,125906363768934),(1043,130857253134438),(1045,8634121187518869840077),(1046,810737003167514676),(1047,9335083942173625352294),(1048,1139548159443837101),(1049,35737819283503),(1050,139651466797159),(1051,1139536614034833510),(1052,9335160502266637869158),(1060,729666712316706840),(1062,1071984268153323665),(1063,1139548708125474840),(1066,130855172620390),(1077,864780198695960640),(1079,1031441426146582681),(1080,117112149655684),(1083,1139536614101950566),(1085,5704687621),(1093,819744202422255670),(1095,76473192148753622219956320),(1098,139103590187110),(1100,9076766468696171503718),(1107,138549337931908),(1109,77078245480459432440274966),(1110,7822243745500931227794),(1113,16980418662),(1121,17114341529),(1123,76473782494107425654079540),(1124,571991241496305699),(1127,9224480048271284650086),(1134,122605680648262),(1136,125908377215149),(1137,9076798001594171441305),(1140,125909316288644),(1142,1148557008100139191),(1146,1139532766214004890),(1148,864790645331607616),(1149,572010484829167638),(1152,1044961021927170201),(1154,9224241334399142150288),(1158,1139531664889217068),(1159,1053962173800874068),(1160,125907370434662),(1162,427876053152079903),(1164,139102516633757),(1165,1648386740300103743),(1166,172883715272957970601425180759861584084996),(1170,549497985189953586),(1172,104465887019110),(1174,619040748924423076706566578330),(1175,7416487432919978786868),(1176,1148555358832754760),(1181,100617260548198),(1184,95668317397088),(1185,19949268479188367631859716),(1186,1108003718585311379),(1187,110513872101478),(1189,1842025578270933025),(1190,77078245187710067458211894),(1191,9335160511064274591925),(1192,129208187396277),(1195,463922444504809545),(1199,8375637058863494217830),(1202,12953542809),(1204,16980566189),(1207,3837377684774920232965),(1208,1139548151591247908),(1209,1134996176808067156),(1210,8449626715836416032900),(1211,1067478471247413351),(1214,1108016365787439206),(1217,12148162597),(1218,8449595192838920413280),(1219,855784546460942438),(1220,436893149487693853),(1221,1044931882184286341),(1222,436896996973273119),(1223,117110270763052),(1224,1071982619825324134),(1225,140202900643942),(1227,12148162733),(1228,138552692711449),(1229,220701673461628944),(1230,104465887002726),(1231,3691421732),(1232,11878801470),(1233,69825297080375),(1234,32039854976030798694727684),(1235,140202900766822),(1236,391848905669009433),(1237,16980590821),(1238,3726539569604881268752),(1239,1107989974220185766),(1240,864796144299327633),(1241,1148553157460549734),(1242,16980598910),(1243,450613),(1244,1144045712696500327),(1245,3959857188),(1246,900820541056540744),(1248,53330676531229),(1249,609131789255658049714836103320),(1250,9408965497359843508321),(1252,53330676531225),(1254,483381),(1256,13221142610),(1257,127556302192804),(1258,1148555358630625376),(1259,124258102992998),(1260,106115624181920),(1261,1787965339506991108),(1262,55528894382125),(1263,1067482317055287474),(1264,11073396786),(1266,21763063050494030152540164),(1267,106115624067225),(1268,619041656651832484551779066028),(1269,12550840484),(1270,9076798002144061595846),(1271,15302344757),(1272,1139548160517644445),(1273,35737349365785),(1274,572010485164728352),(1275,125905893884040),(1276,110514207752337),(1278,968391031362732128),(1280,436900846606229533),(1281,9076770979996407218326),(1282,69823350890544),(1283,17114833132),(1284,139102516387940),(1285,9076761955202818662552),(1286,32039854976030799500132368),(1287,572024229395660831),(1288,125906229526664),(1289,130857454665921),(1290,8449563648396920823910),(1291,130857723297985),(1292,12953460894),(1295,1031449123533037700),(1296,106115691405456),(1297,56631627382820),(1298,9335119974269178839068),(1299,53332018757661),(1300,139105000005805),(1301,11878793260),(1302,869294245496012936),(1303,9408303396187145691161),(1304,9408839397670125191322),(1305,3984965149814423920645),(1306,16980590765),(1307,12148048035),(1308,486444289992597540),(1309,1482915),(1311,122607426191521),(1312,8560190076241860485272),(1313,869295345141858454),(1315,12819243169),(1316,104465886896278),(1319,12282405028),(1320,34088551882790),(1321,9076816006643677257830),(1322,120409074065540),(1323,70125667436400930001584260),(1324,1148555359906439351),(1325,631423777164777504350945214654),(1326,1139515171880190106),(1327,8559901795280186941477),(1329,8560320698775009566884),(1330,8412580045369423429668),(1331,12953452703),(1332,1044941228570157192),(1334,12953542839),(1335,140200686117008),(1336,106115020120166),(1338,140200551866512),(1339,140204713017564),(1340,436895895246839834),(1341,959366236633006104),(1343,127555496943752),(1344,139103791874221),(1345,140200551833744),(1347,139103590695076),(1348,139103590695085),(1349,106115691372688),(1351,106115154419872),(1352,15369347208),(1353,127555093987430),(1354,12953510048),(1355,1107991623756079254),(1356,127555161317512),(1357,9224480020230516654212),(1358,314470018906856187842930130960),(1359,1450142),(1360,55529297059885),(1362,3837386685926860963862),(1363,114905475416096),(1364,16845856894),(1365,106114550341789),(1367,117110874611776),(1368,12953510045),(1369,12550840493),(1370,1126002723462176941),(1371,65289927305007551975219255),(1372,968380035039117456),(1373,1031448573777617060),(1374,1062975420436652134),(1375,1044940128723001480),(1376,10404346509174138716187),(1377,125357748199527),(1378,16912924725),(1379,17114341536),(1380,69822948237334),(1381,1135037413527871660),(1382,554003234286264358),(1383,571991241496346666),(1384,9224480039473245470882),(1385,468414498119122961),(1386,51682885672982),(1387,106114550341785),(1388,38085000704554443385512009),(1389,105563384447028),(1390,9408979025753059868850),(1391,572010485164548127),(1392,486445941273698340),(1393,129756332368045),(1394,1581246),(1395,106115422937190),(1396,129208187396292),(1398,140204712665271),(1400,9335160489621851488409),(1401,4685770268035317473305),(1402,1139539913911959654),(1403,110512731095193),(1404,1044961022799683717),(1406,8449599696438547857613),(1407,110513200857246),(1408,8117540287063797440674),(1411,110512596877470),(1412,1126006022265561242),(1413,1148528418180448422),(1414,57430876315712655801376914),(1416,8117540287063797285021),(1417,139103590326435),(1419,1107988324952621200),(1420,10133700633),(1421,8560320698774203957381),(1422,65289927305008105422782566),(1423,129757943038145),(1425,139650460008501),(1426,391847256133091353),(1427,1031441426146566322),(1428,138550613155986),(1429,999917878962077875),(1430,55531511914569),(1431,55531176370249),(1432,1004356049392238624),(1433,468429892288544804),(1434,454916894383218717),(1435,9335106465120168116248),(1436,359033743667864827568477904900),(1438,486445941273698372),(1439,50583374045252),(1440,35738288889881),(1441,53330676416541),(1443,15369412786),(1444,6174728277),(1445,50583239565348),(1446,486445391383535689),(1447,163424709612943488351884935172),(1448,8255144021),(1450,1134960436773822489),(1451,95668317429913),(1452,21103644608691702278857179956028620816),(1453,1130507972357013670),(1454,35738087776288),(1455,9335110974766774091947),(1456,55531042054180),(1457,1112510068736827588),(1459,76473782453511249480925252),(1460,9194176537),(1461,6174711861),(1462,995381289220677764),(1463,4021867639112643133484),(1464,139104999932109),(1465,139104798605517),(1466,572004985391734809),(1467,30238247641096),(1468,12147990552),(1469,110513871962265),(1470,5756068751471416950808),(1471,105014568083506),(1472,247607957088684275947154849796),(1473,53332421566534),(1474,9335119975917640220700),(1476,13490241681),(1477,106115691372704),(1478,842269898952695948),(1479,499958389288804420),(1480,131403183644834),(1481,9224389968582155886770),(1482,436889297707253777),(1483,1031445275377049801),(1484,12953567392),(1485,12953510041),(1486,1062977070240997552),(1487,125909249663177),(1488,47834460635158),(1489,116560380502100),(1491,15772459172),(1493,12953321617),(1495,963875879548264512),(1496,106114684543127),(1497,842273747243393177),(1498,7121262964351293382802),(1499,8560284664479895593158),(1500,9076793500193768792262),(1501,15369461941),(1502,9372085528807869751422),(1503,8560262142083443769353),(1504,2072805),(1505,1139540453801500708),(1506,995415926924337330),(1507,140204712960093),(1508,139104999874656),(1509,9408965512754617835616),(1510,69826370822199),(1511,129755862401120),(1513,314468810017979606455774724112),(1514,1044961020786090148),(1515,631425893818074077520604078176),(1516,130856716443824),(1517,140203504656567),(1518,139104060285024),(1521,139654956556414),(1522,138550613131292),(1523,1148553159742546110),(1524,9335106465118356217914),(1525,968378385771675807),(1526,14831755317),(1528,1126004372998037667),(1530,102266124541996),(1531,105565599039541),(1532,12215132311),(1533,116558500888628),(1535,9408965512754617630815),(1536,999917329072070758),(1537,9371999953267587006560),(1540,292768063659679761),(1542,59380540940324),(1544,8191327256760424734816),(1545,16980476030),(1546,70126147164364328548991108),(1547,50583239729157),(1548,572011034249224245),(1549,130307497607301),(1551,2251600032976984778332598683672619),(1552,76775202215699644771213341),(1553,1053962173263855674),(1554,1139531664486514732),(1555,138554170360012),(1556,1967557159286397832119031714529298),(1557,1053962173263740972),(1558,1053962173263904832),(1559,1135006623913361540),(1560,139650191573045),(1561,1053962173263806516),(1562,139102986338356),(1563,6174711827),(1564,1139541013557887076),(1565,139104127500332),(1566,3800295016303744548899),(1567,314468810091802611547631894544),(1568,16980345005),(1569,468429892288585764),(1570,463926291855884326),(1572,314468810091802614296880889902),(1573,15053020599040051159106),(1574,8560320698774204096645),(1575,572010484828979259),(1576,53332018872349),(1577,3911101602428839280644),(1578,1053962173263822902),(1579,864785696656367660),(1580,463922444504834121),(1581,572010484829003835),(1582,9335119980317432512564),(1583,1783495275789672464),(1584,9335119974269178806296),(1585,53332153114653),(1586,139105067114709),(1587,990910679035936864),(1588,12953509984),(1589,1031434278112747622),(1590,1765480877145907216),(1591,69825498406943),(1592,6510305365),(1593,8117288055794293727372),(1594,954862087989035154),(1595,2435208933800692285444),(1596,69825297129531),(1597,4706034071859358215387355275894882),(1598,1139548160517693653),(1599,118479416344720865891827728),(1600,235228555994759614008261795844),(1601,32040260867454665727688722),(1603,544517586435401577992574348369483201396754),(1604,1787965339506868228),(1609,696387),(1611,25993897577256564964868112),(1614,314468809833462620625153024016),(1615,255035597656455968619560566788),(1616,3542139695506580029456),(1617,102266796236867),(1618,1463728159052103746),(1619,16980345037),(1620,262470492258837264976979705860),(1621,9224389965831564861542),(1622,16980476133),(1623,414363603458826259),(1624,53330676416537),(1625,628943666104088004931225632864),(1626,1139548708125704244),(1627,1139541008322428956),(1628,139104126533676),(1629,1139541009933041716),(1630,8560320698775345209508),(1631,1139541012483932224),(1632,8560194579840010862688),(1633,1139548708125802560),(1634,139105000005852),(1635,32439284260889),(1636,549473243359535130),(1638,8781713156156524609741),(1639,9335106465118758625376),(1641,6174711875),(1642,130857454665886),(1643,1148555358362910816),(1644,105014837387408),(1645,571991241227903023),(1646,999917875270656096),(1648,130857723044016),(1649,140204243247326),(1651,486447590608248900),(1652,549493036313624595),(1653,549493036313698323),(1654,1139541012484096084),(1655,53332488216599),(1656,16980418780),(1657,14227767355),(1658,76774906833566600851537992),(1659,106114550341728),(1660,3984965149814021595204),(1661,12953428128),(1662,7969961801734012739720),(1664,631424986975536369779744694342),(1665,1071986467646316702),(1666,1769950941131726852),(1667,980480551153514194351503556624),(1668,14227865684),(1669,109964116230281),(1670,25390246441303525124358148),(1671,8043699253277296402579),(1672,8707723487088370548897),(1673,68916889258320926755881160),(1674,60480119693379),(1675,8707894651364618895560),(1676,609131789255712046175146475545),(1677,12953567328),(1678,38387305919409498479984711),(1679,139100771557460),(1681,138550948388987),(1682,128654404575399),(1683,262466260354309245034253475844),(1684,55528894382085),(1685,1148555360443162791),(1686,14228602964),(1687,53330676473887),(1688,139102516625466),(1689,106115691372640),(1690,8191327264457341788313),(1691,16980443365),(1692,53328260309014),(1693,572010485164728400),(1694,16980345051),(1695,102261359853621),(1696,959368987359330362),(1697,140200686116960),(1698,116560379936792),(1699,16980476115),(1700,139104999923925),(1701,16980336853),(1702,495452590436966473),(1703,75565907348601459046580370),(1704,127555161325607),(1706,4058752127208035762198),(1707,10256772556582583205911),(1708,1139548155215544344),(1709,106115154444432),(1710,524924963852258191613712850969),(1711,990910679707459780),(1712,1736771),(1713,51682885673030),(1714,74356907868128918665347224),(1715,69825498669118),(1716,9335106469518751998149),(1717,130857723101342),(1718,14227767351),(1719,15570616453),(1720,1139548160517644384),(1721,17046683700),(1723,486445941139087396),(1724,9335106465116410019864),(1725,110512731004965),(1726,16980476091),(1727,9224480046622352777363),(1728,9371909829040116768836),(1729,99517815881786),(1730,269901457261869364899290955780),(1733,1215534909826863055777139390102380245076385796),(1734,135255702298726),(1736,1107986125794902118),(1738,130855843995824),(1739,100065826226228),(1740,53332622319625),(1741,9224480047171974373538),(1742,12953567390),(1744,109963310735432),(1745,9335047913917569835025),(1746,572010484828872721),(1750,17114833116),(1751,1112518865903722669),(1756,55531042054197),(1759,468430992672432175),(1760,14610258206123582955552),(1761,7969817686545936883848),(1763,53332018634781),(1764,8375812720143709257879),(1768,16980475997),(1769,6778429485),(1770,436899745752399889),(1772,572010485097168925),(1773,55529028624429),(1774,486445941139349572),(1775,486445941139087405),(1779,202679577364086801),(1780,16845996219),(1787,1026937276964839561),(1789,463926291520135173),(1793,40134322102277),(1795,117658147291287),(1796,16980418724),(1799,572010483352526877),(1803,1148555360443310255),(1805,1144042962843959422),(1808,1067478470241067140),(1811,1026920231715242012),(1812,1031448573777617077),(1817,119988322805685196995837956),(1819,1031438677367636101),(1822,127555161342085),(1826,1076489519128772784),(1827,116561924391109),(1831,463926292795432998),(1833,436899746289295377),(1835,36876296268389996135145517),(1837,127558718242949),(1840,1044941227429077125),(1841,65965413987461547400737329301910863876),(1842,12214255644),(1843,125907034874022),(1844,135252481073327),(1845,8560190061397178253444),(1848,121502813560905),(1849,139105000055013),(1850,1107991623756079270),(1851,1044945627421900945),(1854,3837377684774920298501),(1855,436896996301971481),(1856,139105000054957),(1857,119989614221898740826284083),(1859,463926292661215268),(1864,1139540462795399294),(1866,436884901942714397),(1867,15906676954),(1869,12483076149),(1871,16980590827),(1872,986392784549593245),(1873,16980345019),(1875,1581216),(1879,69827176415279),(1881,16980467932),(1883,59380406591561),(1884,1148547663123841200),(1887,130857454641328),(1892,869297544165146778),(1893,1139536614504374429),(1894,9335106465120168362038),(1895,69822948237350),(1896,16980590797),(1899,35738087776304),(1902,16980222109),(1903,69823350923296),(1905,90716957892709),(1906,3579082728196762968068),(1907,1107991623756079127),(1908,3800484189480675581997),(1911,990910679573217413),(1913,15053110669932885622814),(1914,1062977069368344687),(1915,436884899660742664),(1916,9335106465120168443968),(1918,4058752127208773902383),(1920,9408965512754617884891),(1921,76473192162263870943240276),(1923,139102516387966),(1928,1053962173263970376),(1930,972888033719361672),(1932,628940038847004806276113907838),(1938,436895895246839833),(1940,1053962173935091798),(1945,9372085528807870210174),(1949,1148520721598955670),(1960,8560081975006120378393),(1964,1148518522240049296),(1968,1071986469257224337),(1972,1053967671761666148),(1974,1053962173263577112),(1975,12818325536),(1976,8228112653018759348398),(1977,50583239434245),(1978,140203706245335),(1981,1148522371134759059),(1983,1062977069368483985),(1988,14831771733),(1989,12282405037),(1991,139102985338924),(1995,138549338022041),(2000,89070979194932),(2007,572010483352559645),(2010,1044945075854147736),(2011,1044935730676400291),(2014,69825498456095),(2016,434195),(2021,9335178526562430001284),(2025,59380608049219),(2035,9335119983066211582004),(2037,779214005940240520),(2038,1139548708125507612),(2039,9335183035111336116296),(2043,8449581680390435315910),(2044,7379400247656378327068),(2045,16980074669),(2047,64683877601354501627150358),(2050,14499438113599665651716),(2051,117656267792451),(2052,1416248422593385538386665881712020217504440336),(2054,102816485154860),(2055,571991241227755547),(2057,534852968530387177594783252633),(2060,1787968635558502404),(2062,3837386685926861209608),(2071,959366237305110552),(2075,102266661806138),(2080,6752080344761529720905),(2081,6752080344761731047497),(2082,138552760770722),(2084,9076816018191502762162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480438 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33dc41e8d3910bd 0x41c12b8ad71556 0xcc6394589805e 0xf745cd8a190206) (w 0x40e3408d248067 0x116c27884490065 0xd6c017835d0b12 0x293c2ac86f70dd6)) (q (w 0xcc5868bf48067 0x1bac1ad835d0206 0x293c44085590dee 0x1566399889a8067) (w 0x40c06c837317e9 0x1564375835b06ba 0xca452788810892 0xce22d84f10066))) (q (q (w 0x22144e68a4f1101 0xce0178033074a 0x14c404589d100dd 0x346c017406f89aa) (w 0x1fb206cc02f1a66 0x313c449410380b6 0x22741d2888506fe 0x40a1b9c02f0762)) (q (w 0x2e2c017410395ae 0x325c359870c8893 0x4dc61b84d3020e 0x79c42f856b18a2) (w 0x31bc2cc84490366 0x116c19e87450e8e 0x1c54545809906fe 0xec444e83a5110a)))) (q (q (q (w 0xdcc081883d0a0e 0xbc1d683af01b2 0xdce24c88ce8207 0x251410580390ff9) (w 0xeb608180330e16 0xc3444287211611 0x1126017889b066a 0x112444080d1004d)) (q (w 0xeb401982171c0e 0xb3c42f44498266 0x11241ac8b4b0ad6 0x85c22d80d90206) (w 0x31441e342cf8066 0x11241ac8207059e 0x135408180d90066 0xd3c22d83ad1126))) (q (q (w 0x410c4494103805e 0x40c44684390e16 0x2234821825a840f 0x10c0a742cf8206) (w 0x224c5cd825b0a76 0xd741af83af059e 0x1ce4081845b09e2 0x225a0a7c02f040e)) (q (w 0xc9c3fe8b61047e 0x85c22d814f0652 0x53e081888d0066 0x2204013812b1ffd) (w 0xcc10b845b1376 0x2214167c14f020e 0x225a193c02f074a 0x1ff412d823f1d0e))))) (q (q (q (q (w 0x116c47d8893128a 0x41c081888d042e 0xcc193820b029e 0x81c16788851cea) (w 0x2bb444d4033805e 0x3640178033113a 0xce4db8880805f 0x206cc31719d1)) (q (w 0xb82081c4c90a62 0x3d4019414f8c56 0x255a103c02f1106 0xc84153420b8b32) (w 0x21c01f8620854f 0xb86678889a859f 0x4445648dad1139 0x1e2a18bc02f1106))) (q (q (w 0x3ec42f43278c5a 0x22041cb88871682 0x20f40178883139a 0x12c1934329840e) (w 0x2e3c624844f088e 0x1ff2193c2c90ca2 0x3f407486ad14e2 0xc9c20283ff123a)) (q (w 0x2adc084851f0652 0x3b3c5648bcd1346 0x138c6d6889d0e2a 0x273444083171126) (w 0x10ec4448313198e 0x20f4170889709e2 0x3e3c0178883040e 0x1240258b4e840f)))) (q (q (q (w 0xbc76b888285c3 0x2b6406f888c862f 0x315c3b9889300d6 0x6c3258739079a) (w 0x2f5c295888c864f 0x16d41938891040e 0x1f5444b8a771876 0x1440e243278e36)) (q (w 0x33c45e488910653 0x2232193c327113a 0x1c7c4488207111e 0xc9c37a84c30e3a) (w 0x39cc0ea84fa840f 0x1b5a193c8910e3a 0xc9c61d86bb0992 0x30ac44881e5113a))) (q (q (w 0x15842bb85870b06 0x81e18b82e3040e 0x1db43c78d5709e9 0xc9e0288dd519de) (w 0x1d7a1a7c0ed1101 0xcc40fd887b1f82 0xc4c444860b069e 0xf3462b802f1106)) (q (w 0x1e94054876c875b 0x3f041988d2f07aa 0x225c1a783810626 0x315c1a282bd075a) (w 0xc4c1e688891122 0x3a5442f83170702 0xaf60178883040e 0xaf44db80fb1101)))))) (q (q (q (q (q (w 0x220c1038e9510be 0x17c17b4207805e 0x81e103889a857b 0xbde1038d7d1109) (w 0x1c8417b8d491875 0x4f217bc207110a 0x67218bc40d0046 0x436086900f0b4a)) (q (w 0x22020cec2f71121 0x315c1038885201a 0x35f20cec19d079a 0x26dc44142078b1e) (w 0x6760ce82f7805e 0x267a1a7c38b068d 0xeb661b87631ee6 0xf1e20d857719e1))) (q (q (w 0x261220dc66f0cd9 0x67444d44498a56 0xabe2b882ae833b 0x142a227c47b1875) (w 0x338222dc5831982 0xbdc21245599456 0xcec07882a685ef 0x9e41e80e1004e)) (q (w 0x30aa153c3c71959 0x1cdc39885770e3a 0x4240c843c797ba 0xcec1848347068a) (w 0x303430882170052 0x192c2f98d1b06fe 0xcbc0ce88871112 0xf9a014c02f1106)))) (q (q (q (w 0x10c451584c9081e 0x225c1e386850052 0xa60ce8887054e 0x1a140148eb71119) (w 0x22441538897078e 0x1ccc38f8c3a8053 0x1c743e141918e6e 0x6442bf85931856)) (q (w 0x182c0ea8a26833b 0x1b480c877e83ab 0x102c09e817b0136 0x15ac0e18a27080e) (w 0x67442f81d50876 0xbdc44880270052 0x9e40318c3e80db 0xb140bd867103fe))) (q (q (w 0x202c1a283690e8a 0xc4c1cb847f0e8e 0x1c7438f88851856 0x1cc46be889d0e1e) (w 0xbc4418889140e 0x67442f856b0386 0xbdc01380291122 0x9c0368cb8804f)) (q (w 0x6ec1cf810c804f 0xcc013889a8053 0xdda013c02f1106 0x39c439b402f874e) (w 0x18e38a81728067 0x1b6390849911d5 0x1d9204dc70b0a65 0xcc4063854b043e))))) (q (q (q (q (w 0xdac464874718de 0x31e38a830b1592 0x3c0c086c71d1ce5 0x5ce24c8cf10812) (w 0x214a0cec4871195 0x1242089c85d0226 0x191c05d41d5845e 0x2ee301825d0872)) (q (w 0x7a212ecf6109a1 0x232469341d983b2 0x1b4a0f4c71506d6 0x56423e83c51432) (w 0x1faa13cc6590bfa 0x1adc25588050b3e 0x311431782c9187e 0xa7c0bd42a78be6))) (q (q (w 0x1944153843d0c2a 0xa9e34486870be6 0xf5c0cd87410955 0x311430a82c90536) (w 0xa9c1f683eb1a2a 0x17cc0e485d90baa 0xa9e3288e530d0e 0x334c43480fb1225)) (q (w 0x185411088a5054e 0xa9e32885f307d6 0xf5c047838711b5 0x15842e78a770966) (w 0x88414d88a5054e 0xfac4938615088e 0x1a1432885f307da 0xbde14d83da854f)))) (q (q (q (w 0x17cc32886110c2a 0xe7e1658efc86d3 0x13cc26c84d71349 0x2144783883a878b) (w 0x29ec41f43c790b6 0xe7c1e9442590a2 0x7440de8783090f 0x109600e84248923)) (q (w 0x21ca299c0ef17f5 0x14ce299886101ea 0x14cc4208a05078d 0x158c27943c7884a) (w 0xf1c2158b82884b 0x1fac3b184df084a 0xda40e481cf0922 0xa6c3438689054e))) (q (q (w 0x184411082230436 0xa9e2f986510c2a 0x15cc1eb8e531939 0x20143f9894b0d6e) (w 0xda63f5876b0fba 0x26341ed81d10ef5 0x106c064850e87af 0x86c1eb894309ba)) (q (w 0x1a1c3388c0d054a 0xffc20083eb06d2 0xb245c182a7080a 0x393c2f9842b0c5e) (w 0x6644ab42a58ca2 0x137404283d78a1e 0xb2415489430f5e 0x106a042c42b0c5e))))))) (q (q (q (q (q (q (w 0x1e0c3b18d0509ba 0x2e0c042898d000e 0x1096215862f0592 0x166c3f9894b0c51) (w 0x3034343876b0fba 0xa94173842503f6 0x10141ff840107d6 0x18bc1648b83054e)) (q (w 0x194472785f30856 0x15cc56f8a0c854b 0x20143f982e70d6e 0xda63f5876b06d2) (w 0x175c248c19b07a9 0x6f469782a9087a 0x12ec6cc80ae89bf 0x1e0c04e82e703a2))) (q (q (w 0x1ea43fb84df0b62 0x4014065841a813b 0xf3c21e82a91a0a 0x1eac2d885d50ba2) (w 0x1ab43b8876d0ffe 0x2be72983eb0ec6 0x2bc0de84910ba9 0x1fa42b98e53004a)) (q (w 0x303410d809d0efa 0x19c435682a5080a 0xfac20083ff06d2 0x1a1c32885f3054e) (w 0xfac1ff840106d2 0x7443c14025854e 0x10f4154409d837a 0x2be0cd838b0bae)))) (q (q (q (w 0x12ec1b4c53f0bad 0x317c35b44919ca6 0x80462244df900e 0x150c2a0843d0dd2) (w 0x167c05785d50bae 0xaa2057c6510be6 0x10f43748c450402 0xe342ea85d70a82)) (q (w 0x2bc25587410e7a 0x119c2f984df0f56 0xf54057c6510922 0x150427742a9854e) (w 0x80c0ff86e9188a 0x7fe2f9827b0542 0xe1c0ff8221078d 0x16743898747079e))) (q (q (w 0x274255877b0f66 0xaa40de81d1039e 0x1014200802508ce 0x9615383ff054a) (w 0x7fe2a485430ba1 0x80e1008d050499 0x9ee2a385410ba1 0x17440de894b1de5)) (q (w 0x1fac38885730bb2 0xf1a0ffc7e903fe 0xab460682911962 0x9ec3f586870ce6) (w 0x18c420282030dd2 0x94317843d03fe 0xfac20083ff054a 0xa8632885f3054e))))) (q (q (q (q (w 0x30341488ef7078d 0x1a1c3398dd30523 0x9ec27087eb0196 0xa44339427b8be6) (w 0x1762148c5f30d0e 0x7443b6436986d2 0xa443ee8369037a 0x8043b183110192)) (q (w 0x1eac3d8827b0dd2 0xfac0ff82a10f5e 0xa9420283ff0802 0x18bc21f843d0c62) (w 0x194415385f3004a 0x34bc17387828193 0x86c126809d07b6 0x1fcc3b58687181a))) (q (q (w 0x2742ec83690ae6 0x18c421e80c90f52 0x17cc32880250c5e 0xa9c1ff840107d6) (w 0xb942f98486804b 0x18ba012c651004a 0x365c42040c9887a 0x8065a1802483ff)) (q (w 0xaa42eb87410b61 0x31147278631087a 0x1ffc01281c9054e 0x80417382e50ee2) (w 0x5c213dc5f30ca2 0x10f4317841b019a 0x10941c685b10bae 0x86c14c824d0ece)))) (q (q (q (w 0xffc5068687181a 0x9ec10187710ffe 0x1eac3c180250392 0x80417282e70eda) (w 0x194415383eb080a 0x2bc06440cd8be6 0x2be32885f306d2 0x246a064c29902e1)) (q (w 0x303434387eb100a 0x175c21e862f0192 0x3347de819b0326 0xffc1f585f3015e) (w 0x940e48651054e 0x944e0820105ca 0x2be328896e804b 0x32634386890fd5))) (q (q (w 0x3364608211108d 0x214a100c2e507b5 0x40ba101c8510a3e 0x884644427b8fb2) (w 0x217441f8c5f0523 0x1c2c4f685b904f6 0x84442888530406 0x9ee1bf833d019a)) (q (w 0x217438185b914b5 0x214c101838d09c6 0x80e1bf884110a2 0xa866ed838d1ae5) (w 0x235c62f829103fd 0x335a066c2a1019a 0x1c0c2dc85130dea 0x3d445841ff8a4e)))))) (q (q (q (q (q (w 0x7fc4ac88cd1bb6 0x9ec101837f019a 0x2c6450140cd8086 0xd4c46a870b03ff) (w 0x80e271851f0c16 0x147c10186eb03fd 0xa4445741ff8086 0x7fc4658913025a)) (q (w 0x94305843b18be 0x258a096c5f3015e 0x10ec150812d03fe 0x27b2096c2e7004a) (w 0x1c6c66b41ff8a3e 0x1c0c2dc81ff1332 0x9421d8043025a 0x1c6c4b5412d86fe))) (q (q (w 0x80c5e4896a8407 0x1c845e44203804a 0x25b41c3896b11ce 0x33409689590406) (w 0x2bc1ed83d505ce 0x33601285f30876 0x3360668ee907b5 0x4b627881e515b1)) (q (w 0x35740e58195115d 0x244c727860b038a 0x8844cf88ca8407 0x65469688af003e) (w 0x2bc10189630c16 0x19442f9862f0d56 0xc3c28a401f8856 0x8844cf83310622)))) (q (q (q (w 0x6562f989271172 0x2141b180991505 0x18bc3558247113e 0x2d8c3aa42038856) (w 0xf5441f837f0a5a 0x86c1fd8203145e 0xab460686111fa6 0x160c38d8a770d0a)) (q (w 0x2bc7278025032a 0x10ac2f9862f0d56 0x334328812d003e 0x80e1ea82a10402) (w 0x1cbc36b84c51969 0x303434281950b06 0xb8c17380850436 0x94452820307b6))) (q (q (w 0x18bc35580af1c9e 0x4b400f842b0be6 0x7e10080cd0ca2 0x16a438983910e8d) (w 0x328434380c90d6e 0x17cc328862f181a 0x1f841f582e50856 0xffc25f87df0fce)) (q (w 0x136c4ab40cd804a 0x1dd43bb80c91a0e 0x65634383ff07d6 0x144426d810f1419) (w 0x322100c42b12ae 0xb3425588050b52 0x654026820117a6 0x18bc606844d0d0e))))) (q (q (q (q (w 0xb9421585f30ca2 0x33420283ff07d6 0x42c28740cd9446 0x1363bb8767009a) (w 0x314c0268d0712ad 0x1361ff83eb0856 0x13743b381170ed9 0x42e21589570a22)) (q (w 0x1d9c1a3838b0ed9 0x65637384dd0a12 0x65420d84cb0a1d 0x10ac317804d0216) (w 0x17cc1f58e4f010a 0x40143f0404d8ca2 0x42c25f819b0332 0x214026844d1942))) (q (q (w 0x393c21583eb07fe 0xa6c30885f30ca2 0xb9406682230436 0x13601285f30ca2) (w 0x1a2462983d71941 0x18bc3088447171e 0x9421585f30ca2 0x17cc31782c90436)) (q (w 0x2b4c727842b0ca2 0x37ec511842b0ca2 0x25e45048878810b 0x10bc45040cd92ba) (w 0x23c44e688ba8217 0x6561778aed011e 0x1f12100cd8112c5 0x67610081e5033a)))) (q (q (q (w 0x271470b825f13a5 0xfd42c184ff1406 0x28ec38d84770202 0xc8c37888c31b5a) (w 0x28fc3ab42018672 0xb45378d2b04de 0xce41008e611ade 0x2fe46d681830de2)) (q (w 0x806563871b0fa6 0x1bfc2ca80a31e01 0x35c0f9879b04be 0x2b4454d8a6f0766) (w 0x281c24f8a3b15ba 0x36b40c1871b0fa6 0x80419d823b158e 0xecc12f879a8147))) (q (q (w 0x1f4c51d8ae514de 0x28a100cac70e36 0x2d62051c2010bfa 0x1d52055c0ab1d5e) (w 0x16345b8420185a2 0x9ee3478fe68407 0x3162148c2fd004d 0x1efa150c42b1a02)) (q (w 0x9a152cc6b04b6 0x2f5401342a7951e 0xc4c1cb8ace8553 0x22d432888a8859b) (w 0xce64a0800085a3 0x24a21a9c5a30ab9 0x162c1b04363904a 0x161c03843c7984e)))))))) (q (q (q (q (q (q (q (w 0x2a6412f4071878e 0x8e611c8026878f 0x25621e7c4991451 0xfe21ebc85300a2) (w 0x14442b441b8c06 0x3c00b83f4884b 0x3b2c013442f8032 0x33c46b48836887b)) (q (w 0x154400044478cb6 0x3761d480dc889b 0x19ca1d4c6611b5d 0x29da139c6af04e6) (w 0xdc44f44878b1a 0xce626483388923 0x1b6a255caaf0675 0x1e4a25fc2e3154e))) (q (q (w 0x160c39b44cb9792 0x132c427869d0f26 0x1a743ca44cb90b6 0x277c59b44db8d1e) (w 0xc943908ea30e62 0x27041bf838d1082 0x132c3c989191076 0x270426544df90b6)) (q (w 0x29ec26f8843070e 0x137c42189cd107e 0xc9c1a344cb8f26 0x90c21b8b1a864f) (w 0x9061208026886f 0x6a26fc4310e01 0x1a747b644e18b72 0x13fe38d827889df)))) (q (q (q (w 0x3dd427f868f09dd 0x161c7b644ef82b2 0x13bc21a87f089ff 0x3332277c85b0876) (w 0x145601f85098d32 0x215a299c71b1da1 0x214c3ea842b0236 0x14cc7b685bf17ce)) (q (w 0x23b42538a590d56 0x1c6c27787050762 0x14ce215811a894f 0x1a747b685770e65) (w 0x14fe503871b0d1e 0x85c743454190b6 0x27c403982b910a2 0x2a0c17f8b7d0a87))) (q (q (w 0x9c34f871b06fe 0x13bc2538845004a 0x21422a3c85b0a82 0x150c243883b1402) (w 0x17042df82ff1eda 0x1aec08d842b10a6 0x1d5c3aa85990d56 0x9c34f871b0e0a)) (q (w 0x13bc2538845004a 0xbfe2a3885b0a82 0x117a253c57709fd 0x13be32580250442) (w 0x281a27fc7271469 0x13146b545418d1e 0x161c42787308a87 0x129e12284a70d1e))))) (q (q (q (q (w 0x103e2648431081d 0x1ba2093c12706c5 0x350c68d43638626 0xc7438d8adc8a8f) (w 0x2de441d81c91ede 0x1526265885d094e 0x152e2a489cd107d 0x1722aeca35004d)) (q (w 0x15ce3328823042e 0x3cec0d78a9f0f82 0x17cc4258631048e 0x1d5c4d982ff0c96) (w 0x21741dd87550d56 0x371c42842ff8996 0x33c46bc8b371076 0x1d5435d82ff10ae))) (q (q (w 0x152441f871b094e 0x21742a588430776 0x273442142ff8996 0x152617f884505de) (w 0x20fa050c0e90141 0x251a2a4c0a10a92 0xfec513454b906a 0x152c596884a8b13)) (q (w 0x15ac57683df1516 0x129c1818ab11076 0xbfc422854910a2 0x211217fcbc110ae) (w 0x91c52945498996 0x31022cdcecf0e8a 0x1c7435382fd0942 0x213a17ec721109e)))) (q (q (q (w 0x102c27d459f9dba 0x55c0aa8277134a 0x15ac1b582cd1192 0x215c38784a7108e) (w 0xe5c427847f0932 0x2104189871b10ba 0x210c2cf883b05fe 0x55e17e80270e42)) (q (w 0x214417ecb370489 0x40ba0abc71d02ae 0x12e4398447f9476 0x284a25cc157048a) (w 0x1aac22a851d08a2 0x44c5648745020e 0x21041cb87150e72 0x1ed4253853b05fe))) (q (q (w 0x91476885950aa2 0xbfc420811302ae 0x1652228c4a70e72 0x914768845109d2) (w 0x210408981571ab2 0x44e253873905fe 0x10e417f42458972 0x55e375815688a3)) (q (w 0x18241bd44559356 0x28a25cc31f129e 0x44c42e87530d8a 0x154c2ab84b91086) (w 0x1cc4399857b0aa2 0x3a7c7b640a382ae 0xa22089c1571da2 0xdec1d382131ff6)))))) (q (q (q (q (q (w 0x55c18f8bc5129e 0x84e2ab855308f6 0x28c122801b10b9 0x210c2a8815708aa) (w 0x44c0ab87330426 0x44e3b887e28147 0x3f2a109c581184d 0x1ca445743a7882a)) (q (w 0x15dc2da84a4882b 0x12e634b8d7088ab 0x22fa2cfccfb004d 0x15452b45a3803a) (w 0x10cc02f8431058e 0x9a02ac5711132 0x198c48042b18562 0x169e0cd89148b4b))) (q (q (w 0xb2e16482cb14a1 0x9a13ec27d004d 0xe5c06343cf879e 0x16a637d895e818f) (w 0x16de49d80d11159 0xabe2718523055d 0x16ee1bf8b391441 0xdd22e0cab3004d)) (q (w 0x1c0c5e543758e42 0x8d611a80268b87 0x9a17cc2f9004d 0x8dc013422b8456) (w 0x172e3528026846f 0x9a2e7c69f004d 0x1a4401345ef8d42 0xae615c80268be3)))) (q (q (q (w 0x9a159c2b3004d 0x1e401345fb8d4e 0xad615a802680f3 0x1f2144c28f0511) (w 0x1dc013407d851e 0x182614786a880ef 0x9a03fc28f00fd 0x28b4013407380e6)) (q (w 0x186653f80268c2b 0x9a30dca69004d 0x2a4401346299502 0x191e55a80268c7f) (w 0x9a32cc28f1721 0x2ecc013466b971a 0xbb617680268cdb 0x3492337c9d9004d))) (q (q (w 0x265c0134673851e 0xbd617a80268d03 0x24b20b4c28f02d1 0x2fc40134691851e) (w 0x25604a80268d27 0x9a13fc27f004d 0x3fac013469b9a1e 0x1a867c580268d3f)) (q (w 0x9a0c4c189004d 0x17b401346a591c2 0xbae17580268bdb 0x9a256c4ad004d) (w 0xa3c56546a79512 0x1abe41080268d53 0x9a35ac969004d 0x3a0401346cd8f6e))))) (q (q (q (q (w 0xa3e14789e88dbb 0x9a36fc709004d 0x5f401342318462 0x1b86688802682fb) (w 0x9a37ecffb004d 0x2b8c01346958d2a 0x1c2641880268e0f 0x9a393cd03004d)) (q (w 0x30c01344a18942 0x1cfe4c580268187 0x9a1d4c3a9004d 0x127c282402789fe) (w 0x1094481449b8936 0x13fe2f982a0884b 0x3c3a2c15d1091 0x102c599474d802e))) (q (q (w 0x1096212895c8ebf 0x22fc46580511081 0x9042e586228ecb 0x172e2bb8c2c8483) (w 0x188e351858714ed 0x3882351c0190e99 0x2243cf89f9007a 0xf1e1e3826c807b)) (q (w 0x1d3642580511265 0x1a8a3b9c99910b5 0x121e39c8e91090e 0xd3a3bbc62717b1) (w 0xe450f4117822e 0xaa62c782a90c3a 0x2651081f30011 0x39921a7c5010c41)))) (q (q (q (w 0x1a6432945018616 0x32cc5748e1b00d6 0x197c20b8ff70892 0x1e2329c52b0992) (w 0xb407f83370442 0x386c28284a309ce 0x3fe19781331806 0x25ec07f86050da1)) (q (w 0x14ac26484630ca6 0x17bc2f88e1a81ff 0x25ec07f83370442 0x10e46c640ff8ca6) (w 0x3fc2088c310947 0x17c417c8bce81ff 0xfec2088a230442 0x14ac264806b08b2))) (q (q (w 0x3fe07f865312f6 0x26047488dd30b9d 0x3fe329897b01fe 0x1f342168d510c65) (w 0x894110876305f2 0x3f0422f8217043a 0x141c4fe864b0be6 0x194c4bd866501fe)) (q (w 0x3fe278892b0876 0x139e28f85750845 0x235a2f8c67d0565 0x266a329c9b718d2) (w 0xafc09e86370096 0x2aa43428d708cfb 0x8844788d771302 0x26023bdc6511542))))))) (q (q (q (q (q (q (w 0x3fc49f877b02fa 0x33dc13e82b282fb 0x235c10b83a50cde 0x27344db833711e2) (w 0x5f44bd858f0522 0xf6c33e83d48ef7 0x3fc49f877b1212 0x18dc4958c768cfb)) (q (w 0xb9c17283d51c06 0x19f407f893f07b6 0x4f402389f681ff 0x25ec1818337042e) (w 0x3fe07f890902fa 0x258c02886531211 0xbbc46b40ff81fe 0x5f64e689b711e2))) (q (q (w 0x24ac0be83a31211 0x3fe6b9898101fe 0x21fc0e189b51791 0x33d20bec0ff17c6) (w 0x23c45d8db90792 0x2e641bf8c6911ae 0x258c0e089090366 0x2f8c43f81c302fa)) (q (w 0x327c245465381fe 0x15dc2c38d291c36 0x235c1bf830b0ca6 0x6cc4958c691732) (w 0x70448481bf0386 0x22ec07f8be310fe 0x2fb466240ff811e 0x23c45d80ff12f6)))) (q (q (q (w 0x3fe4da817d12c6 0x26020bec605142d 0x1bdc34040ff81fe 0x20020dfc5cf0e62) (w 0x2db2234c68b08d2 0x336437082b5046e 0xbd446183e70a36 0x218455085cf0322)) (q (w 0xc0c4328b9b06aa 0x1c740fa807086ab 0x1cc428d81a30e3e 0xd5418183e707be) (w 0x97a038ca0710f2 0x19944e983df05b6 0x85c4368861146e 0x173c6068b4d1542))) (q (q (w 0xc0c43280710d0a 0x1a747f6407190f2 0x1c603887330e6e 0x2a2c596854b10d9) (w 0x1ccc3e983df0ac2 0x1c6038830310f2 0x3fb228dc69d1fda 0x1cdc1ef871d0eee)) (q (w 0xc0c28d8071140e 0xd841478bc480e3 0x35f476886fd0d1e 0x1c43908ea3063e) (w 0x152e11086fc8a37 0x21841778501066a 0x2f0443c80710a36 0x14c4252407190fa))))) (q (q (q (q (w 0x6642fc80c48a03 0x4144ab82a11742 0x130c434886d1ff2 0x135443e887f0e0a) (w 0x14441d8863003a 0x25a062c07110ce 0x37c062406f80de 0x20ec00e850700d6)) (q (w 0x13c40f2886300a2 0x1e0a062c07110ce 0xf6c1ea82bf06a6 0xa864fc80968333) (w 0x46456a85cd16d5 0x13543c68199037a 0x218c7e080c5003a 0x1c443380511076))) (q (q (w 0x6661878332818b 0x26408c8a831155 0x1d8c3c880c50102 0x21ec00e81990ed2) (w 0x14441d88691f82 0x218c382887d0986 0x219c27881e510fe 0x31c406440c580e2)) (q (w 0x85c11e8879181a 0xba20ccc86110d2 0x3c4070894d045a 0x219c028883b0986) (w 0x218443e886300e2 0x13c40f2887f018a 0x1cc2062c07110ce 0x21f403888670986)))) (q (q (q (w 0x16d4280886c85d3 0x32dc1b08b4d0aee 0x14441d868f0d3a 0x13c40f2887f10fa) (w 0xba4342807110ce 0x21b4774887885d3 0x6641338af70cc2 0x91c125809d1336)) (q (w 0xba40e880c51a5e 0x219c028883b05c6 0xc4c127419980e2 0x26dc4308199068a) (w 0x31402883d507a6 0x1bf20ccc07110ce 0x21847e0899f1852 0xe041c48865049e))) (q (q (w 0xba4697805110d2 0x1c4433887d018a 0x154451240718332 0x6c6d687311da2) (w 0x130c0f2887f018b 0x3120ccc07109e2 0x16da062c0710e36 0x2e6c03884f1063a)) (q (w 0x2182174c19910ce 0xba643282e9139a 0x1840d181f5081d 0x9b41f383df016e) (w 0xd5423e83031c7a 0x3b3c12388b310f2 0x31443f82e910c6 0x1c40cc886710ca)))))) (q (q (q (q (q (w 0xba638b8924818b 0x2340a2857110e9 0x34c1d5869110fe 0x170414980d501ae) (w 0xd9418f89eb1476 0x26dc430408d8e42 0x219c03880c5011a 0x21fc2e78278811b)) (q (w 0x13c43058ddb0652 0x93c430872100e2 0x23402880c506ca 0x85c65b86bc81a7) (w 0xc2c06988790662 0x234028824f10c2 0x236062836500e2 0x218c0cc8ae710cd))) (q (q (w 0x1c603880c5011a 0x21f2046c4c50e4d 0x226452b407180e2 0x316218805f058e) (w 0x40ba069c4e30805 0x3d407480fd02ba 0x35e38186fe81ab 0x346a0a2ca0b01a9)) (q (w 0x199442640098012 0x3fb42be8ca682bb 0x21f403888730e3a 0x1ccc347857c8333) (w 0x21cc0cc824f8e62 0x19ba038c87d00e2 0x7ac038419999ee 0x1ccc0868f3284f3)))) (q (q (q (w 0x3fc42e42938932 0x1c21a9cb9b058f 0x2f8c03843558b0a 0x23c6e988ba86c3) (w 0x17c6e1806e8807 0x2cbc49f806f8a62 0x14442e82111282 0x235c32382ef1212)) (q (w 0x140620189810e42 0x19b429680e31e31 0x113c70d84e511ae 0x1c842c187090966) (w 0x100c28089631302 0x25ec07f885d1646 0x258a07fc08f1176 0x33c425c85611692))) (q (q (w 0x84407f89810932 0xd8207fc2c711ae 0x3fc04788bb1b8e 0x65446b421192c6) (w 0x846149821086c3 0x23c46108da30705 0x173c37e80710e5e 0x24fc012892b17c6)) (q (w 0x25ec04788bb136a 0x84407f83611212 0xb8c1bf899c8423 0x2f8c0388b431382) (w 0x84448480ff11ae 0x1a52108c8d706a6 0x23c4192892909de 0x27044b1837f139a))))) (q (q (q (q (w 0x3fc5f180711b8e 0x22ec46b8b9b1212 0x4345de4293811e 0x3f043e588f11d46) (w 0x371c03883cf0e76 0xa4c4bd886f12c6 0x22ec4958b9b1212 0x84407f88d7011e)) (q (w 0x110207fc981058e 0x312047c0ff011e 0x3fe29480c58ae2 0x12a2077c0ef00e1) (w 0x15c421980c5093a 0x14a402f86650d86 0x4364ea808e818b 0x3b45a4856b00e1))) (q (q (w 0x3b459a80708423 0x11841d38df68527 0x3ec03842c788b2 0xd4e4cf88d481f7) (w 0x18821b0c8b90442 0x376c61c43838cc2 0x11dc37b88a70e62 0x20b4192888b08f2)) (q (w 0xc7c196832b01d6 0x1bdc2ae88a6874f 0xe9c196832b01d6 0x2dcc1008a3e874f) (w 0x1a742c386d718ce 0x15dc2c38f28879f 0x331416a8a768807 0x150420142d58e36)))) (q (q (q (w 0x1c6c2e1801b05aa 0x16f42ee8d6a85ab 0x11063478a770d1e 0x1104794869d0a85) (w 0x16d42de871b0b86 0x28641eb88fe8883 0x1a741e786d70a62 0x170c2de85b51e52)) (q (w 0xf5a1e7c4c90e36 0x143425288ff0a62 0x1c6c2e18403079e 0x13c426487970992) (w 0x24d422082d4879f 0xb5638d85c3079e 0x172a1e7c4010109 0x150438d8cc50c46))) (q (q (w 0x15dc2c38c2c87af 0x1504252cdad0883 0xde429e85ae8953 0x45c1e882e71ed2) (w 0x2344475831312ae 0xb542e784d5079e 0x1d445b986d70576 0x6cc3d08a47095e)) (q (w 0x150439c8cc50bd6 0x24c45418a7506fe 0x12a402884a70a62 0x100a15dc71b0036) (w 0x149c15d85611692 0x15042548051094e 0x12a65e48d2c8577 0xaee38d8a750576))))))))) (q (q (q (q (q (q (q (q (w 0x1092254c71b0951 0x1ca445788cb1bb6 0x173c25483bb1792 0x1cda254c71b0d2e) (w 0x150425484870a8a 0x7bc2a285ea890f 0xaec2a084870a5a 0x9c1448d4e890f)) (q (w 0x31544db8c33063e 0x5c00c871b0776 0x3da427c8d16804f 0x9c4d8870509fe) (w 0x3c00b864f07f2 0x162c2c384030032 0x7bc49885eb0182 0x14425385310a4e))) (q (q (w 0x6c2a0848709e2 0x9e15d808b0e36 0x22c035803d0a6d 0x10c0b58a30890f) (w 0x32fc243852509d2 0x110404489b114ee 0x1c6c00d83d70a82 0x12464f416b89e2)) (q (w 0x18c447b83410093 0xb5447f86ab0a4a 0x1d9409b813d0222 0xdfc278816b0776) (w 0x192c2f988f30132 0x1c6c00d83d71206 0x2f2447e416b8a7e 0x7bc52381d902d6)))) (q (q (q (w 0x9c22085eb0366 0x1c6c2a082bb0116 0x23dc05b8c7a804f 0x28c40cf8d4d012e) (w 0x192c61686850d8a 0x17ac5b98a770be6 0xf5c220890311fe 0x1c6c00d806b0a82)) (q (w 0x5ae36086ab0dde 0x6fa0ecc5e31b59 0xc143ad8c3300fe 0x3c62a86a3136e) (w 0x17ac060858b0b0e 0x5ac382854103b2 0x9c66b87570eb2 0x17cc7b441d98e36))) (q (q (w 0x24c46198d4d08ea 0x31543518531136e 0x17ac06085870806 0x30638d801b0a82) (w 0x67c5b9855f0d45 0x25c06085e31282 0x1aac360816b03b2 0x1d6435886ef0e0a)) (q (w 0x1c6c0138cd70eae 0xf3c7b440278a82 0x9c2f08dac8183 0x9c2ed8736804f) (w 0x33b406089a682d7 0xfd4298852d1e22 0x5c79486a307f2 0x173c65f8019001e))))) (q (q (q (q (w 0x176c662816b0d3a 0x1c6c01385b90b6a 0xfd44d340278a82 0x64007801707f2) (w 0x150438d801b0b6a 0x15dc6d6416b8d3a 0x1a7434b85411ed2 0x5ac3428c0d033f)) (q (w 0x1a8c1fa80de83b3 0xaee00c800f002e 0x24c216ac54108aa 0x16d41b38415169a) (w 0x2d3440b43418e36 0x3c00b8f110ff6 0x88416a83410032 0x1a14013854103b2))) (q (q (w 0x67c2e7869d0d2e 0x5ae2a084a502d6 0x67e0b5857714ed 0x3da20ecc16b14ed) (w 0x193c27f86cb0c3a 0xce44a08f110002 0x1d4c28986c10806 0xfdc61686a3004e)) (q (w 0x5c1fa83f907e6 0x35c4487800f0032 0x6c2a0819f02d6 0x30216ac1d90e36) (w 0x3c00b83f908ea 0x26dc61981bf0032 0xaec78840c1921e 0x1c0c62a84030182)))) (q (q (q (w 0x6c0ec82d50e0a 0x1c6c0b58d71185a 0x35aa00dc541033e 0x17740b585bd0e9e) (w 0x80436b40c18036 0x135410542018d82 0x35c448785b91e52 0x30410090131e22)) (q (w 0x16f42ee871b02d6 0x3c1f983f50036 0x30b435180170032 0x1ae42a0819f004e) (w 0x6e0b58a7702d6 0x151c00d858703b1 0x7ac5e481008037 0xc0c19d83e70dee))) (q (q (w 0x2b8410b82211866 0x59c61c85cf0d0a 0x9e34e800f002e 0x33dc0f980611525) (w 0x11f418183e7081e 0x3c0b380270183 0x2cb47b440278d3a 0x2f042b085830a8a)) (q (w 0xc0c5e78f110e6e 0x9e0138bdd004e 0x4062fa86870c25 0x345a0b5c303179d) (w 0x67e34784710bfe 0x9a0ecc2970599 0x67c78840278fca 0x5ac36d8939098a)))))) (q (q (q (q (q (w 0x1924327864b09f2 0x3c420cfc303004e 0x13147b481eb8ca2 0x19240b586db106e) (w 0x67c2458303004e 0x1fd406f80c08403 0x3c00b83f50ca2 0x80434e8c390032)) (q (w 0x306013819f0916 0x1cdc34e81eb1871 0x9c324848b08b6 0x24e20cfc0c10b06) (w 0x193c32584f902d6 0x3042c18cf1033e 0xca44ae4027804e 0x162c0c840c19206))) (q (q (w 0x1e546678ca6833f 0x6c04780270fca 0x9e1118d848037 0x17cc3258a650c22) (w 0x15c421a41eb91e6 0x82e23e86da8403 0x6c14bc5771a79 0x9d413b89a48037)) (q (w 0x22a400f88b484eb 0x184413b8c82803f 0xdac0bf836d0636 0x1d1c2cc88f502a2) (w 0x54638a853d1192 0xc6c18c802b0ecd 0xaee3b9890682ff 0x2bf213ec27d0331)))) (q (q (q (w 0x94c7da42d58b02 0x1be438a859a8633 0xa3415843418dde 0x4122146c6150522) (w 0x15fc038436d864a 0xf5e3018dc8879f 0x24ba08fc11f1011 0x2352201c89f0006)) (q (w 0x298a220c96b0006 0x3dfa119c6010466 0x16cc0004455899a 0x1a1c72b445b8a4a) (w 0x44e08984bc890f 0xf7c31582db0629 0x97436842f385e6 0x9dc18d836e84bb))) (q (q (w 0xc6e3b68a0d0ece 0x1cc2158c2910561 0x1bdc5ad436f89f2 0x12a6461808e894b) (w 0x23a02ac52f00a9 0x2944cd44af8b72 0x4f431b82bf014b 0x2efa25ccb4107b6)) (q (w 0x41c2eb813b096a 0x3004219863b0b32 0x13fe29084e30862 0x10bc41586f905a9) (w 0x132432f8ff715d2 0xb56224852b082e 0x33cc4728bbb115d 0x26e4313837c8893))))) (q (q (q (q (w 0x1c8454388950df6 0x3141fd819c8a03 0x189c417865b04d6 0x8fc32c8a5506fa) (w 0x11ec2ab8501045e 0x132c2b084930b2a 0xe8c67886db0da6 0x6c34b86611a3e)) (q (w 0x244c1e68449040e 0x33cc47287210e72 0x25820cec2e312c2 0x22bc4e0816d82da) (w 0x81e038891315e6 0x81c0e2819d1685 0x2724265419d80e2 0x7120b6c16d1746))) (q (q (w 0x5b445781730746 0x5b64b08913033a 0xd1415b8a331a09 0x25840b6801a82e7) (w 0x258437e8d2c82db 0xbe423e873e833b 0x34242778414840f 0x10d2135c95d033a)) (q (w 0x96c3f886fb1616 0x23c283826b1326 0x13bc4d9426b82da 0x266400d84151a5a) (w 0x1c14135801d10a2 0x6744ae816d011e 0x9ae6b688ca833b 0x16a426f419d833a)))) (q (q (q (w 0x138421a42b79132 0x1f544b043a38caa 0x23c1dd870517ce 0x1126487819d02da) (w 0x124e0b68bdb011d 0x258434c8b9d0fa9 0x19840b6808f0892 0x2662224c493033a)) (q (w 0xc147ac88511a6e 0x5b404786610892 0x5b66968325033a 0x232a224ce330dc5) (w 0x6720b6c16d03ee 0x34b40b6831f168e 0x22c426980d682db 0x20fa06bcb3f09e6))) (q (q (w 0x3ae0b6805101d6 0x67623d827b1d71 0x1a0c0b0860707f1 0x67445c41f786f6) (w 0x23c04b80b50166 0x6760b68051038a 0x2cbc10785731151 0x58c4588fa106f6)) (q (w 0x23c0ce8c33088a 0x22e426181c5116a 0x5b4028883f074e 0x1d604b80b300ea) (w 0x22e4143809319e1 0x5b4028883f1f42 0x58c0c088c68127 0x130c03a809306f6))))))) (q (q (q (q (q (q (w 0x14441f83a71172 0x1a6c416407582da 0x102403e827f087a 0x3dec141882c80fb) (w 0x23c53a809386ea 0x130c045807d038a 0x5b4028883f074e 0x71453a808e8167)) (q (w 0x2240af807d14ba 0x22e426180b300ea 0x5b4028883f074e 0x29dc45c407581d6) (w 0x5b402881c5011e 0x1f645c85930d3a 0x3e82044c68f1171 0x1aec0fb40b3850e))) (q (q (w 0x5b402881c5011e 0x1f461980b30112 0x2d5c0c380eb0986 0x22e441f83a700ea) (w 0x24a03ec16d00a2 0x714047807d077a 0x14441f83a71172 0x30ca03ec0eb02da)) (q (w 0x2261ba8ea1050a 0x15fc34b81f71865 0x22416b82df19e2 0x1024028883f074e) (w 0x317439840898986 0x1f40448b57030e 0x14441f80eb00ea 0x1d60b688b90986)))) (q (q (q (w 0x5b42618cbb0e61 0x157203ec8b90c16 0x5b445c80898986 0x1bc420380d68127) (w 0x1f7c3ab86b1097a 0xb941bf819b0f02 0x2d0c4e08b2d05ce 0x71445a808f0126)) (q (w 0x28042ec859900fa 0x1d4038856b0392 0x5b445c84c300a2 0xe04172832680eb) (w 0xdc44f8ed70626 0x1f64508051107e 0xd1c174878f1aad 0xc4c1c080070dc6))) (q (q (w 0x22d401b889f1dae 0x15842b185690faa 0x14441f88a500fa 0x22841c2846b1172) (w 0x130c2ae816d00ea 0x23a03ac16d1172 0x152c468407d8f7a 0x24e45e82171c12)) (q (w 0x1d44e689b7066e 0x276c0de86e28167 0x1cec4ee83d507a6 0x2fa4678819111d6) (w 0x1d5c1bf83bb11b6 0x1f4059870519c6 0x5b46e380710986 0x2ce03a89cd0b32))))) (q (q (q (q (w 0x166438283bb0ead 0x35e4778aa9011e 0x267c61484491065 0x35c46a85a701d7) (w 0x5b439d81e51f82 0x3e5a06bc927139a 0x1c406b818184fe 0x5b4028885b1b8e)) (q (w 0x1d405989cd11de 0x371c0c080708167 0xbec0b6805110b6 0x16b400e40d780ea) (w 0x3aa0c0c7050776 0x60446a40eb9a5e 0x1f2c47783a701d6 0x1cec0f28fc1011e))) (q (q (w 0x14442d892701ae 0x5b403a8dc700e2 0xb0c24640d78166 0xf6c1e981d1013a) (w 0x276c3b1877f0dc6 0x7204ec331061e 0x1e3408c818195aa 0x371c04e82190ec6)) (q (w 0x1f438282ff067a 0x2767e0873b00a2 0x2741f68d630039 0x14403e870505fe) (w 0xf540cb8180813b 0x1c1417f809d037a 0x2760b6805100fa 0xbfc00e8f890321)))) (q (q (q (w 0x5b4028807d0e0a 0x35c03a80b3013a 0x2ccc74187d6813b 0x1d2059cc71066a) (w 0x22406b4119866e 0x3ac049408982da 0x24e7e0873b0f96 0x24c6698bc7123d)) (q (w 0x27408c80890442 0x5b403a80d700fa 0x28640ed8cfc80eb 0x2260e1817a80fb) (w 0xc744d780bd06b9 0x5ec0338d268127 0x39c453409d82ea 0x1d425340bd81f2))) (q (q (w 0x1c22075c16d00a2 0x1b7435181198b1a 0x15ec2e7872e82eb 0x18dc052417582ea) (w 0x2d0415f8dd3027a 0x1c840ba40a58382 0x606028816d0266 0x2960e080a507b5)) (q (w 0x296052891f15e5 0xb9c172830b0911 0xf6c5a08333139a 0x29605281878382) (w 0x5b4099871b02e9 0x70425c419780a2 0x60461240a5814a 0x73c76f8b550b22)))))) (q (q (q (q (q (w 0x23c038805102da 0x6040cf80708303 0x9fc05e4181814a 0x5b40c0819d91de) (w 0x2734052807100a2 0x5b44e6819c8303 0x294038819d80a2 0x25e20c0c181032e)) (q (w 0x1444e688eb1a3e 0x6046e980a500e2 0x6062da808e814b 0x5b40998c6502e9) (w 0x2ffc047417580a2 0x5ec14c8336832f 0x15842c883db00e2 0x6c0ba8cf1039e))) (q (q (w 0x5d6052805102da 0x249c0388af3030d 0x845c0418782ea 0x3f0419b8333027a) (w 0x182c03881c1030e 0x860ba8927014a 0x2d520c3c175033a 0xe2c63b419d82ea)) (q (w 0xb2437381cb164a 0x249c5528d550a1e 0xb5449e873b0c9e 0x1440b680a5033a) (w 0x31da0cfc18702ea 0x112437283d1073e 0x4d408783370666 0x3f043278927033e)))) (q (q (q (w 0x24f402581870e76 0x5b4052819d05aa 0x2352087c17500a2 0x147c58889b70136) (w 0x112a04dc58509c6 0x26c4b5842b021e 0xb5449e80210c9e 0x1440b680a5033a)) (q (w 0xd2c46a410f82ea 0x25ac028816d0cfe 0x43c1d1808f0136 0x67416a802102ea) (w 0x26e028816d014a 0x107404d8de905f5 0x5b40ba80a507f6 0x85c1c1409b80a2))) (q (q (w 0x29405e83370c02 0x840ba805102da 0x141c21a40218136 0x241a04dc01d1222) (w 0x5b447e40a58036 0x43e0f2816c817b 0x24a209ac32902d9 0x163c1d44175863a)) (q (w 0x67632f82d2830f 0x1e7a0cfcb9b1481 0xbe425641c5860a 0x79652386e083b7) (w 0x25420fbc47d1525 0x8f415e427f8cc2 0xa16330828a8507 0x572143c087086d))))) (q (q (q (q (w 0x8d4158415d860a 0xac637889c28517 0xce20a0c3a50281 0x21c28a42bd8a62) (w 0x9ce2fc8272857f 0x121a161c3eb1951 0x15ac04442d38e2e 0x136173804c8113)) (q (w 0xada152c09b0549 0x841d042b78ae2 0xba623884a085af 0x63a187c39d19b5) (w 0xc1401e418f8be6 0xc1666983c4807b 0x23a193c705011d 0x1c8c04743298e06))) (q (q (w 0xd1e392808e8673 0x23a1a5c5fd011d 0x56404743758776 0xe0e35d808e82b3) (w 0x23a1c2c6c1011d 0xeac047439d8762 0xe8e2df808e8743 0x23a1d3c3c3011d)) (q (w 0xecc04743a98782 0xec61da808e8757 0x23a1d9c3bf011d 0x16f404743b5877a) (w 0xef63ac808e8777 0x23a1dfc755011d 0x1d4c04743c18eae 0x23e3ae808e8787)))) (q (q (q (w 0x1121e2c7390b91 0x1ce42e340458e72 0xfae39c85c487a3 0x1c21e5c7390795) (w 0x57c038416182c2 0x58e0b1807082bf 0x1c21f6c59300e1 0x3b4038407980f2)) (q (w 0x396072807081db 0x1c2073c0e700e1 0x78c03843f98b22 0x79e0f3807083c7) (w 0x1c20c1c18300e1 0x3e403840f781ee 0x1de03b807081f3 0x1c20c2c18500e1))) (q (q (w 0x75c038407380e6 0x1c62bc807083af 0x1fa03dc16f00f5 0x5bc0fa407f82de) (w 0x1aac299815882df 0x102654f8d9483eb 0x23fa21bc47d0419 0xeec04b443d964a)) (q (w 0x11261e78c2c888b 0x112e07b80e510d5 0x21aa235c0790571 0x1122115c22b046e) (w 0x6bc1f5423787da 0x23621f5c519035f 0x138c58e44499542 0xee61dc83d0890f)))))))) (q (q (q (q (q (q (w 0xf46271849b0845 0x4a211c375077d 0x41c38640138862 0x14a403544898b32) (w 0x370c5238358891b 0x17c34f82650246 0x1d1a091c2530a5e 0x94e38a83711902)) (q (w 0x6c03a857b1989 0x10e41b643718e42 0x35940798a5486db 0x22c42b881ab0a42) (w 0x227c00d84030006 0x3ce272872106da 0x15ec07983d701a5 0x192c5b340f38a42))) (q (q (w 0xd5c1fd80f30be6 0xc458857b0a42 0x3ce39088b50036 0x20e40b480f90e89) (w 0x9429185711382 0x22c407988a91a26 0x11bc1c6801b0006 0x3ce45a857b09ca)) (q (w 0x27241bf8b19130d 0x147c291883f039e 0xd5c01b853886af 0x227c192801b004a) (w 0xdc445a80f31a26 0x15ec272846f1152 0xdb6181899c81e7 0x339a1b8c4311099)))) (q (q (q (w 0xf5e3c18a0d0192 0x22a445a827b0065 0xfb439b4403915e 0x6c34e8b3507db) (w 0xa4424a820a8927 0x2d605a84d08417 0x8842e786290572 0x11f41818b61042e)) (q (w 0x2daa249c01b0926 0x124c27c84959ba2 0x232c5cd84508927 0x244c00d8ddb05ae) (w 0x257467683ed0416 0x20dc2018493121e 0x24cc34e84948417 0x20dc201820b1e22))) (q (q (w 0x2d2468c89348417 0x100e051853b0386 0x2314228c47d00c5 0x374446f84031736) (w 0x35f41f6801b0e52 0x1bac37a86f30d3a 0x28ec23644039da2 0x1bdc070833b0072)) (q (w 0x305c77240399da2 0x374401c80a30386 0x3b44375869d07da 0x2c7a01cc7290036) (w 0xe4201449388fa 0xcc3428ddc8073 0x3da478884010ca2 0x20dc10587290072))))) (q (q (q (q (w 0x68c1e540398916 0x100e0f183e68417 0x125654a89b71189 0x1c7c24dc3cf0e65) (w 0x2dc52f8b4a8943 0x284a256c3cd012e 0x12b404582df09a2 0xf7c0d184a10ad6)) (q (w 0x11f400d846f092a 0xe449c89330606 0x7dc1e54495906e 0x5240d1828f0082) (w 0x1cc40a4c3e707be 0x125445481bf0e66 0x125601c871f0606 0x522250c3cf0e6d))) (q (q (w 0x6fc39987310606 0x3ada0a4c0390e3e 0x22d459a84a10d0a 0x105401c88370292) (w 0x1cc20a4c01b092a 0xa22256c0390e3e 0x58c0b4837b18ea 0x371c24d44b988f6)) (q (w 0x257224dc01b0e3e 0x1a142e7849b0452 0xe424a8149095a 0xc0c2014039906e) (w 0x25945cd84188293 0x106639089ee8453 0x106439886851471 0x259a20cc2210c16)))) (q (q (q (w 0x1c540018397055e 0x25945cd88eb11a2 0x111c48f82d710ae 0xabe00d80390916) (w 0xfc08e860504b9 0x6c24c84470d2e 0x13c415780cc823b 0x212a066c11d0072)) (q (w 0x8a648582d70452 0xfe439b8fef0e65 0x88420c848b0452 0x33601c801b019a) (w 0x33437e89cd1a61 0xffc24740cd8072 0x1a6344856d00d2 0x15ec65a827b0e61))) (q (q (w 0x124a114cc350b1a 0x3d412281c3154e 0x1bac698856107f2 0x6c3988d7d0e6e) (w 0xabe01c80cd0452 0x9dc62480690f75 0x268c16682c51ace 0xc246c18397179a)) (q (w 0x3b3400188130356 0x21c41fc872d1956 0xf7a13bc3e90836 0x275c17983e70416) (w 0x9dc751847d0606 0x5c00780190836 0x13e43478f11085e 0x6fc00d82af0d3a)))))) (q (q (q (q (q (w 0x352c01c80cd0452 0x275c62a40398072 0x1484066cf290006 0x1bcc37a8505085e) (w 0x1cdc39984110d3a 0x82e6a5801b1d66 0x24c13bc2d70451 0x6c5cd8a8b048a)) (q (w 0x34c02a8bb4855f 0x3b3400183031026 0x6422a83e9055e 0x1cb46988017001e) (w 0x6c37587210e3a 0xfe42c68d4b0862 0x3002157c0390416 0x2cda0d7c0d3035e))) (q (q (w 0x3b345cd8cab04ee 0xfa40d78f290006 0x3c00c88710836 0xabc398868f002e) (w 0x352c105858d07f2 0x6a105c0390036 0x6941f140cd819a 0x25c5da851d0362)) (q (w 0x275c4fc830301fe 0x3342b884df0c56 0x106c1fa83f308da 0x33601c83f708f2) (w 0x130407fc69d0925 0x2bd407f800e834b 0x1f9400740ff8862 0xe406680ff0982)))) (q (q (q (w 0x1f940d28018819b 0x69400b40ff8072 0x3fc06680390fca 0x4a421382a0819b) (w 0x14d43868bb50016 0x1b1c163894716f6 0x6c18a862b0d92 0x82c01c82090862)) (q (w 0x15442a9873108de 0x3fe066871f0e66 0xc0c01e8bb1012d 0x6cc55382c68253) (w 0x6c4f383e30a6a 0xc0c39985610412 0x6940d183e6834b 0x25a0d2c3030e3e))) (q (q (w 0x4a428e81a5007a 0xe4104843104b2 0x1ccc2a885530416 0xf607f80cd0e3e) (w 0x3fe22c8df708c1 0x13343678a67012d 0x14d456b8ea68253 0x1cc41798129058e)) (q (w 0x10c400d803d0ae2 0x1c7c10580390412 0x2e2404b403d819a 0x4a20d2c62b0c72) (w 0x69436c845303ee 0xf9c1ef81a30862 0x1cc401e80390606 0x37201cc0cd0e3e))))) (q (q (q (w 0xf623d80910512 0x1b5a066c521090d 0x10da06ec69d098e 0x3c21780170836) (w 0xeac04b80dd0916 0x26d41df83b11432 0x37601c81590696 0xf0c06e85510e65)) (q (w 0xe40ac834b136a 0xce4217820c81bb 0x4a61a586f3068e 0x23544778b7512d5) (w 0xe741e041a590b6 0x21c655420b864e 0x98c13086d884ef 0xa263518c2c84c3))) (q (q (w 0x177c150c3850779 0xabe1ce83e503a6 0x2c0988b2b1571 0x2bfc132804300c2) (w 0x77c2ef82571486 0x50c1f281d303e6 0x182005c30306da 0x4c636c826f099e)) (w 0xefc2ee81b119a9 0x50e23e834b0786 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,999917878492004448),(1,69825498636343),(2,17780534069264881301672475809391337476),(3,262472608100382516163746652205),(4,12953542752),(5,66800272832705259310874720),(7,128657491853445),(8,12953452607),(9,1071986467175972960),(11,128657491853459),(12,128657491853475),(13,2072672),(14,12282175574),(15,564561110846405909847411630112),(16,4362510361),(18,3800484196077745479725),(19,32946955232161787707432978),(20,572010482681241625),(21,3726571090403085459461),(23,9224241334399142322330),(25,1139540454875504713),(27,824257698123489332),(28,139101173964902),(30,8080543201828076249133),(31,15638241382),(32,100617126215782),(33,13423403111),(34,1076488965479981159),(36,2089268948371421386818692495573001),(38,31133566489232894696235053),(40,5704785945),(42,968391031363149926),(45,905319193217540233),(46,8560194570494498078865),(48,900803498022609028),(49,74357498213433237096063031),(52,30528955973949992600969245),(53,14362927207),(54,139105066057786),(55,497707210569157837504576675925),(56,121510732496924),(57,79724055724060),(58,116560312934465),(59,77524495597596),(60,112709404557340),(61,918813498284212253),(62,7969961819877162557576),(63,918811848412078109),(65,855786745819873382),(66,31133566489232894897692717),(67,15369789542),(68,436895895045480460),(70,8781713141308351840300),(71,9224480053219892379774),(73,1107991623957405877),(74,15906586668),(75,11678236816),(77,1031434278112796774),(78,2150163221926331383541793363853341),(79,837769594772398143),(80,14295670808),(81,9335160492920386289688),(82,12885688384),(85,21103969149529793234168190492096348190),(87,454917443333496837),(89,2150192940044204420503028166467620),(90,941364485729394785),(93,1071974371340607590),(94,14228652116),(96,1026937276158959716),(97,110511925698604),(98,968384433689403494),(99,314466088864848204929666752540),(100,14499631789826468495405),(102,7933059328928870760550),(103,382836206641291283),(105,968391031363125350),(106,117110136389697),(107,1135023666410299457),(108,549493036313665555),(110,16980123750),(111,110514207400032),(114,12147908636),(115,14295392284),(117,1139527266038120513),(118,12147957788),(119,14295441436),(121,42041277741824074122851472618809622573),(123,12147793948),(124,14295277596),(125,14295670812),(127,574473094970082798742581878982),(128,481942341511651364),(129,999909628933513312),(130,900820541056557159),(133,810683121191518232),(134,1126020311822418016),(135,14228119617),(137,2988714853098133372944),(138,391858252256043027),(139,391848905400533023),(140,1139548158974074924),(141,60480052568134),(142,139103590482022),(143,68915523956032103062208612),(144,9076770979995400216723),(145,64382716309845537495130156),(147,1031434828539945062),(148,9261337509270549151846),(150,31435871794170939535073345),(151,819742003801809042),(152,589329583776869012532509048928),(154,125358553686081),(156,163424709612943490551042342916),(159,74658179966225108746682520),(160,869297544701984920),(161,9224444015070581407840),(162,74356834072130580024328257),(163,125356808634421),(164,12953264156),(165,34088820228122),(167,7010555477762724118630),(168,344402147260842052089574638595831509770285),(169,1866145109454492491650672485441552),(171,1139548707387277336),(172,16040050790),(174,15973556369),(175,102815008776220),(176,102814740275228),(177,120409073868828),(178,9224241334398873657488),(179,12953264224),(180,120409073803309),(181,129755862540384),(182,14227767361),(183,5940563244048148340765),(185,7971254400719389968305559796293670),(186,104465887043686),(190,1062978720246538342),(191,8052366698602980249047719064346649),(192,122610244370528),(193,14832377884),(194,14832214044),(195,16577765420),(196,110513066549292),(197,69822679621663),(198,69822948196383),(199,486445941273698309),(200,16980344876),(202,139101174423678),(203,9224480053217744371807),(204,869299193364873260),(206,125907840344228),(207,1044945077666242735),(210,9298122885736667742335),(211,990910129817288800),(212,490945691066671136),(213,9224389968582357172326),(215,65894390228326215200850017),(218,30238650376217),(219,110511657197708),(220,102266795630643),(223,16980025388),(226,15839338641),(227,436900845800628241),(229,2435213441249684283396),(233,869299193499730016),(234,125908377215139),(235,106113677910044),(236,4685963919520893870117),(237,15369633836),(238,88521357598816),(239,106113677910112),(240,38387896264766051968630826),(241,106113677860892),(242,1062954526427062316),(243,106113677795356),(244,21103644556690362094476323665446412292),(245,4624864789741232945426479289049106),(247,88520954880096),(248,106113677860960),(249,106113677795424),(250,1076429586952806473),(251,11745165414),(255,9076798001594171441248),(256,135803109433446),(257,139104999874765),(259,84121565839404),(260,16980418761),(261,1126021965586817150),(262,9076870068534930620518),(264,815235651703857237),(265,9298212976973085057120),(276,139102516576308),(277,864781847962845228),(280,12148039724),(281,8560320691627378516131),(282,12148056108),(283,9335106465118758109212),(284,15369281580),(288,9335083949869669720108),(290,76473634757987859889086488),(295,139104999874588),(296,1017916331868324003),(297,172874409784457452459507422964691411066884),(298,11208515686),(300,11745419366),(301,12282290278),(302,8781713156154846675041),(303,819750800901554279),(304,130855843717285),(309,14228570196),(313,4501492001575671291949),(314,222852179097177082285734903812),(315,9224403476630446973030),(316,106113677393948),(317,1139541012483833908),(318,7121298999196900917292),(319,15772459189),(320,954846693685231645),(321,1031434827734581401),(322,125906363637913),(323,1031434827734229094),(324,1053962173263904920),(325,869294245294473260),(326,579414275919358411632326803500),(327,619041656651832484551779065901),(328,12953460780),(329,6678410460957692829769),(331,16980336736),(336,122058542801022),(337,1135007166018084923),(338,1108011415837794406),(339,106115154313260),(340,8560320691627042742316),(341,106115624296629),(342,3984960646213118894125),(343,8154330175924830453856),(344,65289927250954464466985112),(345,1062946280492531756),(346,1062946280492335148),(347,8781618563518697775206),(348,1062946280089681964),(349,138552693751960),(350,999909629873037408),(351,130857253314662),(353,32039855012065095822385156),(354,69822948196399),(357,61026586763311),(358,69822948237354),(359,125907236061286),(360,1026930678283706420),(361,4058765636908144353325),(362,125908377215072),(363,4685909880173521772569),(368,180759195041038193900940091401),(372,8707858611020982779948),(373,842269348592713772),(374,106114751643692),(375,139101174456503),(378,12953567276),(379,490928096531488800),(380,1450028),(381,16912957493),(382,1139539362880618520),(383,1139545957937119256),(386,32039928803544990019239940),(391,69822679752751),(395,97926090784102505085403161),(396,8560190070743027179672),(397,1360467971391464294561896375284919269085806596),(403,16577388670),(404,16577650814),(412,16846250110),(415,108862792130662),(416,63778142467338109878493239),(419,16846119038),(421,16576921702),(422,119989208389033215431745559),(423,8560320698775278100644),(424,105565264224320),(425,138550679347236),(426,121510329843740),(427,4401815262591357409070537708675124),(428,104465886920854),(432,1135007173735915565),(433,549493036112371767),(435,9335079442423094091976),(436,53332421509152),(439,139104999915620),(440,1071967224045117542),(441,9335160512713541959782),(442,105015911309438),(444,220455168622608),(449,16040943742),(450,16040452222),(458,1783460091014864912),(460,2576118579381229348582729999130628),(461,247617327481424532671255781401),(462,106115691372670),(463,468430992672546863),(464,106115691405438),(465,122610245099646),(467,105015642677374),(468,105015642808446),(469,106115691307134),(470,118780356360889134874009634),(472,106115691176062),(473,105015911112830),(474,105015911243902),(475,1004424227301351521),(476,67405510510269469624885345),(477,122606217838688),(478,130856783429758),(479,1126035162746306686),(480,1126035161672564862),(481,1126035162746568830),(482,1004422578033639551),(483,8560109002102114680935),(484,391847256133115929),(485,7047494005754975993983),(487,139103053766684),(488,71637267518375069864337608),(491,17282012691426054337457894783879200784),(500,89070240825411),(501,4990024949650259334720143267717217),(502,139104060284956),(505,108312768168068),(508,139103053717532),(510,100067035111527),(513,106114684493852),(516,130855843995806),(518,11953868503918762827780),(519,905329638778912864),(520,1053962173867958469),(522,14227767348),(525,124804368728166),(527,1053968221517553861),(528,71335183677961896250147016),(529,9224480053217543512190),(530,1026937276159164516),(534,179226167279687),(535,128657491853511),(536,15638012006),(537,118210990497894),(538,14362935495),(540,16577388646),(542,64684615187371430018170905),(544,1135024766056390753),(546,1004398384079945824),(548,7084387449364791337005),(549,864790645129609244),(550,8154447287659231707232),(551,139104127639596),(552,9076815967606719078455),(555,824250548412547173),(557,8080642292567367745632),(559,3837377677078271795236),(564,4021867639112307589164),(565,8707786537482548772892),(566,112710814679172),(569,1107986124788408467),(570,139103590695093),(571,120407396073604),(572,129203489095812),(574,1908838),(575,117110136307736),(577,53332622811168),(578,490949539156009030),(580,7933045818124619472919),(582,977391633413906535),(584,810732049928732724),(588,16980599013),(590,74357018553099709329178777),(592,139104060399644),(593,15772082278),(594,138001461469350),(595,139098422247448),(596,12953264254),(597,959372285894344768),(599,122609975935072),(600,21103644626024374687107802692175020078),(601,139104060407995),(604,41542817240924921324764638489761652764),(607,8707908091236946681888),(610,14027432032),(612,14027399264),(613,83571407069208),(615,14026940512),(616,941364485729419361),(621,1139541012483932287),(623,1071980970558169190),(627,68916852360329179306721376),(630,9224480046622621212819),(631,31133566534274938283925549),(636,139104127500388),(639,64987622022541325113753625),(644,1071984270032781517),(645,990909029500059744),(655,119311441764448),(658,119311441666144),(659,119311441272928),(661,119311307448416),(664,119310501748832),(669,977397680794959969),(676,105563317854232),(679,50033483800605),(684,1071986467175661612),(685,130855843790950),(695,70125815077932806009831520),(696,16577650790),(698,121510733455456),(704,121510330736736),(708,108308405592093),(711,15906676780),(715,9298154428528259072029),(719,12953321516),(721,864775246866546742),(722,125908377215129),(724,1022416631484268646),(728,12913288357382577635358),(729,122610245099616),(733,3914978003120861800617744380665860),(736,12550840364),(743,16980484140),(749,122610379333728),(751,122610378874976),(754,121510061940832),(755,999920078052524128),(756,999920078052130912),(757,999920077515260000),(758,15369535532),(759,15906480172),(760,8818606645949653876780),(765,139104127393836),(770,16040943718),(772,9298226494919463764013),(774,1044961019443748997),(775,1139539913710674121),(778,869294245026005036),(779,53332622581777),(780,127555496640556),(781,1044941228569853996),(789,16040452198),(794,16912924852),(797,7969961829224621981798),(798,1031442525658071142),(799,15369044012),(800,1031441426146426982),(801,129757741342822),(802,1071974922304405606),(811,1031424930250555494),(814,905324141422518374),(821,842269898281418796),(822,842273746572222508),(823,106115624075308),(825,128654337433645),(831,1126025815219691622),(832,12148162604),(841,1126004372997955628),(848,12282404908),(850,125908377215020),(851,139103590694956),(852,1135037413527871533),(855,130857722232876),(858,16980566060),(859,1648386740300103726),(862,129757741351014),(863,1108014716520022118),(865,129207046316134),(870,129205166456876),(879,102815276777516),(881,1783461189855322142),(894,16980074540),(896,8781695138458540515430),(899,129756332367916),(916,14228562004),(932,986380137414033510),(933,1004372544080166974),(934,954873082366459969),(943,468429892288282629),(944,8560320691077555593380),(945,1769950939722170372),(947,1787965338231652356),(948,1805979736741134340),(949,1806001730732261442),(950,217706389553168),(951,1842008533760098308),(952,224853215133712),(953,138552693424193),(956,3350793),(960,213858098855952),(961,215507366297616),(962,14757800630218742456338),(963,212945636025510547506212257796),(964,222855202075917003447540531204),(970,9335106463470297022591),(977,3252517),(979,69823350890528),(981,3252519),(982,9335119974268909715500),(988,9224480051020600803506),(993,139104999915564),(996,3252549),(997,240180317295729885812147503108),(999,3252551),(1003,1783483732595408962),(1004,135252682399907),(1005,14647120165776485146642),(1013,1769972933713297474),(1018,900808995714924616),(1020,9076829505347931750502),(1025,95668116070537),(1028,1026909785281298532),(1029,3136212235147154759699),(1039,100615918256230),(1043,130857253134438),(1052,9335160502266637869158),(1066,130855172620390),(1077,864780198695960640),(1083,1139536614101950566),(1093,819744202422255670),(1098,139103590187110),(1107,138549337931908),(1124,571991241496305699),(1134,122605680648262),(1137,9076798001594171441305),(1140,125909316288644),(1146,1139532766214004890),(1148,864790645331607616),(1154,9224241334399142150288),(1158,1139531664889217068),(1172,104465887019110),(1184,95668317397088),(1187,110513872101478),(1195,463922444504809545),(1202,12953542809),(1208,1139548151591247908),(1209,1134996176808067156),(1210,8449626715836416032900),(1211,1067478471247413351),(1214,1108016365787439206),(1217,12148162597),(1219,855784546460942438),(1220,436893149487693853),(1223,117110270763052),(1224,1071982619825324134),(1229,220701673461628944),(1231,3691421732),(1232,11878801470),(1233,69825297080375),(1234,32039854976030798694727684),(1236,391848905669009433),(1238,3726539569604881268752),(1240,864796144299327633),(1242,16980598910),(1243,450613),(1245,3959857188),(1246,900820541056540744),(1248,53330676531229),(1252,53330676531225),(1254,483381),(1257,127556302192804),(1259,124258102992998),(1264,11073396786),(1266,21763063050494030152540164),(1269,12550840484),(1271,15302344757),(1273,35737349365785),(1274,572010485164728352),(1280,436900846606229533),(1285,9076761955202818662552),(1286,32039854976030799500132368),(1287,572024229395660831),(1288,125906229526664),(1289,130857454665921),(1290,8449563648396920823910),(1291,130857723297985),(1292,12953460894),(1296,106115691405456),(1297,56631627382820),(1299,53332018757661),(1301,11878793260),(1309,1482915),(1315,12819243169),(1316,104465886896278),(1319,12282405028),(1320,34088551882790),(1322,120409074065540),(1334,12953542839),(1336,106115020120166),(1340,436895895246839834),(1349,106115691372688),(1354,12953510048),(1355,1107991623756079254),(1358,314470018906856187842930130960),(1359,1450142),(1360,55529297059885),(1362,3837386685926860963862),(1364,16845856894),(1372,968380035039117456),(1373,1031448573777617060),(1374,1062975420436652134),(1375,1044940128723001480),(1376,10404346509174138716187),(1377,125357748199527),(1378,16912924725),(1380,69822948237334),(1382,554003234286264358),(1384,9224480039473245470882),(1387,106114550341785),(1389,105563384447028),(1395,106115422937190),(1400,9335160489621851488409),(1403,110512731095193),(1404,1044961022799683717),(1407,110513200857246),(1408,8117540287063797440674),(1411,110512596877470),(1417,139103590326435),(1419,1107988324952621200),(1420,10133700633),(1426,391847256133091353),(1427,1031441426146566322),(1428,138550613155986),(1430,55531511914569),(1432,1004356049392238624),(1433,468429892288544804),(1434,454916894383218717),(1435,9335106465120168116248),(1438,486445941273698372),(1440,35738288889881),(1441,53330676416541),(1443,15369412786),(1444,6174728277),(1445,50583239565348),(1446,486445391383535689),(1447,163424709612943488351884935172),(1448,8255144021),(1454,35738087776288),(1455,9335110974766774091947),(1456,55531042054180),(1460,9194176537),(1461,6174711861),(1463,4021867639112643133484),(1466,572004985391734809),(1467,30238247641096),(1469,110513871962265),(1471,105014568083506),(1474,9335119975917640220700),(1481,9224389968582155886770),(1482,436889297707253777),(1483,1031445275377049801),(1484,12953567392),(1485,12953510041),(1487,125909249663177),(1491,15772459172),(1493,12953321617),(1495,963875879548264512),(1499,8560284664479895593158),(1500,9076793500193768792262),(1504,2072805),(1505,1139540453801500708),(1510,69826370822199),(1511,129755862401120),(1522,138550613131292),(1525,968378385771675807),(1531,105565599039541),(1540,292768063659679761),(1542,59380540940324),(1544,8191327256760424734816),(1545,16980476030),(1546,70126147164364328548991108),(1548,572011034249224245),(1549,130307497607301),(1551,2251600032976984778332598683672619),(1553,1053962173263855674),(1555,138554170360012),(1559,1135006623913361540),(1561,1053962173263806516),(1562,139102986338356),(1563,6174711827),(1566,3800295016303744548899),(1567,314468810091802611547631894544),(1569,468429892288585764),(1570,463926291855884326),(1573,15053020599040051159106),(1574,8560320698774204096645),(1575,572010484828979259),(1577,3911101602428839280644),(1581,572010484829003835),(1584,9335119974269178806296),(1585,53332153114653),(1588,12953509984),(1590,1765480877145907216),(1591,69825498406943),(1592,6510305365),(1595,2435208933800692285444),(1596,69825297129531),(1598,1139548160517693653),(1599,118479416344720865891827728),(1601,32040260867454665727688722),(1603,544517586435401577992574348369483201396754),(1609,696387),(1614,314468809833462620625153024016),(1615,255035597656455968619560566788),(1617,102266796236867),(1618,1463728159052103746),(1623,414363603458826259),(1629,1139541009933041716),(1630,8560320698775345209508),(1631,1139541012483932224),(1633,1139548708125802560),(1634,139105000005852),(1635,32439284260889),(1636,549473243359535130),(1644,105014837387408),(1646,999917875270656096),(1653,549493036313698323),(1656,16980418780),(1659,106114550341728),(1660,3984965149814021595204),(1668,14227865684),(1669,109964116230281),(1670,25390246441303525124358148),(1676,609131789255712046175146475545),(1677,12953567328),(1678,38387305919409498479984711),(1681,138550948388987),(1683,262466260354309245034253475844),(1684,55528894382085),(1690,8191327264457341788313),(1691,16980443365),(1692,53328260309014),(1693,572010485164728400),(1695,102261359853621),(1696,959368987359330362),(1698,116560379936792),(1699,16980476115),(1701,16980336853),(1702,495452590436966473),(1709,106115154444432),(1711,990910679707459780),(1712,1736771),(1715,69825498669118),(1723,486445941139087396),(1725,110512731004965),(1726,16980476091),(1727,9224480046622352777363),(1729,99517815881786),(1733,1215534909826863055777139390102380245076385796),(1736,1107986125794902118),(1741,9224480047171974373538),(1742,12953567390),(1744,109963310735432),(1745,9335047913917569835025),(1746,572010484828872721),(1759,468430992672432175),(1760,14610258206123582955552),(1763,53332018634781),(1768,16980475997),(1769,6778429485),(1772,572010485097168925),(1773,55529028624429),(1775,486445941139087405),(1779,202679577364086801),(1780,16845996219),(1796,16980418724),(1799,572010483352526877),(1811,1026920231715242012),(1812,1031448573777617077),(1819,1031438677367636101),(1826,1076489519128772784),(1827,116561924391109),(1831,463926292795432998),(1837,127558718242949),(1841,65965413987461547400737329301910863876),(1842,12214255644),(1843,125907034874022),(1844,135252481073327),(1845,8560190061397178253444),(1851,1044945627421900945),(1854,3837377684774920298501),(1855,436896996301971481),(1859,463926292661215268),(1864,1139540462795399294),(1867,15906676954),(1869,12483076149),(1871,16980590827),(1873,16980345019),(1883,59380406591561),(1887,130857454641328),(1892,869297544165146778),(1895,69822948237350),(1896,16980590797),(1903,69823350923296),(1905,90716957892709),(1906,3579082728196762968068),(1907,1107991623756079127),(1911,990910679573217413),(1914,1062977069368344687),(1916,9335106465120168443968),(1928,1053962173263970376),(1930,972888033719361672),(1938,436895895246839833),(1960,8560081975006120378393),(1972,1053967671761666148),(1975,12818325536),(1976,8228112653018759348398),(1988,14831771733),(2007,572010483352559645),(2011,1044935730676400291),(2014,69825498456095),(2016,434195),(2025,59380608049219),(2051,117656267792451),(2052,1416248422593385538386665881712020217504440336),(2062,3837386685926861209608),(2075,102266661806138),(2080,6752080344761529720905),(2081,6752080344761731047497),(2082,138552760770722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480438 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1e33284c91425 0xbce1d883ab012d 0x8d218ac27907cd 0x30521b6c23d0c12) (w 0x33dc2cf43e391d2 0x14c07a83e287eb 0x14e1378af701c2 0x3b40a6844d0b2d)) (q (w 0x127c00d861901ea 0x5364a086c70d8a 0xb741f1c36d04cd 0x1b1424f801b029a) (w 0xaea0a6c6c90cea 0xb741fa82890aea 0x127c00d814d07c6 0x53636486750d8a))) (q (q (w 0x14a1f1cb4d1279 0x19d4362801b06da 0x6c0a686090d92 0x32f21fbc49f0cea) (w 0x3c00b88e9047a 0x53430486c50aea 0x106633a801b093e 0x109e14485970629)) (q (w 0xe140ac825f1ccd 0x53430486c9055e 0xabe33a801b093e 0x11421bc2dd1ccd) (w 0x13b42b881a4888f 0xabc223808704ee 0x154c2aa814d0c12 0x1b241fb8419084e)))) (q (q (q (w 0x2400d849f0cea 0x341574015802a 0x109c03880150502 0x127c1fb84190d92) (w 0x2842006c6750036 0x90c02282cf0062 0x109c03880150502 0x18241fb84190d92)) (q (w 0x19d400d849f029a 0x5343048437001a 0x3633a801b093e 0x562a48051120d) (w 0xfdc20c800d0575 0x3dbc1e0400d8036 0x53600d8c2680e3 0x11e20d2c49f0aea))) (q (q (w 0x3a40d28a7101fa 0xb3c0188130834b 0xdb4304805304de 0x165c2f2847b0b3e) (w 0xc0c16383150db2 0x694006849f0036 0x69600682c68063 0x90e4bc8eb71279)) (q (w 0x25e2018c47d0061 0xc4342801b07c6 0x2844016813084ef 0x9dc1818661047a) (w 0xa540a54131801a 0x1584005837f02f2 0xe5c664400b842e 0xffc693800b11aa))))) (q (q (q (q (w 0x2447786110e2a 0x303401586670436 0x309c04a8ac30be6 0x249c74b8979127a) (w 0xd5424f868510b6 0xcbc09884150aea 0x14a005c01b0062 0x59c00540318cc2)) (q (w 0x14e18e8b928017 0x15842ba8b6b12c1 0x177c1508cf68263 0x5e619384228297) (w 0x7fe257832903fd 0x1d9c12684dd0229 0x1adc11188070f56 0x353460681fb0592))) (q (q (w 0x7fc4b58e4f0856 0x24f40a180430be6 0x19d4342801b124e 0x127c30486670cf2) (w 0x25400d89790036 0xca41e141158aea 0x100467c424d895e 0x24f44bc89610ca2)) (q (w 0x158400d811504ef 0x4c445c41158d0a 0x6c00681319d2e 0x15d44b04281822a) (w 0xa5608a801b1d2e 0x934150cb4912d5 0xa042b0801b0aaa 0x1a3424f814d052a)))) (q (q (q (w 0xe740974115822a 0x149c1de81ad0512 0x12bc19485130a3a 0xa22097c017085e) (w 0x14c405c83bd05e6 0xfcc22c845d0bb6 0x10bc00c80170db2 0x127c346865f1836)) (q (w 0xa2205cc1150992 0x1b6422c82910a62 0x3c1f9842f0992 0x18243328019002e) (w 0x6c05c8115093e 0x33dc1d5814a801f 0x2e63328114802f 0x291c000852b0575))) (q (q (w 0x132420483bb077a 0x1b6403580df0036 0x19e40a181150992 0xbcc1dd83bc8003) (w 0x1b6400083071432 0x454264800f0172 0x3e16381148003 0x2f205cc01b12d5)) (q (w 0x15d405c800f1f12 0xce409740018002 0x412686f5068e 0x127c0a64001893e) (w 0xa82007c0010cea 0x82c22d826b0ac2 0x6c2648907002e 0x3c2a885750aaa)))))) (q (q (q (q (q (w 0x15d415e8773022a 0x41c2800f0aa2 0x5b2000c01b022a 0x5e265800f80a2) (w 0x132467b845b0541 0x145a08ac5610036 0x23bc083837d0de2 0x116c0d989cd026e)) (q (w 0xb7c16c82a10a4a 0x6c00688b9022a 0x154c2ab85550aa2 0x216c16385610992) (w 0x2584000801b002a 0x22e208ac5750036 0x258400a800b16d6 0x42b0801b022a))) (q (q (w 0x2c09840158aea 0x6c13b810f120e 0x15d400086850ac2 0x4540f88102822b) (w 0x43c2a8801b120e 0x5600a80010aea 0x11f442a82010d7d 0x35415882148207)) (q (w 0x147c271805301ea 0x35343a083d2822b 0x17cc0268c5312ae 0x25ac08a88b88263) (w 0x86c1ff8131055a 0x30340c78611042e 0x199c08180430be6 0x40e00d893d0ca2)))) (q (q (q (w 0x3d446a81390a91 0x10fc35984e300a6 0x3114318861112d6 0x194449385f31c9e) (w 0xb940c5878280a7 0x5cc1e983d51812 0x86c0294115871a 0xab4606818f1172)) (q (w 0x91c08a88d50946 0x194449389070206 0x22e2029c01b127a 0xd54029800b1bbe) (w 0x158449e82770ca2 0x25e404a80010d0a 0x19dc33a86791d2e 0x127c00a8c270cf6))) (q (q (w 0x19d4163400b8036 0x6c24f8015184e 0x128c1b040538016 0x2cf2081c01b01ea) (w 0x118c1fd81030c96 0x132424f8c2700be 0x241c09a86650a56 0x25474b897900a6)) (q (w 0x6c3428001002a 0xa640bd400b8016 0x45660683db0207 0x45425187a711a9) (w 0xd5400585490382 0x25e40298907026a 0x5474b8c27012a 0x6c342849f0002))))) (q (q (q (q (w 0x2684369800b8ac2 0x11f425188d5071a 0x16042ba8c270c0a 0x11f450b40158036) (w 0x18140058015120e 0x6c2c08575184e 0x5419c8142802b 0x16042ba8c270c0a)) (q (w 0x2cb449e40158036 0x258400585610026 0x24f2009c01b002a 0x4d44838b2d02d6) (w 0x544b0801302b2 0x6c305800b0ac2 0x132433286d08027 0x2edc07f40158016))) (q (q (w 0x3fe29282a080a7 0x10a407f866500a5 0x158400a86ab0236 0x1324009801b0c16) (w 0x140c723401589e2 0x3fe07a885a80a7 0xc5a098c22d1f6d 0x4e65118c0d0d12)) (q (w 0xb820a1ca3b01a9 0x35409e813703f2 0x53634980d48297 0x369417283910225) (w 0x4d20b6cb431382 0x270400d41738286 0x352c22787948317 0x6b639081191afa)))) (q (q (q (w 0x27e077809f1381 0xdc2d08c791a7d 0x27e09a809f003a 0x5cc04f81471169) (w 0x51e4db88d0813f 0x5cc45a8507003a 0x2a74804892883e3 0x120c1bf838f1b4a)) (q (w 0x247c0e489c11686 0x3ef400188d10b42 0x80419288d08403 0x3bc0f889670006) (w 0x26b20f8c135013e 0x3ef44e08da5071e 0x72428383db200e 0x2332105c01d0403))) (q (q (w 0x3bc100820b1c1e 0x15427786fc8417 0x3ba105c20b09e2 0x82c44f838d1382) (w 0x856283801d026a 0x85445880030921 0x5cc04f81f10416 0x173c259409f826a)) (q (w 0x23d41dc837683e3 0x5b439a84db02c6 0x158444f832503e2 0x27d400185d70906) (w 0x73c1e688b10b42 0x18420b6c7210042 0x192c2f98a2305ee 0xfec09b810701a6))))))) (q (q (q (q (q (q (w 0x3272105c5211abe 0x45433380ad0d12 0x1e546ec8b431382 0x15ec1fc85d9035e) (w 0xf3410585610b1a 0x120416140ad839e 0x199c5b78611031e 0x1e546ec864b0be6)) (q (w 0x15ec1fc85d9035e 0x2b408c81f10ac2 0x13c41e6872102da 0x8445281cf0876) (w 0x2b476f88a0815b 0x132c01081cf116a 0x6c09a8173013e 0x1c742c68794813f))) (q (q (w 0x2b639887371a96 0xf3401080ef0a91 0x3b7c69f4115826a 0x45600d81150392) (w 0x148c6bb86511269 0x2b434284db06ce 0x88401085490402 0x93c1e68135035a)) (q (w 0x6c09a81150e42 0x748218928822b 0xdfc1c688d1064a 0x152409a824f1382) (w 0x1b447583cd0042 0x6c08a8939139a 0x45628f83d080db 0x27241c384b31141)))) (q (q (q (w 0x5b61fc80ef0996 0x106c2c683571ddd 0x261c0d587950256 0x1c8407983250946) (w 0xdfc1c688a1113e 0xf3401289c11f5e 0x4ae454801b09c6 0x32742f98dbf07b1)) (q (w 0x12dc33386cd187e 0x368c2ea85d90f2a 0x7c408c85610af6 0x46600d83cd0e42) (w 0x4ac08c8faf1141 0x22940b681c91bb2 0x3bd2095c8a90036 0x3ef41718a9d08fa))) (q (q (w 0x46425a80251686 0x37640e385d70906 0x46600d88a50392 0x1c8408c83f90e69) (w 0x22c42d08c5b1142 0x46600d88a90256 0x3cc450838702a1 0x46434285cf09b6)) (q (w 0x1b416888b51152 0x5cc09a83cd013e 0x27e4e688b880db 0x45c1878ddb1335) (w 0x2a402088d50616 0x17c1ea83d305c6 0x194449e80c512d6 0x192c1e6802110b6))))) (q (q (q (q (w 0xc9449440f39172 0x45e1bf838d11aa 0x27c477864b01e6 0x2c5c02c804081e7) (w 0x10e41e982e304b6 0x41042d5899a8233 0x48c4b9404d809a 0x24f422f82170442)) (q (w 0x4642f98dbf009a 0xf541e980a901c6 0x13c400e809f11de 0x216c07989b711aa) (w 0x25ca026c8b90042 0x117c11080e30cda 0x1d046a640a989e2 0x45c2f980a92082))) (q (q (w 0x26dc46a801d009a 0x216c04f88ef01e6 0x1b44bc88b90042 0x72a026c13502e6) (w 0x17cc7278d4d0d66 0x34e40f383dc80db 0x39a4180810703a6 0xe941928ab9152e)) (q (w 0x27e3858b9b10b6 0x1e1c63b8b9518d1 0xb140c68331043a 0x25ac04f88ef061a) (w 0x2e6c42d8fc100da 0x1344838927067a 0x2b144bc85f31cfa 0x23bc57388d480db)))) (q (q (q (w 0xccc04fc30d0616 0x134483806d0153 0x18cc001842c80db 0x2bfc12c88d50be6) (w 0x3ce123893d160e 0xdfc1d78a5111a9 0x91c07981d707ba 0x85c49e866504ce)) (q (w 0x2412079c2210522 0x1a4c453832d02c2 0x1de03980771442 0xf7467b82d701e5) (w 0xe9412b87d110b6 0x23543b78b9b0282 0xc34185831111de 0x89410e82910666))) (q (q (w 0xcdc48389270442 0x1b64bc804d00da 0x39a2079ca3b2089 0x45e1928257027e) (w 0x273469c8ee711dd 0xefa08ccb9b10b6 0x93421a412382b2 0x8445c412b841a)) (q (w 0x506216811a827f 0xf3402882290179 0xa2209fc021027e 0x35405e41518706) (w 0x4fc19083cd00a2 0x58615188ee827f 0xf020b6c5750425 0xe4c0a94173895e)))))) (q (q (q (q (q (w 0x349c38c836a82a7 0x12dc034418d934a 0x6b61918c2e80d3 0x5841c68aa90d25) (w 0x25820d7c8d506fe 0x266a0e3c14d0526 0x229a0e5c3db0c2e 0x7240d780f981f2)) (q (w 0x238c09085990396 0x2aa40e380d70a46 0x7446a81610716 0xdfc026896b0652) (w 0x2374047412192f2 0x6be19384a506b2 0x71c0e5c9b71171 0x6bc46a81611552))) (q (q (w 0x10ac123811b0d56 0x1341bf81211c9e 0x10ec02180250c16 0x48632585f3073e) (w 0x3520a6caa90299 0x58419381af8fb2 0x8445c81c7829a 0x94090885b0ee6)) (q (w 0x486305804d06fe 0x1bb41938e290099 0x279409d41af835e 0x4e410d8223169e) (w 0x14417386e30f92 0x74c5a180fa83a7 0x75406a41d3839e 0xe240a681d312f2)))) (q (q (q (w 0x23540b0838d0716 0x1dcc01088b9035e 0x24f41bf892710b6 0x13d43cc8ac0829b) (w 0xe24173837914f2 0xf545ae83db0716 0x3b44b081c90ad6 0x84400e41af81ea)) (q (w 0x3d44b081af11aa 0x13640138eb6835f 0x19442b38b3309ee 0x24f44bc8b2d0802) (w 0x3b44938af70062 0x38459480f512c2 0x1354293896a8063 0x10042b084f70bd2))) (q (q (w 0x23a44ba41d3965a 0xaf449e81d312f2 0x2a7c17883bb03ba 0x3d44b080f10062) (w 0x34d20e9c0e11652 0x74a0eec5270776 0x6be07a810f035e 0x6bc48383030061)) (q (w 0x1bec62681ac8063 0xbcc0948122835f 0xefa0e9c34b02b2 0x2aa100c39d064e) (w 0xd403d40ab941e 0x97201ac2b50566 0x241c00d868f08fa 0x1b0c026860508e2))))) (q (q (q (q (w 0xc25188be80f7 0x1ec47f89070036 0x3ec212407b809a 0xd6a105c3cd01da) (w 0x8b440442118752 0x26d412742138476 0xc9c1ba835c842b 0x163474f8f68844b)) (q (w 0x25e402689b50af6 0x25e44da8070845b 0x82c07a88570382 0x1cba038c04d0652) (w 0xe8c4bc89b509f2 0x1c6026822d00e2 0xc9c50580e91011 0x1c407a804d01fa))) (q (q (w 0x23ac75189788477 0x8b411d88d11352 0x1c44b380f510ae 0xd743ec811e80e3) (w 0x82c078818b06fe 0x10940608327063a 0x62a060c3cd00e2 0x82c06088d10702)) (q (w 0x27ac07082128183 0x1c421280c111d6 0x2eaa038c979079a 0x79c04b40c183e6) (w 0x79c1768d5a823f 0x24a0f9c2a703ae 0x74a049c39d064e 0x56436c8ebf099e)))) (q (q (q (w 0x8b608883488417 0x57e482815f012d 0x1b1412f821313a5 0x1bc406e83c3070a) (w 0x154418e83210646 0x1bdc399873109f2 0x8ee4bc80711206 0xc1cd80f110ad)) (q (w 0x13e42bd895d0476 0x1cc439988d11012 0x1bdc18e83230642 0x11211dc979123e) (w 0xd7c13082631c8a 0xe6c468870b032a 0x2fc2b58b4912ce 0x215c0b7895d0116))) (q (q (w 0x84c07080e901a2 0xf9c19d83df0346 0x240c06e891f0606 0x1c611d897900e2) (w 0x1c60388a3b1c4d 0x1c84751828f1af9 0x25e4038801a81a3 0x84e38f8c7c80e3)) (q (w 0x22d211dc2491879 0x2342127c071136e 0x36720cac24f032a 0x2a540f381d71516) (w 0x51a127c24f11a2 0x93c16b88571736 0x22d448f801b032a 0x17ec235414780e2)))))))) (q (q (q (q (q (q (q (w 0x26d46a5836e832b 0x1c400d8075009a 0x1c64bc81471206 0x51e181847d0415) (w 0xd6c08382471549 0xc9c1928375044a 0x8961dd82bc8417 0x74a041c3750105)) (q (w 0x93e21883711d7e 0x43212cc3b3012d 0x2aa40bc410d868e 0x986253885a82f3) (w 0x932048c0910449 0x179a112c3390706 0x600080950302 0x25409781250119))) (q (q (w 0x93437a83470a2e 0x89429384af0652 0x24f40b6850a811b 0xe0c1c281f51282) (w 0x95c108412f8036 0x84612d885482db 0x13240ac80910811 0x5b6193816c844b)) (q (w 0x12aa126c3a717d5 0x43404a4257863a 0x19440fa812d0d5e 0x45e7410d927a) (w 0x617c85310992 0x72086c96b021a 0x2f2037c94100de 0x2f40288261021a)))) (q (q (q (w 0x4b60f78cdc821b 0x56404b804303b9 0x4046812d070a 0x2940868527095e) (w 0x2f4028826100e2 0x5642ad4001814a 0x4366ed88b8811b 0x842096c03106c1)) (q (w 0x10ec74381f5086a 0x244035881e83bb 0x77449e805f01be 0xde4b580370442) (w 0x96c23985a913ad 0x10ec2008435010a 0x214037893c810b 0xc9c01b831d02da))) (q (q (w 0x1c4052896b025a 0x141c00e812c806f 0x405e8071006e 0x29405e805104c2) (w 0x376c03840018036 0x1be07a8000806f 0x7409781791d35 0x1244000807111aa)) (q (w 0x216c052806f0396 0x8407d88b880df 0x4b61938144810b 0x84097c1431171) (w 0x6c00080a500de 0x1be1c282c68003 0x30600080c105e5 0x60608d1b0001))))) (q (q (q (q (w 0x5ca060caa111dd 0x9c62141438652 0x249c038893d0486 0x2e14398402792c2) (w 0x137a0a2c9b50e66 0xc9c17f417382b2 0x72e1a5812282f3 0x5640e583b70785)) (q (w 0x1cc46a58cbe83bb 0x7d67b883c283df 0x28042ec819b0225 0x2cb467c818b080e) (w 0x7245a182e505ce 0x62459a893c8423 0x1c405e80d701da 0x98e42d89070002))) (q (q (w 0x26dc133c0f51171 0x11cc453426b90b6 0x56405d825b040e 0x2ee00e8507064e) (w 0xb040e881bd1335 0x4846a683d507a6 0x85c06141218be6 0x192c090893d08be)) (q (w 0x7407a88b90176 0x98c278826b11aa 0x241c000807110b6 0x14409780bc8177) (w 0x14648380bb0042 0x197205dc40719f1 0x30e12d84730456 0x144090c5cf1825)))) (q (q (q (w 0x26ec04188ee80a3 0x13bc08688d504b6 0x35c45c84f10442 0x14448380ed0107) (w 0x227a086c0710002 0xf52097c8410042 0x2143b9414d829a 0x216483810d10b6)) (q (w 0x214000821500e9 0x26d44b840ed81da 0xed4224410d8442 0x5741e181b1012e) (w 0x4341a581590396 0x8844da8b6111ee 0x72c1d3881e821b 0x228c0868084837b))) (q (q (w 0x2f4038805101da 0x3b6076835101de 0x1cc41e7868f0511 0x2144da87331da2) (w 0x1a145e1408581da 0x13bc0e540ed981a 0x4364da818b06fe 0xa74064856502f5)) (q (w 0x1ada0bdc1c9181a 0x91c206863108ca 0x88c14d82690c22 0x1f24406817b042e) (w 0xb9c37187830ee2 0x19941c4838b05c6 0x7c1ea83db00be 0x72401285f30c96)))))) (q (q (q (q (q (w 0x13c4038808500a2 0x1244452800100ea 0x7c7b781ca803f 0x21402881c9021a) (w 0x403a84f100e2 0x5e4097401f936a 0x7c11480211bb6 0x403a807100a2)) (q (w 0x14400080710106 0x20e55f83c6803f 0x436231848d08b9 0x72c0fb815d04b1) (w 0x812097caa902b2 0x2d3c09d41798492 0x7d20bdc21b0886 0x96c09781cb03ee))) (q (q (w 0x85c606834b02b2 0x26d4332826d15ee 0x12d4086412f80be 0x192c67c83fb0bb2) (w 0x72c0d883c283a3 0x2a7c0e8834b02b2 0x17c4da8665025e 0x12d41fd810c825f)) (q (w 0x4362b585d909f6 0xd2c0ac82b703b9 0x4bc342872f021a 0x17c4da86650ad6) (w 0x7d607a80bc825f 0x1a14108412f825e 0x12d40e586db0c96 0xf6c2ec837f05c6)))) (q (q (q (w 0x26d40e4856b07aa 0x7240818c0c83ef 0x1e040c981708207 0x15b4308840d0f8e) (w 0xa6417282e70206 0x30341ed83d50446 0x40e0e485f30c96 0xd2c0ac897d01a9)) (q (w 0x542102c6650327 0x84c39786d30b1a 0x40c1ed868505c6 0x4bc0fb80bd040a) (w 0x199421d81c9136a 0x28045548196825f 0x5464e0837f02c2 0x44e17282e70225))) (q (q (w 0xd2c0ac8d9102a1 0x19940e4856b03a2 0x44a0a8c05f025e 0x17641ed83d50716) (w 0x4341a58d9111aa 0x2f42b581510d12 0x10ec0e4805f01ea 0x21400f812f0cca)) (q (w 0x436038800100a2 0x532089c4f10575 0x2f40c981c90876 0x4bc08686650226) (w 0x1c400f808500a2 0x946d0410d8002 0x1640de89b08227 0x2a7c0468ebf09a2))))) (q (q (q (q (w 0x25f41e18af10362 0xd2c23e81590396 0x24f202cc9b50226 0x16413b408d804a) (w 0x1c4028801f021a 0x214000856b09e2 0x200a089c01f03ea 0x3644494816d074e)) (q (w 0xda2097c34b063a 0xb8c36a8007096a 0x1a1c49388d507b6 0x4bc08986850d12) (w 0x164046847d02b2 0x7c04280510392 0x166086800100e2 0x943a684f10205))) (q (q (w 0x72c1bf818a811b 0x3702081c9b5010a 0x1cbc09c85610f92 0xf5434284f10536) (w 0x2343a6884b07b6 0x7244da8103004a 0x4038808500a2 0x5ea046c059021a)) (q (w 0x1c1eb8101080a 0x16642ea85d70aca 0x2354554838b011e 0xdfc42d817502c2) (w 0xb9c03489c11fa6 0x19440e48b4305ca 0x2832003c0250696 0x12d42eb83690336)))) (q (q (q (w 0xb9417386d51382 0x1a1c4938b4305c6 0x56400386850d12 0x23449e802508fa) (w 0x1440e4807100b2 0x434000801f010a 0x1c6ed88a2800f 0x117a00fc07100a2)) (q (w 0x400f85a318c6 0x14445182210876 0x1c038864b010a 0x3140ee8732803f) (w 0x44da801f0696 0xd4200fc007120e 0x174a00fc01f000e 0x1fdc02785b1014e))) (q (q (w 0x92400240258eea 0x943b187eb0436 0x30dc27a8c710dce 0x101c205813d036a) (w 0x23cc6318a27117e 0x21142b5864b0386 0x7144bb8d7e800b 0x2bfc04b813111f2)) (q (w 0x1994003824d153e 0xc740b68327136a 0x228c2b58005175e 0x10ec00f80011ba6) (w 0x1c0388051010a 0x1460f780bc800b 0x241c00389b5000a 0xc4c21e4005800e))))))) (q (q (q (q (q (q (w 0xb6c45f88d90c8a 0x6c404b83a9076a 0x72c0ae83c306fe 0x241c0ac834b136a) (w 0x1c00f8845000a 0x459a8070800b 0x1c00288f7010a 0x241c00389b500a2)) (q (w 0x8a44574005800e 0x7e2548004800f 0x30d439883cf04f5 0x1661c18c3280a3) (w 0x2166e989b500a1 0x2d4403282730635 0x224203854f013a 0x162046c1c30ad6))) (q (q (w 0x54a02cc6d30426 0x349c0c6817700ca 0x30cc2b08667195e 0xc4c45282130e5e) (w 0x6d43b1802480cb 0x39fc61b8c71027a 0x8a420a856b166a 0x2294606821b0446)) (q (w 0x374c44f883f0386 0x1c4000801f010a 0x102c0648024811f 0x39fc513854f027a) (w 0x2760e1856b166a 0xac032821b0475 0x80c02c86651152 0x26d4663809d115e)))) (q (q (q (w 0x1a1418181c3114a 0x35f445040658d12 0x227c047868500ca 0x140428dd3107e) (w 0x196000801f00e2 0x1aac22b8b1906b1 0x192c032839d0402 0x374c41f81c3136a)) (q (w 0x1c4000801f010a 0x374c45c4065800a 0xbca032c07100ca 0x3b8c132408583ce) (w 0xbcc1d580b704be 0x28ec18183e707be 0x26d439880930d0a 0x23e002806500e2))) (q (q (w 0x2161ef808507cd 0x1b4c1c28b69078d 0xd0c09d40938cca 0x18c4317818d087e) (w 0x193418985f305a6 0xc4c1ca8c9e814f 0x32659883bc818b 0x312081c3a10555)) (q (w 0x75c1f0410d8ece 0x2141808a1905e6 0x303410d808c8227 0x22404e84fb00ce) (w 0x9ba033ccc70ad6 0x236332808996d2 0x26425d82f30191 0x29c3b386ab018a))))) (q (q (q (q (w 0x43204cc1c3195e 0x4dc09e81090096 0x86c111808d127a 0x249c0e18c0d042e) (w 0x8ec04c408d8606 0x70c6c5802b1446 0x26601586870d12 0x229c08481f91905)) (q (w 0x27607480fd026e 0x86c14f8d2702e1 0x2642b2809d1446 0x1a1c049893d0056) (w 0x1ca404686850d12 0x249c0e1833d00ce 0x19e089885b0606 0x1ca2046cee315fd))) (q (q (w 0x24f459a8093a08a 0x714342808c8133 0xf940d080970132 0xc743ec835d02da) (w 0x2361818327073a 0x2354033810311dd 0x140008113011a 0x1c40478065003e)) (q (w 0x196181824e803f 0xec450c824f1279 0x19e0ac834b0246 0x1960ac80651279) (w 0xf9a046c1d7023d 0x3afc36c81d3017e 0x7c0ac847d0606 0x34c4b5401f800a)))) (q (q (q (w 0x100a047c1070222 0xa4404240998522 0x482042c01f000a 0x35ec49e409d803e) (w 0x15ac51384011696 0x92053c8b90522 0xeb409e81b518e2 0x289c19a8401043a)) (q (w 0xc2c6948b490386 0x462012c9270ad6 0x9446a80bf864e 0x216c000800500e2) (w 0x27445c8961014e 0x140008071010a 0x352c3e14001803e 0xf22012c01f136a))) (q (q (w 0x20402740118022 0x27bc1d082f4809f 0x9445c801f000a 0x19ec14640018002) (w 0x79405880b70516 0xbd41f383a105e6 0x400282350522 0xe8c1e04001803e)) (q (w 0x2f2002c329068e 0x303434280ed015a 0x4038804d120e 0x1a1c6b080b2803f) (w 0x8842788c0d0d12 0xc3447240258c96 0x1cdc1fc833105de 0x94606868500da)))))) (q (q (q (q (q (w 0x88400f80371cca 0x7e038864b0002 0x241c6ed8c691cc9 0x134038801f0036) (w 0x3a8c46c401f8002 0x241c03d82371542 0x96000804d00e2 0xe47328ae70181)) (q (w 0x40388037004a 0x31a446a401f803e 0x174468e811a804b 0x1b6c36984b50d56) (w 0x1a244548dd10cca 0x303474381010d0a 0x1c406e864b0036 0x14201bc3030002))) (q (q (w 0x1ab40a040518e1e 0x3643b189a50f9a 0x22bc2f988a500a2 0x13445180dd0452) (w 0x22e400d800300e2 0x158c05540518002 0x14423387130b3a 0x6c11488af114a)) (q (w 0x2ea028c0011172 0xc1203dc5690d12 0x2d3434286871ba2 0x206111821b0802) (w 0x227c54a81d715fd 0x88c04088a900a2 0x1ec01b82170436 0x3743258229115e)))) (q (q (q (w 0x228c45c80710036 0x7e00f8001009a 0x1c2028c1170119 0xb5c2a440819ba6) (w 0xb5c42d408591e6 0x320c258409d924e 0x18b40aa8b7b1152 0xdac4648671048e)) (q (w 0x3b3c4d18bcd1ace 0xe5c18982cd058a 0x229400f810b0e2a 0x228c45c80dd0c96) (w 0x40998071009a 0x2e6c44f40a78102 0x402688a3014e 0x1a2465240a78102))) (q (q (w 0x303408080370272 0x22e406e864b114a 0x1c4000804d1146 0x70c2b58ee4806f) (w 0x29c41f8223000e 0x1c404088b9003e 0xe5c18981e8800f 0x1a240578d7d206e)) (q (w 0x303408080370d0a 0x37642f988a5000e 0x7c053883f0386 0x228c45c80dd0c96) (w 0x1c40408001009a 0x199410b8088800f 0x228c18188a9006e 0x4da01bc001009a))))) (q (q (q (q (w 0x5fc37487850196 0x2262f987d70ed6 0x410c04486ad05a5 0x1c5401b8b3500d2) (w 0x17cc45282ef206e 0x22e406e81c31bb2 0x1c4000804d1146 0x29c41f8007113e)) (q (w 0x379a003c081003e 0xb143ed8a0d02aa 0x1c43eb817f0dd2 0x22e200fc0010e2a) (w 0x1c04080378036 0xf2c045816e800f 0xf9c1ef80d10346 0x2261a885488103))) (q (q (w 0x29e000804d000e 0xf3c63040ab8292 0x55c3998ed10e62 0x29e05380ab10b6) (w 0x33ac564827504a5 0x2ae38a8313072e 0x26943cc815b019d 0xd0424440ad8ed6)) (q (w 0x2be1cb89a31592 0x40268a3b0895 0x5e444540b1800e 0x2a544d286e704ea) (w 0x30dc27a8c230032 0x37446be871d0306 0x1cc4250873707da 0x30343af81010d0a)))) (q (q (q (w 0x3dc072864b0be6 0xcea00ccc711926 0x399401480ab1b06 0x85c10d8223149e) (w 0x3dc6498c710032 0x17cc053807b0162 0x1c038864b0002 0x1c51d8be48033)) (q (w 0x29c45f240198032 0x2c400c8039000e 0x3ec20a40198002 0x660038019065e) (w 0x222014c433015d 0x1c00084f1026a 0x2260e18f2480f7 0x2dea03dc01900f6))) (q (q (w 0x2b5c59a8f1105b6 0xf7c23c847708da 0xc0c51d80e107ce 0x64003807101e2) (w 0x260c60640a780f6 0x37439886f10d0a 0x29c42d81570146 0x22403d800700e2)) (q (w 0xb7c022407b8032 0x284c36d83df0cea 0xb1460f40a38606 0xc4c1668bcd0b3a) (w 0x2846a240a79346 0xd8a050c00700f6 0x12d44c440ab8e2a 0x199429084631a1a))))))))) (q (q (q (q (q (q (q (q (w 0x31fa057c3fb0876 0x12c343871104e6 0x1d8c05788f71906 0x11c0fc81eb0046) (w 0x4dc09e886b0212 0x23cc05e80e901fa 0x1c46ec800311fe 0x2b42011c0010386)) (q (w 0x236418f87211072 0x13fc47b8069014e 0x23fc27180230ae2 0x70c00380710006) (w 0x1ec05e80190142 0x4026890711e6 0x8c12b88be8047 0x1ec000804d017a))) (q (q (w 0x68c0b74023800e 0x28c1f383df099a 0x202051c6650606 0x3cc4b040818606) (w 0x313c034801e814f 0x1fd41f48c6f0202 0x3a46a0821706fe 0x105453683df01fa)) (q (w 0x28ec0518081149e 0x17cc1818133065e 0x70c038864b1bb2 0x24a00fc0a70002) (w 0x8c00f803914e2 0x1c03d80190002 0x59c13040198142 0x400c804d014a)))) (q (q (q (w 0x1aac3a585e6803f 0x132416380150a4a 0x202c37484d7004e 0xc4c1cb8b2512d6) (w 0x13c400087150036 0x94038864b0be6 0x7c00d800911de 0x1340528303062a)) (q (w 0xf2a00ac0190002 0x3431585eb0362 0xb1c0b5894707ca 0x2418184c9081e) (w 0x2ccc0ec8242801b 0x24f420086510002 0x54006802500e2 0x294004801b11de))) (q (q (w 0x640038001009a 0x77c0d383c4801b 0x19d428585e70822 0x5ac0d2852b0d52) (w 0x1c00084c9058e 0x1e2200ac0190036 0x23241b5854d0212 0xe5c59280ab1592)) (q (w 0x31a2011c7150626 0xac01188d50032 0x23bc49380710be6 0x7c0048303062a) (w 0x343948015127a 0x402680a5000e 0x2c0200ac0190036 0x2c944b5851f09c6))))) (q (q (q (q (w 0x7c18983970026 0x34394800911de 0x5453880710036 0x64000804d014a) (w 0x1340528025000e 0x1e00c801b0002 0x232c07480fd1115 0x336401a40099476)) (q (w 0x26417a859f03da 0x360c8896505d2 0x17c2009ce771571 0x5639b8237042e) (w 0x1ad412286fd1085 0x66003800110b6 0x1d0a00fceb700e1 0x1aac3258247159a))) (q (q (w 0x16842ac804104da 0x168c2e7805f0cca 0x1c48388f7117e 0x20a011c00100e2) (w 0xe417a805f0cca 0x8c5cd88d5118a 0x2f0a011c0070002 0x173c0448559002a)) (q (w 0x448388f70a92 0x399200ac0071456 0x64044802583e6 0x4d45158023002a) (w 0x564db80070002 0x1c448385cf0065 0x5459a8025000e 0x1c409a8007136e)))) (q (q (q (w 0x173c00640158002 0x24f40c488b8801b 0x1cd200ccadb001a 0x2240ca8cc3030a) (w 0x15242e782350572 0x28ac00089071146 0x92c44f4025800e 0x6ec3e78a950eda)) (q (w 0x176421681b3039a 0x12d408d86311a76 0x22a42ac87070d56 0x6fc2f9864b107e) (w 0x173c0c880390ac2 0x9e000800700e2 0x186c01681ad0675 0x24f445c8665046a))) (q (q (w 0x28ac00c8025004e 0xa4c45c4019800e 0x1c0388adb001a 0x6442b084fa8057) (w 0xb60388401000e 0x83c03980610c29 0x2f9407b82b90566 0x7c59a82350d0a)) (q (w 0xac012802d1172 0x1c451580190876 0x409a8015000e 0x36148800c802b) (w 0x2f340d98a951195 0x1aac25a88e50bb2 0x4d42ac87070dfa 0x6442b085cf0002)))))) (q (q (q (q (q (w 0x144a00cc0bd000e 0xa9a00fcbb907d6 0xc4fa88cb0366 0x14ec6a3801f12b2) (w 0x158400680190086 0x173c0c886b50072 0x1c00a8961017a 0x444b540158002)) (q (w 0x2c04a85e70b66 0xa44264852b02d6 0x235400380f31172 0x452008c01b18d2) (w 0x85c13e82b30016 0xa444f7899f0b76 0xc2c0388d29000e 0x2c943a085108033))) (q (q (w 0x25ac088842b1a9a 0xc2c49385f30032 0x216c46a8001127a 0x66038801b1172) (w 0x7e00d84e7184d 0x962c084c50add 0x139c00f809502f9 0x11f4003851f004a)) (q (w 0x66413e814e803f 0x2dd41bf824711de 0x7c4b58b25045a 0x235418580110032) (w 0xa44000885b18d2 0x6c00380f31172 0x402680a502ce 0x6606a886a8023)))) (q (q (q (w 0x1da00fc0e701f1 0x4d405240259bd2 0x2b12015c0110002 0xac00d802d98d2) (w 0x64449e4033806e 0x1a140f2859e806b 0x6c10b824305ea 0x1c401a86511886)) (q (w 0xd62b0802b000e 0xa4417a81e507cd 0xb7c1634039846a 0xd4020cd1b07ea) (w 0xe201ac02b000e 0x10449e82970f5a 0xcc0388035165a 0x3422015c0070056))) (q (q (w 0x92008c02b0022 0x54008402580f2 0xaa019c4f10057 0xe642d803581de) (w 0x2144030c3f90321 0x1c0198039006a 0xe60198960806b 0x7a034c34d026d)) (q (w 0x19a43eb40738dbe 0x1ce003807280ef 0x184c731848500ed 0x19442fb81fb0852) (w 0x166449e83990a3a 0x359c16581070212 0x3b3c56489a30052 0x23bc38a8397179a))))) (q (q (q (q (w 0x138c019857100e6 0xc2c694800312d6 0x3cc45c80010022 0xd4038803911aa) (w 0xd6325806c8053 0x3cc45c80010052 0x19ba014c0710072 0x7ca01cc3a500a2)) (q (w 0x1c3504051800e 0xa6028802880e7 0x4400380610029 0x18449380158052) (w 0xcc00a8913000e 0x40268906802b 0x2432028c0150053 0x402883f9009a))) (q (q (w 0xcc00a80bd000e 0x10d419f8742802b 0x14606185070b42 0xcc4b080f31171) (w 0x9e013801080c3 0x12203bc22900c1 0x350409e83970096 0x28ec34085c10612)) (q (w 0x540e180070002 0x2406e80270022 0x26030803300ee 0x26004847f107d) (w 0x1c2348b6f0351 0x540e180011bb2 0x7c446c40278022 0x19a4024cef9179a)))) (q (q (q (w 0x400380270cce 0x2d7c355804880ef 0x1c2e780010daa 0x12424b80b48093) (w 0x173c23e82b90566 0x33400880071456 0x4445f800311fe 0x19947a840498002)) (q (w 0x8d400880150386 0x1cf41a24079800e 0x7f40fd86e90c62 0x1f5c3d18069044e) (w 0x46ec8033000e 0x17cc00880150386 0x782034c0710c96 0x23dc1ff80690e22))) (q (q (w 0xacc13883fd00f2 0x173c606818f0c22 0x445f8a2b00ee 0x17cc4518007046a) (w 0x8d402480710c96 0x152403080071146 0xcc20a80010012 0x1c4c788b88013)) (q (w 0x263c11440498012 0x12600380090092 0x15b430884810bb1 0x1cc0044027804e) (w 0x260198049115e 0x91c0258c6d14a1 0x11f40478269127a 0x1c440134049808e))))))) (q (q (q (q (q (q (w 0x17cc32586e9190e 0x1d9c10b813d0092 0xcc6ec8e7f0f12 0xcd410e87690ec6) (w 0x424038830b1a52 0x440e18001026e 0x1c46a8291002a 0x1bf44f7402790b6)) (q (w 0x2140048027000e 0x2400a80110002 0x404e8010804f 0xbbc4f74049802a) (w 0x401380850092 0xac00480150022 0x8a200ac2670013 0x5600a800901ea))) (q (q (w 0x15449e865100d9 0xc4b5800100e2 0x1c401a80010022 0x1c00688d50002) (w 0x1bf2006c0150012 0x241c5fb8027800e 0x22006c015001a 0x14200ac00d1736)) (q (w 0x23642d1871504b6 0x1c21c8029004e 0x3419e80110002 0x8a013c0150012) (w 0x9c2d190431456 0x1c006833d002a 0xac00480110002 0x3602680008013)))) (q (q (q (w 0x1c65186fd124d 0x4600680090002 0x3a407e823107d1 0x306417788da802b) (w 0xfc41f78001124e 0x244c0088015114a 0x2400388f30066 0x1e3058001801a)) (q (w 0x2c02004c1590419 0xd3c12a84fd00a6 0x18843208e6b083a 0x21c01f8af9047a) (w 0x3645c81330002 0x22e2008c06311dd 0xa92006c00d01fe 0x560008439024e))) (q (q (w 0x8e0008159104d 0x2013c6630001 0x104c0004029882e 0xce11e80008057) (w 0x201ac6970001 0x163c000403f8cc2 0x12e2ff80008093 0x2026c6010001)) (q (w 0x187c00040518c4a 0x15630e800080a7 0x2030c41d0001 0x8fc00040698d32) (w 0x1c6117800080db 0x2039c6210001 0x18fc00040778d1a 0x1ee5a3800080f3))))) (q (q (q (q (w 0x2040c0071975 0x33c40004085973e 0x24e69b8000811f 0x204ac4750001) (w 0x38dc00040999cb6 0x28e70480008143 0x2053ce970001 0x1fe400040ab9cce)) (q (w 0x2c65cb8000815f 0x2059c41f0001 0x2c9c00040b58842 0x2ee3528000816f) (w 0x2060c5ed0001 0x284400040c383b6 0x3263538000818b 0x2065c6bd0001))) (q (q (w 0x1c1cd40cd8c7a 0x33e3218000800f 0x2068c7610001 0x26440004087810e) (w 0x36644a800081a7 0x2072c2090001 0x169400040e79626 0x3ce306800081db)) (q (w 0x207bca150001 0x9fc00040f98cae 0x40655d800081ff 0x2081ccc50001) (w 0x142400041099782 0x43624c80008217 0x2089cabd0001 0xa0c000411586e6)))) (q (q (q (w 0x47e0ea80008237 0x2090c2cf0001 0xa1c0004123850a 0x4be15f8000824f) (w 0x2099c1870001 0x8e400041358c1e 0x4ee12080008273 0x209ec2a90001)) (q (w 0x2e9c00041418cfe 0x53611980008293 0x204dc09b0001 0xb54000414f90ee) (w 0x54e0ce800082a3 0x20aac1af0001 0x474000415791d2 0x3f407480188003))) (q (q (w 0x476562800c8033 0x241a0adc9e10195 0x140c39a415d8042 0x4720b0c5cf021a) (w 0x374451416781b2 0x43445881ab027e 0xc4cf8033010e 0xcdc44f416d842e)) (q (w 0x5b6019821702da 0x59c0b680dd0a91 0x59e08e801b023a 0x241c053834700cd) (w 0x10ec089885b0042 0x29c1d1843480cf 0x4a412e83c3041a 0x21c0ac847d025e)))))) (q (q (q (q (q (w 0x340b380670696 0x340108907028e 0x4ea033c16710b6 0x53c000411382c2) (w 0x1522033c067025f 0x54483413b802a 0x4ec00680670042 0x4340a0400d80ce)) (q (w 0x32a006c067001a 0x8c033413b8066 0x3b404d400d801a 0x36097811d001a) (w 0x157c2cc8d230e85 0x1c0452a80db0d56 0x15405a806d07e6 0x3423e80cb019e))) (q (q (w 0x21c27486ff08de 0x6e40ad40558ae2 0x15602a872b1172 0xbe25c8163005d) (w 0x15602480550881 0xbc52a803b0241 0x85c008800d0e56 0x235404f8089066a)) (q (w 0x11f445c896110b6 0x21c02a84410ae2 0xfec0904011801a 0x25845a584fb042e) (w 0x3400885611172 0x15c404384508023 0x25a017c8a1113e 0xb74092805b1e2a)))) (q (q (q (w 0x1c0421980cd0c76 0xee04385290862 0x34043847d0169 0x1d24057405588de) (w 0x15202dc47d01e6 0x31a01dc4e90076 0x249c46a88ef1b8e 0xbe006802f12c2)) (q (w 0x124008803b0881 0x5a4181805a8077 0xec2208571005e 0x85c06540118022) (w 0x29c46a88b9133e 0xbe09d80118022 0x1bfa01dc15500f5 0x13a4477872b063e))) (q (q (w 0x21c23e80a700c6 0x4401788d50ae2 0x35c48340118882 0x43c483402f801a) (w 0x374008c00d0022 0x13ac196811480ab 0x364038806d10d6 0x21c23e806311b2)) (q (w 0xe00188ff0ae2 0x22fa02dc47d0125 0x15400880750006 0x21c04a4003801a) (w 0xe008800300ab 0x4a40698b7f0395 0x11f40ac83031d7e 0x22008c8b90616))))) (q (q (q (q (w 0x21c032843b086a 0xc008847d0696 0xac028400991aa 0x2606e80088023) (w 0x28ec191809907e5 0x21c019807300f6 0x26004802b88fa 0x5cc0ee402f805e)) (q (w 0x4341a58087011e 0x6001802f0002 0x342001c00d0575 0x38412a83f3024e) (w 0xcc039800d01ee 0x24001847d010e 0x15400040038002 0x56409540018006))) (q (q (w 0x4a2001c34b010e 0xc04381590216 0x43c05489068007 0xaea004c00d1172) (w 0x340a38003044a 0xac004800108fa 0x54000c0010036 0xe0068017120e)) (q (w 0xe00180230001 0xc04d805f01f1 0x7a000c05b0002 0x12c3dc4003823e) (w 0x42004c6f30df6 0x3609c80270bde 0x229a001c00312c1 0x9a402e805702ca)))) (q (q (q (w 0x19ac1758de904be 0x9c1488139001a 0x3601c80250002 0xc0402e867306f5) (w 0x134128832b02be 0x58c395847b004e 0x97c3398ec88023 0x11dc50c805704d2)) (q (w 0x11ec0138011007a 0x46000816302d2 0x44038806d08ed 0x13c5bb401182d2) (w 0x312c4d280ad0ef2 0xfec03940158ad2 0x86410f801509f6 0x12c1b2899f18e2))) (q (q (w 0x54c61340158cce 0x216c45c88d5002a 0x44013843b124e 0x85c1a988b88023) (w 0xe00680030022 0xe9408b808d1731 0x463798084801b 0x22e2001c00d0005)) (q (w 0xea001c00305f6 0x20a001c003004e 0x9c02f8b990606 0xc5cd81e30002) (w 0x11416f8b988007 0x29c03b85eb0302 0x13240b582c70016 0xe00182790002)))))))) (q (q (q (q (q (q (w 0x40200ac3291a31 0xcc009401f8066 0x52009c31d004e 0x216c45c81c3013a) (w 0x158429084e30006 0x1c4b040158162 0x141c46a8015000f 0x56001885b124e)) (q (w 0x5438581190005 0x2dc00340159172 0x9c009815511aa 0x5449385070006) (w 0xb5c05f400790b6 0x249c00189b711aa 0x366a009c85b1172 0x47c00f86ed0de6))) (q (q (w 0x7e6318960802b 0x1c4b58013002a 0x1f408d40078006 0x4f2009c52900be) (w 0x2e6c31a4015804e 0x52009c0070026 0x3b400340158052 0x4c4b58003003e)) (q (w 0x144c008842e800f 0x140a186f50672 0x12bc1948c1105e6 0x1112002c0070a4a) (w 0x1a403f85eb036e 0x1bc0b580a119ee 0x1c26480410006 0xb1c16e80448007)))) (q (q (q (w 0x4600080ff0156 0x1c0b5800b0005 0xb2001c00500d6 0x42002c8b9000e) (w 0x40018005000e 0x3f40ab400381ca 0x18d2002c11301d2 0x3417d40078212)) (q (w 0x2740038b9b1172 0x4240038b9b1172 0xf940cf808c800f 0xe74001803f0606) (w 0x22e2006c635000e 0x18d4193800d0232 0x2cc0284007800e 0x1e0848006801b))) (q (q (w 0xda008c21f1375 0x6c5624013800e 0x4c0038c69000e 0x3140018d0a800f) (w 0x4072001c303000e 0x30403c83fb008e 0x57445c40078002 0x4340f740138006)) (q (w 0x15240848012803f 0x22c02240238006 0x1840a486d309a2 0x30409c82f90176) (w 0x401f80490186 0x3fc77c8102804b 0x8c4838003021a 0x292446a40278006))))) (q (q (q (q (w 0xb944e0814b06fe 0x24f409b8b43020e 0x249c00c80fb029a 0x62014c003039e) (w 0xfc012802901ce 0x8c2a480270006 0xc6400c40258006 0xe345a080fa8033)) (q (w 0x64001854911aa 0x6c0118033007e 0xc013802502a2 0x43411b81028033) (w 0x8c07f80890006 0xaec00b80bd0a92 0x5c05280030032 0x241a00bc0030032))) (q (q (w 0x241a00cc003003e 0x228a00fc003028a 0x2f400b801f1b8e 0x142011c0030032) (w 0xfc01180330b12 0x2f400f8907006a 0x29400180170032 0x4c42d401f8006)) (q (w 0x432780068027 0x4c00b8214800f 0x23c2c680588047 0x27cc1718081007e) (w 0x9600f80170042 0x2cdc1c1813504b9 0xfc01a808f0b1a 0x4c0118025002e)))) (q (q (q (w 0x98401080368027 0x982009c013003e 0x4c00780eb01ae 0x4e07d800f803e) (w 0x5c1ea837f038d 0x3c00280130392 0x47c06a4005803e 0x2352010c01f001e)) (q (w 0xb9406a814b0262 0x249c49e8b4305c6 0x3c01f80210392 0x1600f8013000a) (w 0x1401a8e910019 0x5c019803f01fe 0x3fc17e4005801e 0x14006c85b001e))) (q (q (w 0x23540888136800b 0x4b40e080b90036 0x5c05b804303fe 0x4c09f8005001e) (w 0x160068001003e 0x3c15d80330145 0x3bc002c003000a 0x3e10582fa801b)) (q (w 0x1c4b585230939 0x4e402980610012 0x24f401f81330182 0xc00a80430092) (w 0x22003c001000a 0x30406480611a96 0x1f2a003c0070266 0x410c10588ef0022)))))) (q (q (q (w 0x3f044db88d5003a 0x249c076893d0c9e 0x400380191172 0x12fc1ed4007800a) (w 0x23c2b081c9007e 0x3400c8007006a 0x241a003c00501ea 0x48c56240038006)) (q (w 0x1407184f112e6 0x3d4003801b1172 0x12bc0354007800a 0x132429880df0bce) (w 0x2f3a004c0050002 0x2440048a9f0016 0x3c4de4009800a 0x400e8009020a))) (q (w 0x18d445c810f000a 0x424003800300ea 0xe07080048003 0x12003c0f10009) (w 0x1c1f940058062 0x400182310182 0x13 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,180),(1,1482899),(2,16912916525),(3,1482885),(4,44),(74,16980394165),(171,15234908292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2480438 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (w 0x1c0ab80950009 0x480010006 0x0 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h3 h28 h30 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h120 h122 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z825 1),Z1726,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z304 7),Z3999,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1058,(R u37 Z1906 37),(R u101 Z2746 101)⟩,⟨⟨(R u74 Z488 74),Z4072,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u84 Z1225 84),(R u74 Z2158 74),(R u121 Z3036 121)⟩,⟨⟨Z687,(R Z4167 u62 62),Z687,Z687⟩,Z1554,Z2366,Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,Z1760,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z338 7),Z4018,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1940 101),(R u120 Z2795 120)⟩,⟨⟨Z523,Z4092,Z523,Z523⟩,(R u121 Z1270 121),Z2251,(R u121 Z3138 121)⟩,⟨(R u71 Z736 71),Z1574,Z2388,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z908,Z1828,Z2643⟩,⟨⟨(R u71 Z370 71),Z4036,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),(R u120 Z2049 120),(R u120 Z2841 120)⟩,⟨⟨(R u74 Z574 74),Z4114,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1355,(R u37 Z2281 37),Z3231⟩,⟨Z770,Z1597,Z2427,Z3609⟩⟩,⟨⟨⟨Z189,Z3962,Z189,Z189⟩,(R u84 Z997 84),Z1869,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u74 Z469 74),Z4054,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1177,Z2086,(R u57 Z2925 57)⟩,⟨⟨Z631,(R Z4138 u62 62),Z631,Z631⟩,(R Z1392 u92 92),Z2329,Z3318⟩,⟨Z795,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2472,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),Z1730,Z2537⟩,⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u37 Z1911 37),Z2772⟩,⟨⟨Z496,Z4078,Z496,Z496⟩,Z1235,Z2183,(R u121 Z3040 121)⟩,⟨Z705,Z1558,Z2370,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3919,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z887 u20 20),Z1765,Z2606⟩,⟨⟨(R u7 Z342 7),Z4022,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1973 7) 37),Z2804⟩,⟨⟨Z532,(R Z4100 u62 62),Z532,Z532⟩,(R u121 Z1277 121),Z2258,(R u121 Z3149 121)⟩,⟨(R u71 Z745 71),Z1582,Z2395,Z3500⟩⟩,⟨⟨⟨Z156,Z3947,Z156,Z156⟩,Z932,(R (R Z1840 u44 44) u164 164),Z2647⟩,⟨⟨(R u1 Z401 1),Z4040,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1148 7),(R u120 Z2054 120),(R u120 Z2889 120)⟩,⟨⟨(R u74 Z583 74),Z4120,(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2290 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z774,Z1604,Z2434,Z3635⟩⟩,⟨⟨⟨Z267,Z3966,Z267,Z267⟩,(R u84 Z1019 84),(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37)⟩,⟨⟨(R u74 Z476 74),Z4058,(R u74 Z476 74),(R u74 Z476 74)⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z644,Z4142,Z644,Z644⟩,(R (R Z1469 u30 30) u157 157),Z2340,Z3323⟩,⟨Z799,Z1659,(R Z2484 u128 128),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z853 65),Z1749,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1077,(R u101 Z1932 101),(R u120 Z2783 120)⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3116 57)⟩,⟨(R u7 Z716 7),Z1563,Z2374,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,(R Z1791 u3 3),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z362 71),Z4026,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1999 71) 101),Z2821⟩,⟨⟨Z541,Z4104,Z541,Z541⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2267,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z751 71),Z1586,Z2408,Z3506⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3951,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z944 84),Z1849,(R u60 Z2661 60)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4044,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u71 Z1163 71),Z2059,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z599,(R Z4128 u62 62),Z599,Z599⟩,Z1381,(R u101 Z2304 101),Z3255⟩,⟨Z778,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z286,Z3970,Z286,Z286⟩,Z1023,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨(R u74 Z480 74),Z4064,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u120 (R u84 Z1215 84) 120),Z2117,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4148,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,(R Z1473 u157 157),(R Z2353 u62 62),Z3328⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),Z2488,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3902,(R u65 Z33 65),(R u65 Z33 65)⟩,Z869,Z1753,Z2577⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1088,(R u101 Z1936 101),(R u120 Z2791 120)⟩,⟨⟨(R Z514 u3 3),Z4088,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 Z1253 57),Z2220,(R u57 Z3124 57)⟩,⟨(R u7 Z723 7),Z1568,Z2382,Z3446⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3938,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u84 Z903 84),Z1817,Z2633⟩,⟨⟨(R u71 Z366 71),(R Z4032 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),Z2026,(R u120 Z2833 120)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4108,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,(R u74 Z1322 74),(R Z2274 u124 124),Z3211⟩,⟨Z764,Z1591,Z2414,Z3547⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3955,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z950 84),Z1865,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z424 65),Z4050,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4132,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1388 u92 92),(R u101 Z2313 101),(R Z3261 u128 128)⟩,⟨Z788,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨Z293,Z3974,Z293,Z293⟩,(R Z1046 u5 5),(R u101 Z1899 101),(R u101 Z2734 101)⟩,⟨⟨(R u74 Z484 74),Z4068,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u120 (R u84 Z1221 84) 120),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R Z4156 u62 62),(R (R (R Z677 u10 10) u30 30) u142 142),(R (R (R Z677 u10 10) u30 30) u142 142)⟩,(R Z1497 u94 94),Z2359,Z3359⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),(R u57 Z2499 57),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z828 1),Z1727,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z314 7),Z4000,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1060,(R u37 Z1907 37),Z2748⟩,⟨⟨(R u74 Z490 74),Z4073,(R u74 Z490 74),(R u74 Z490 74)⟩,(R u120 (R u84 Z1226 84) 120),(R u74 Z2161 74),(R u121 Z3037 121)⟩,⟨(R u74 Z691 74),Z1555,Z2367,Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,Z1761,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z339 7),Z4019,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1098 u30 30) u150 150),Z1957,Z2796⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,(R u121 Z1271 121),Z2253,(R u121 Z3142 121)⟩,⟨(R u71 Z739 71),Z1579,Z2389,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z910,Z1831,Z2644⟩,⟨⟨Z386,Z4037,Z386,Z386⟩,(R u7 Z1143 7),Z2050,Z2858⟩,⟨⟨(R u74 Z576 74),Z4115,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1358,(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z771,Z1598,Z2430,Z3610⟩⟩,⟨⟨⟨Z258,Z3963,Z258,Z258⟩,(R u84 Z1000 84),Z1870,(R u84 Z2689 84)⟩,⟨⟨(R u74 Z470 74),Z4055,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1182,(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z635,Z4139,Z635,Z635⟩,Z1393,Z2330,Z3319⟩,⟨Z796,(R (R Z1656 u94 94) u128 128),Z2474,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z845 65),Z1732,Z2541⟩,⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R u37 Z1913 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R u57 Z1239 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R u7 Z710 7),Z1559,Z2371,Z3390⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3920,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u84 Z891 84),Z1773,Z2607⟩,⟨⟨(R u7 Z343 7),Z4023,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,(R u37 (R u7 Z1974 7) 37),Z2806⟩,⟨⟨Z535,Z4101,Z535,Z535⟩,(R u121 Z1279 121),Z2260,(R u121 Z3150 121)⟩,⟨(R u71 Z746 71),Z1583,Z2401,Z3501⟩⟩,⟨⟨⟨Z159,Z3948,Z159,Z159⟩,Z935,(R (R Z1842 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u1 Z402 1),Z4041,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1149 7),Z2055,(R u120 Z2891 120)⟩,⟨⟨(R u74 Z585 74),Z4121,(R u74 Z585 74),(R u74 Z585 74)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2291 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z775,Z1605,Z2435,Z3641⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3967,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1889 101),(R u37 Z2710 37)⟩,⟨⟨(R u74 Z477 74),Z4059,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u84 Z1209 84),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨(R Z646 u69 69),(R Z4145 u62 62),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1470 u30 30) u157 157),Z2342,Z3324⟩,⟨Z800,(R u37 (R u1 Z1666 1) 37),(R Z2485 u128 128),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z856 65),Z1750,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,(R u101 Z1933 101),Z2784⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,(R u57 Z1248 57),Z2217,(R u57 Z3117 57)⟩,⟨(R u7 Z719 7),Z1564,Z2375,Z3430⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3928,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z899,Z1799,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z363 71),Z4027,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1124 u94 94),(R u101 (R u71 Z2000 71) 101),Z2824⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z2270 u124 124),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z758,Z1588,Z2409,Z3519⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3952,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z945 84),Z1851,(R u120 Z2674 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4045,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u71 Z1165 71),Z2064,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z602,(R Z4129 u62 62),Z602,Z602⟩,Z1384,(R u101 Z2307 101),(R Z3258 u128 128)⟩,⟨Z780,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3661⟩⟩,⟨⟨⟨Z287,Z3971,Z287,Z287⟩,Z1027,(R u101 Z1895 101),(R Z2722 u181 181)⟩,⟨⟨(R u74 Z481 74),Z4065,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u120 Z1217 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨(R (R Z674 u10 10) u142 142),(R Z4151 u62 62),(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,(R Z1494 u94 94),(R Z2354 u62 62),Z3351⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z871,Z1754,Z2586⟩,⟨⟨(R u7 Z335 7),(R Z4015 u62 62),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1089,(R u101 Z1937 101),(R u120 Z2792 120)⟩,⟨⟨(R Z515 u3 3),Z4089,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1254 57),Z2221,(R u121 Z3132 121)⟩,⟨(R u7 Z725 7),Z1569,Z2383,Z3469⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3939,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u84 Z904 84),Z1818,Z2639⟩,⟨⟨(R u71 Z367 71),Z4033,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,Z2029,(R u120 Z2834 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4109,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2275 u124 124),Z3225⟩,⟨Z765,Z1592,Z2415,Z3548⟩⟩,⟨⟨⟨Z185,(R Z3958 u62 62),Z185,Z185⟩,(R u84 Z952 84),Z1866,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u65 Z430 65),Z4051,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z623 u5 5),Z4133,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1389 u92 92),(R u101 Z2317 101),(R Z3262 u128 128)⟩,⟨Z790,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2462,Z3668⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3975,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1049 u5 5),(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R u74 Z485 74),Z4069,(R u74 Z485 74),(R u74 Z485 74)⟩,Z1222,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z4157,(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,(R Z1498 u94 94),Z2361,Z3372⟩,⟨(R u1 Z814 1),Z1712,(R u57 Z2503 57),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z833 u145 145),Z1728,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4001,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1064,(R u37 Z1908 37),Z2753⟩,⟨⟨(R u74 Z491 74),Z4074,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u120 (R u84 Z1227 84) 120),(R Z2164 u122 122),(R u121 Z3038 121)⟩,⟨(R u74 Z696 74),Z1556,Z2368,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,Z884,Z1762,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z340 7),Z4020,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1100 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),Z2797⟩,⟨⟨Z526,Z4094,Z526,Z526⟩,(R u121 Z1274 121),Z2254,(R u121 Z3143 121)⟩,⟨(R u71 Z740 71),Z1580,Z2392,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z915,Z1837,Z2645⟩,⟨⟨Z387,Z4038,Z387,Z387⟩,(R u7 Z1145 7),(R u120 Z2051 120),(R u120 Z2886 120)⟩,⟨⟨Z579,Z4116,Z579,Z579⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2285 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z772,Z1600,Z2432,Z3613⟩⟩,⟨⟨⟨Z261,Z3964,Z261,Z261⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1876 37),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u74 Z472 74),Z4056,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1184,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z637,Z4140,Z637,Z637⟩,Z1447,Z2333,Z3321⟩,⟨Z797,(R (R Z1657 u92 92) u128 128),Z2476,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z847 65),Z1734,Z2557⟩,⟨⟨(R u71 Z327 71),Z4005,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1075 u69 69),(R u37 Z1915 37),(R u120 Z2780 120)⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3050 u124 124)⟩,⟨(R u7 Z713 7),Z1560,Z2372,Z3424⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3922,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u84 Z892 84),(R Z1787 u3 3),Z2613⟩,⟨⟨(R u7 Z344 7),Z4024,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨Z538,Z4102,Z538,Z538⟩,(R u121 Z1280 121),Z2262,Z3192⟩,⟨(R u71 Z748 71),Z1584,Z2404,Z3503⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3949,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R (R Z938 u3 3) u20 20),(R (R Z1843 u44 44) u164 164),Z2650⟩,⟨⟨(R u1 Z405 1),Z4042,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1158 71),(R u120 Z2056 120),(R u120 Z2892 120)⟩,⟨⟨(R u74 Z587 74),Z4122,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1378,(R u37 Z2294 37),Z3253⟩,⟨Z776,Z1606,Z2439,Z3644⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3968,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1890 101),(R u37 Z2712 37)⟩,⟨⟨(R u74 Z478 74),Z4060,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1210,(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R Z647 u69 69),Z4146,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1471 u30 30) u157 157),Z2344,Z3325⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),(R Z2486 u128 128),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,Z1751,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1082,(R u101 Z1934 101),Z2788⟩,⟨⟨Z509,Z4086,Z509,Z509⟩,(R u57 Z1250 57),Z2218,(R u57 Z3118 57)⟩,⟨(R u7 Z720 7),Z1565,Z2377,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z901 84),Z1813,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z364 71),Z4028,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1126 u94 94),Z2011,(R Z2829 u56 56)⟩,⟨⟨Z551,Z4106,Z551,Z551⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2272 u124 124),(R (R Z3209 u94 94) u122 122)⟩,⟨Z759,Z1589,Z2411,Z3524⟩⟩,⟨⟨⟨Z182,Z3953,Z182,Z182⟩,(R u84 Z947 84),Z1852,Z2676⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4048 u62 62),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u71 Z1167 71),(R u57 Z2067 57),(R u120 Z2908 120)⟩,⟨⟨Z605,Z4130,Z605,Z605⟩,Z1385,(R u101 Z2310 101),(R Z3259 u128 128)⟩,⟨Z785,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨Z288,Z3972,Z288,Z288⟩,Z1028,(R u101 Z1896 101),(R u101 Z2729 101)⟩,⟨⟨(R u74 Z482 74),Z4066,(R u74 Z482 74),(R u74 Z482 74)⟩,(R u84 Z1219 84),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z4152,(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,(R Z1495 u94 94),Z2356,Z3352⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),(R u57 Z2493 57),Z3750⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,Z873,Z1755,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z336 7),Z4016,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1092,(R u101 Z1938 101),(R u120 Z2793 120)⟩,⟨⟨(R Z519 u3 3),Z4090,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u121 Z1265 121),Z2222,(R u121 Z3136 121)⟩,⟨(R Z728 u143 143),Z1571,Z2385,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z905 84),Z1819,Z2641⟩,⟨⟨(R u71 Z368 71),Z4034,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),(R Z2034 u56 56),(R u120 Z2837 120)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R Z4112 u62 62),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1341,Z2276,Z3226⟩,⟨Z768,Z1594,Z2418,Z3550⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3959,(R u84 Z186 84),(R u84 Z186 84)⟩,Z958,Z1867,(R u84 Z2683 84)⟩,⟨⟨(R u65 Z431 65),Z4052,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R Z625 u5 5),Z4134,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1390 u92 92),(R u101 Z2320 101),Z3263⟩,⟨Z791,(R (R Z1653 u92 92) u94 94),Z2463,Z3670⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3978 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1051,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨(R u74 Z486 74),Z4070,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u120 Z1223 120),(R u74 Z2152 74),(R u121 Z2944 121)⟩,⟨⟨Z682,(R Z4160 u62 62),Z682,Z682⟩,Z1499,Z2362,Z3373⟩,⟨(R u1 Z819 1),Z1723,(R u121 Z2516 121),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3821,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u65 Z840 65),Z1729,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1067,(R u37 Z1910 37),Z2760⟩,⟨⟨Z493,(R Z4077 u62 62),Z493,Z493⟩,(R u120 Z1228 120),Z2170,(R u121 Z3039 121)⟩,⟨(R Z702 u94 94),Z1557,Z2369,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3916,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z885 u20 20),Z1763,Z2594⟩,⟨⟨(R u7 Z341 7),Z4021,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1101 u30 30) u150 150),(R u37 (R u7 Z1971 7) 37),Z2799⟩,⟨⟨Z529,(R Z4099 u62 62),Z529,Z529⟩,(R u121 Z1276 121),Z2256,(R u121 Z3144 121)⟩,⟨(R u71 Z742 71),Z1581,Z2394,Z3496⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,Z917,(R (R Z1839 u44 44) u164 164),Z2646⟩,⟨⟨(R u1 Z398 1),Z4039,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),(R u120 Z2053 120),(R u120 Z2888 120)⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z773,Z1603,Z2433,Z3632⟩⟩,⟨⟨⟨Z264,Z3965,Z264,Z264⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1885 37),Z2700⟩,⟨⟨(R u74 Z473 74),Z4057,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1196,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z641,Z4141,Z641,Z641⟩,(R (R Z1468 u30 30) u157 157),Z2336,Z3322⟩,⟨Z798,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2482 u128 128),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z849 65),Z1735,Z2560⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R Z1931 u166 166),(R u120 Z2781 120)⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,(R u57 Z1244 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105⟩,⟨(R u7 Z714 7),Z1562,Z2373,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z894 84),(R Z1788 u3 3),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z360 u136 136),Z4025,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1121,(R u101 (R u71 Z1997 71) 101),Z2819⟩,⟨⟨Z540,Z4103,Z540,Z540⟩,Z1288,Z2264,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u71 Z749 71),Z1585,Z2406,Z3505⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3950,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R (R Z940 u3 3) u20 20),(R (R Z1844 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4043,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u71 Z1161 71),(R u120 Z2057 120),(R u120 Z2901 120)⟩,⟨⟨(R Z597 u92 92),Z4123,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1379,(R Z2299 u173 173),Z3254⟩,⟨Z777,Z1614,Z2450,Z3645⟩⟩,⟨⟨⟨Z285,Z3969,Z285,Z285⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1891 101),(R u37 Z2714 37)⟩,⟨⟨(R u74 Z479 74),(R Z4063 u62 62),(R u74 Z479 74),(R u74 Z479 74)⟩,(R u84 Z1213 84),Z2112,(R u121 Z2937 121)⟩,⟨⟨Z652,Z4147,Z652,Z652⟩,(R (R Z1472 u30 30) u157 157),Z2347,Z3327⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),(R Z2487 u128 128),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z864,Z1752,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,(R u101 Z1935 101),(R u120 Z2790 120)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R u57 Z1251 57),Z2219,(R u57 Z3123 57)⟩,⟨(R u7 Z722 7),Z1566,Z2380,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3936 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z902 84),Z1814,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z365 71),Z4029,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),Z2022,(R Z2830 u56 56)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4107,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z2273 u124 124),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z761,Z1590,Z2412,Z3545⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3954,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z948 84),Z1855,(R u84 Z2677 84)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4049,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u71 Z1169 71),(R u57 Z2070 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,Z1387,(R u101 Z2311 101),(R Z3260 u128 128)⟩,⟨Z787,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨Z290,Z3973,Z290,Z290⟩,Z1032,(R u101 Z1898 101),(R u101 Z2732 101)⟩,⟨⟨(R u74 Z483 74),Z4067,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u84 Z1220 84),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4153,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R Z1496 u94 94),Z2358,Z3353⟩,⟨Z808,(R u101 (R u65 Z1703 65) 101),(R u57 Z2497 57),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,Z881,Z1758,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z337 7),Z4017,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1095,(R u101 Z1939 101),(R u120 Z2794 120)⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,(R u121 Z1268 121),Z2250,(R u121 Z3137 121)⟩,⟨(R u71 Z733 71),Z1572,Z2386,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3942,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z906 84),Z1822,Z2642⟩,⟨⟨(R u71 Z369 71),Z4035,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),(R Z2035 u56 56),(R u120 Z2839 120)⟩,⟨⟨(R u74 Z573 74),Z4113,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1353,(R u37 Z2278 37),Z3227⟩,⟨Z769,Z1595,Z2420,Z3551⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3961,(R u84 Z187 84),(R u84 Z187 84)⟩,Z969,Z1868,(R u120 Z2685 120)⟩,⟨⟨(R u74 Z467 74),Z4053,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u71 Z1175 71),(R u57 Z2083 57),(R u57 Z2924 57)⟩,⟨⟨Z628,Z4135,Z628,Z628⟩,(R Z1391 u92 92),Z2325,Z3317⟩,⟨Z794,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2465,Z3689⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3979,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1054,Z1905,(R u101 Z2745 101)⟩,⟨⟨(R u74 Z487 74),Z4071,(R u74 Z487 74),(R u74 Z487 74)⟩,(R u120 Z1224 120),(R u74 Z2156 74),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u74 Z685 74),Z4161,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1553,Z2365,Z3375⟩,⟨(R u1 Z823 1),Z1724,(R u121 Z2519 121),Z3757⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
