import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (lf 286739) (lf 1387137825643986964) (lf 1657386792662171696) (lf 136349643374616)) (node (lf 5435957257) (lf 7315529805) (lf 3227907) (lf 14227767363)) (node (lf 972865490711134344) (lf 1117015867454570648) (lf 3547567) (lf 136355548954736)) (node (lf 125905424130181) (lf 130307497435301) (lf 3539321) (lf 125905424130181))) (node (node (lf 10000343173) (lf 401441) (lf 1007667) (lf 136350717116456)) (node (lf 10403094675) (lf 1712335) (lf 3260687) (lf 1695816)) (node (lf 1279072873453092876) (lf 68725987057749) (lf 3391829) (lf 1279072873453092876)) (node (lf 1333091880732508196) (lf 136904835915945) (lf 10201653272) (lf 1333091880732508196))) (node (node (lf 22541666164741) (lf 97926681079912863791333380) (lf 3080313) (lf 138550545711156)) (node (lf 5704687637) (lf 5839167571) (lf 3244315) (lf 15436734566)) (node (lf 123705863954585) (lf 1008927827197329612) (lf 3440993) (lf 123705863954585)) (node (lf 128655344124075) (lf 7584194667) (lf 1695879) (lf 128655344124075))) (node (node (lf 630797) (lf 1477224663142154248) (lf 140754468831420) (lf 1597626)) (node (lf 100615582834835) (lf 990910679573102740) (lf 3440941) (lf 126458199326806)) (node (lf 3557072931) (lf 9445746397716005191840) (lf 3539303) (lf 3557072931)) (node (lf 401425) (lf 132507057823949) (lf 16912539772) (lf 401425)))) (node (node (node (lf 1204359) (lf 12617949332) (lf 141303419347121) (lf 12483625000)) (node (lf 82209907429036952849055752) (lf 7315628109) (lf 3350935) (lf 15033172035)) (node (lf 102815008776339) (lf 6107586587) (lf 3375433) (lf 102815008776339)) (node (lf 1368103) (lf 129757741613220) (lf 3391869) (lf 1368103))) (node (node (lf 13221798021) (lf 581699) (lf 1666398938913718322) (lf 12080144436)) (node (lf 29138736029715) (lf 1712209) (lf 3490065) (lf 15301640264)) (node (lf 14966595743) (lf 8389402717) (lf 3539285) (lf 14966595743)) (node (lf 92919941079177) (lf 136905372803241) (lf 12080701492) (lf 92919941079177))) (node (node (lf 40133852274697) (lf 125908377182341) (lf 8389615707) (lf 1491016)) (node (lf 117110136283283) (lf 5839151123) (lf 3522845) (lf 16644694136)) (node (lf 2617548835) (lf 6510338135) (lf 3539297) (lf 2617548835)) (node (lf 1351106279309082636) (lf 68727060930661) (lf 14362402902) (lf 1351106279309082636))) (node (node (lf 1187975) (lf 1695949) (lf 1007727) (lf 14228602964)) (node (lf 1253401) (lf 1540278906820018198) (lf 3391797) (lf 125359358771296)) (node (lf 6778331173) (lf 6913040483) (lf 3441009) (lf 6778331173)) (node (lf 7583703081) (lf 1135037413930598604) (lf 12483493912) (lf 7583703081)))) (node (node (node (lf 873787397950718084) (lf 12282290327) (lf 9445818464107210014928) (lf 11274936360)) (node (lf 14027202705) (lf 15906480325) (lf 3514795) (lf 15435874371)) (node (lf 119859250970779) (lf 14967070875) (lf 3490121) (lf 119859250970779)) (node (lf 100616656707747) (lf 1612349146651181094) (lf 3506557) (lf 100616656707747))) (node (node (lf 188423) (lf 1630403) (lf 1892567) (lf 13893009460)) (node (lf 46732801122323) (lf 53331750363153) (lf 3277079) (lf 16912449608)) (node (lf 270361) (lf 8389369933) (lf 3473751) (lf 270361)) (node (lf 1044931881915957412) (lf 1925227) (lf 1523847) (lf 1044931881915957412))) (node (node (lf 79791760533807327459983364) (lf 98531217785703672605851654) (lf 1711436586065690716) (lf 14362787926)) (node (lf 117110136283269) (lf 1531270608053633044) (lf 3309863) (lf 123159530176596)) (node (lf 11208532131) (lf 1843297) (lf 3457381) (lf 11208532131)) (node (lf 11879702699) (lf 7584194637) (lf 15301927012) (lf 11879702699))) (node (node (lf 1433759) (lf 1794255) (lf 141304224751841) (lf 15436562534)) (node (lf 88520954929301) (lf 119311441764505) (lf 3522869) (lf 138553498501216)) (node (lf 6778429477) (lf 6913024035) (lf 3359091) (lf 6778429477)) (node (lf 97318457376912) (lf 7584211047) (lf 10201194520) (lf 97318457376912)))) (node (node (node (lf 2483134469) (lf 12550750362) (lf 9445818464106941382832) (lf 123156577386536)) (node (lf 3422724115) (lf 663631) (lf 3326217) (lf 16643981379)) (node (lf 6241296397) (lf 6510321755) (lf 3178833) (lf 6241296397)) (node (lf 6715398561535624495238) (lf 1071984270166769830) (lf 3441023) (lf 6715398561535624495238))) (node (node (lf 1237127) (lf 46734143692805) (lf 3080313) (lf 125356405981236)) (node (lf 29138736029701) (lf 101553901350691461298487312) (lf 3424537) (lf 15033172047)) (node (lf 794657) (lf 123709890928845) (lf 3277151) (lf 794657)) (node (lf 1400875) (lf 16040943787) (lf 589831) (lf 1400875))) (node (node (lf 684626317392527492) (lf 44535120453641) (lf 208915598770268) (lf 16107618416)) (node (lf 1252013892092182534) (lf 120960776315076) (lf 3522857) (lf 136353669906516)) (node (lf 1351717) (lf 1585320401323032608) (lf 3408231) (lf 1351717)) (node (lf 16040452267) (lf 132507057873125) (lf 16107233392) (lf 16040452267))) (node (node (lf 1187857) (lf 1925339) (lf 141304157634784) (lf 589891)) (node (lf 119307817394313) (lf 123709622493337) (lf 3440961) (lf 138553766936676)) (node (lf 125905424130211) (lf 1603336999258325028) (lf 3424633) (lf 125905424130211)) (node (lf 1482805) (lf 1080995317913600174) (lf 123155503644696) (lf 1482805))))) (node (node (node (node (lf 9518817198302440767492) (lf 169328347742228) (lf 1657386792661942320) (lf 138548666662936)) (node (lf 3288604689) (lf 6241755205) (lf 3252619) (lf 14228676692)) (node (lf 972865490711117960) (lf 1794139) (lf 3178821) (lf 138554572243056)) (node (lf 125906229436549) (lf 129757943210180) (lf 3187075) (lf 125906229436549))) (node (node (lf 10000375941) (lf 21475229728) (lf 811091) (lf 138549740404776)) (node (lf 10403111059) (lf 1695943) (lf 3293455) (lf 14227767368)) (node (lf 1279072873855746060) (lf 6510321749) (lf 3424597) (lf 1279072873855746060)) (node (lf 1333091880732508168) (lf 136905372803301) (lf 11274616839) (lf 1333091880732508168))) (node (node (lf 40133852209157) (lf 97926681115943859833552900) (lf 140754200363224) (lf 1523894)) (node (lf 83418980840614172431630340) (lf 6107603027) (lf 3277083) (lf 16107044943)) (node (lf 123705863905425) (lf 1826911) (lf 3473761) (lf 123705863905425)) (node (lf 3288637453) (lf 68726792478821) (lf 14227767303) (lf 3288637453))) (node (node (lf 13691388045) (lf 1477224663142137864) (lf 140754468700348) (lf 1523784)) (node (lf 100615985504407) (lf 1761367) (lf 3457325) (lf 131955757547606)) (node (lf 6778298403) (lf 9445746397716005126304) (lf 3285391) (lf 6778298403)) (node (lf 925745) (lf 139104396091597) (lf 92369177608216) (lf 925745)))) (node (node (node (lf 1335443) (lf 12148048020) (lf 132507057660081) (lf 11274838056)) (node (lf 10805715081) (lf 14027432133) (lf 3416479) (lf 15033983072)) (node (lf 120407194820755) (lf 104576584825608357357961242) (lf 3408201) (lf 120407194820755)) (node (lf 56627600613411) (lf 1062977070777794724) (lf 3416479) (lf 56627600613411))) (node (node (lf 7231862348606289805445) (lf 680003) (lf 2040039) (lf 13087703092)) (node (lf 46730922074131) (lf 53331750395977) (lf 3326229) (lf 15435874376)) (node (lf 10671579287) (lf 68725718556749) (lf 3359063) (lf 10671579287)) (node (lf 128104447402149) (lf 1117024664621465828) (lf 1490951) (lf 128104447402149))) (node (node (lf 40134926016521) (lf 954875284410613892) (lf 1007723) (lf 1491023)) (node (lf 99516071190661) (lf 1744981) (lf 3211559) (lf 16912449615)) (node (lf 3422855203) (lf 6376087639) (lf 3375461) (lf 3422855203)) (node (lf 1351139265060618276) (lf 7584194661) (lf 15033171975) (lf 1351139265060618276))) (node (node (lf 1433745) (lf 1679555) (lf 909407) (lf 14362820694)) (node (lf 1261025489527685140) (lf 1540282755446259734) (lf 3424565) (lf 126458870415456)) (node (lf 29139809902597) (lf 7181475939) (lf 3457393) (lf 29139809902597)) (node (lf 7583703057) (lf 1957999) (lf 10201096216) (lf 7583703057)))) (node (node (node (lf 1089541) (lf 12282282134) (lf 9445818464107210014896) (lf 13892911144)) (node (lf 7674638256168252833928) (lf 15906611405) (lf 3547567) (lf 15436636262)) (node (lf 2214764557) (lf 122060556427418) (lf 3195211) (lf 2214764557)) (node (lf 127004935774371) (lf 1612345298024710182) (lf 3539325) (lf 127004935774371))) (node (node (lf 319495) (lf 1613893) (lf 1892535) (lf 116560312827956)) (node (lf 1677893637) (lf 62127843385361) (lf 3326231) (lf 14227767375)) (node (lf 6509830169) (lf 123709890978005) (lf 3490135) (lf 6509830169)) (node (lf 1044928033423917192) (lf 7315742819) (lf 1597447) (lf 1044928033423917192))) (node (node (lf 79791760605864921497911300) (lf 963883583311200390) (lf 208915598884972) (lf 15033876576)) (node (lf 954846693886673028) (lf 1531274456545656852) (lf 3326247) (lf 125358553464916)) (node (lf 11476967587) (lf 1585320401457348688) (lf 3506533) (lf 11476967587)) (node (lf 11879702695) (lf 8389501029) (lf 15435874311) (lf 11879702695))) (node (node (lf 1695903) (lf 1925327) (lf 141304224686305) (lf 16107651184)) (node (lf 84122774184073) (lf 123709622509721) (lf 3350935) (lf 126459138850916)) (node (lf 6778298373) (lf 1876069) (lf 3252619) (lf 6778298373)) (node (lf 131953275027600) (lf 7449960551) (lf 13892780056) (lf 131953275027600)))) (node (node (node (lf 4630618117) (lf 139100906021045) (lf 9445818463007429755056) (lf 125355600674856)) (node (lf 1812127763) (lf 647239) (lf 3162383) (lf 16644595832)) (node (lf 1279039888104259596) (lf 68725718605909) (lf 3244369) (lf 1279039888104259596)) (node (lf 8486285992611741450374) (lf 132506789404901) (lf 3506559) (lf 8486285992611741450374))) (node (node (lf 1368199) (lf 55530236715013) (lf 3080313) (lf 126455917625396)) (node (lf 46732801155093) (lf 132506252353741) (lf 3490073) (lf 15034081376)) (node (lf 2214797329) (lf 139103322218709) (lf 3318163) (lf 2214797329)) (node (lf 163834346430498) (lf 130857723322538) (lf 1105992) (lf 163834346430498))) (node (node (lf 756683911430455428) (lf 44535120437257) (lf 141304224653501) (lf 16644489336)) (node (lf 10256777027746147745798) (lf 120960776315028) (lf 3195179) (lf 138552693194836)) (node (lf 2751766563) (lf 141302345474257) (lf 3424615) (lf 2751766563)) (node (lf 1450033) (lf 139104396091627) (lf 16643981319) (lf 1450033))) (node (node (lf 3288473613) (lf 1053962173398220994) (lf 141303889133792) (lf 1597512)) (node (lf 720660063086346376) (lf 136903762026649) (lf 3473729) (lf 131956831289446)) (node (lf 125906229436579) (lf 13134568224772871192612) (lf 3449251) (lf 125906229436579)) (node (lf 169328347856932) (lf 1076488969238724782) (lf 125354526933016) (lf 169328347856932))))) (node (node (node (node (lf 1204357) (lf 103915996881045) (lf 1657386792527724592) (lf 98967321215016)) (node (lf 5436088337) (lf 7315497029) (lf 3293443) (lf 14362001475)) (node (lf 1269787) (lf 6376104027) (lf 3227973) (lf 138555109113976)) (node (lf 810740302977712260) (lf 129757943210148) (lf 3219847) (lf 810740302977712260))) (node (node (lf 11074183301) (lf 1597507) (lf 811059) (lf 12215287860)) (node (lf 84672462880915) (lf 1827023) (lf 3326223) (lf 14362001480)) (node (lf 10805829787) (lf 68725987057741) (lf 3473749) (lf 10805829787)) (node (lf 1333091880732491784) (lf 132506789388457) (lf 11275395112) (lf 1333091880732491784))) (node (node (lf 40134925950981) (lf 125908377247941) (lf 1024123) (lf 1491011)) (node (lf 99516071190675) (lf 5704933395) (lf 3391773) (lf 16107823216)) (node (lf 123156108132496) (lf 53332690034775) (lf 3490145) (lf 123156108132496)) (node (lf 7315267621) (lf 7315742821) (lf 14228185172) (lf 7315267621))) (node (node (lf 13691363460) (lf 876621) (lf 139104060407996) (lf 1523791)) (node (lf 118209782161559) (lf 1540282755446358086) (lf 3522861) (lf 136353804124246)) (node (lf 55528894275619) (lf 9445746397715736690848) (lf 3375473) (lf 55528894275619)) (node (lf 7583703057) (lf 139104127590605) (lf 98966247473176) (lf 7583703057)))) (node (node (node (lf 1597587) (lf 103366241058964) (lf 141303419314385) (lf 13087604776)) (node (lf 11879456905) (lf 14832771277) (lf 3449251) (lf 15301640259)) (node (lf 120409073868947) (lf 14967087323) (lf 3424585) (lf 120409073868947)) (node (lf 1324080283297005574) (lf 1892455) (lf 3441021) (lf 1324080283297005574))) (node (node (lf 1105927) (lf 811075) (lf 2040023) (lf 12080185396)) (node (lf 3556941843) (lf 62127843418185) (lf 3211543) (lf 16107044936)) (node (lf 14966579355) (lf 6241820749) (lf 3408215) (lf 14966579355)) (node (lf 128104447402121) (lf 1080992019110461608) (lf 1491079) (lf 128104447402121))) (node (node (lf 40134926082057) (lf 1026932878448541828) (lf 1007707) (lf 1695926)) (node (lf 117108257235077) (lf 1531274456545771588) (lf 3227943) (lf 16913129596)) (node (lf 2886000675) (lf 12913153249393756520526) (lf 3391845) (lf 2886000675)) (node (lf 1351139265060618252) (lf 68727060930637) (lf 15033491552) (lf 1351139265060618252))) (node (node (lf 1695889) (lf 1794253) (lf 210014909087838) (lf 15033909344)) (node (lf 1261025489527685128) (lf 12617996332616565440534) (lf 3473717) (lf 131956428636256)) (node (lf 55528894308389) (lf 6778806307) (lf 3482023) (lf 55528894308389)) (node (lf 132503030849705) (lf 62129856929895) (lf 13087473688) (lf 132503030849705)))) (node (node (node (lf 2483101701) (lf 12617998506) (lf 8892402629997261095088) (lf 116559507521576)) (node (lf 1204243) (lf 14832738445) (lf 3178761) (lf 16107044931)) (node (lf 6241394709) (lf 1810525) (lf 3244363) (lf 6241394709)) (node (lf 100617059377319) (lf 1612349146650951718) (lf 3359103) (lf 100617059377319))) (node (node (lf 581639) (lf 55530505183301) (lf 1761463) (lf 117659824472116)) (node (lf 3556974613) (lf 101553310987325458780586000) (lf 3375385) (lf 14228774996)) (node (lf 270353) (lf 139103322218715) (lf 3539287) (lf 270353)) (node (lf 1044931881915957384) (lf 16040960235) (lf 1105987) (lf 1044931881915957384))) (node (node (lf 92919001325701) (lf 44535120453701) (lf 208915598884956) (lf 15302312036)) (node (lf 1237015) (lf 121510599237829) (lf 3424553) (lf 126458065109076)) (node (lf 11476983971) (lf 1585320401457348640) (lf 3539301) (lf 11476983971)) (node (lf 16040468655) (lf 7315693645) (lf 15436144742) (lf 16040468655))) (node (node (lf 1695919) (lf 1794243) (lf 141303956250849) (lf 16644522104)) (node (lf 119307280507029) (lf 136903762043033) (lf 3375425) (lf 131956697071716)) (node (lf 55528894275589) (lf 1603340847750594628) (lf 3375481) (lf 55528894275589)) (node (lf 3557187619) (lf 132507192090855) (lf 116558433779736) (lf 3557187619)))) (node (node (node (lf 4630683653) (lf 12685099188) (lf 1007715) (lf 126455112319016)) (node (lf 3422740499) (lf 778319) (lf 3211535) (lf 16912449603)) (node (lf 1279072873855795220) (lf 6241869909) (lf 3342673) (lf 1279072873855795220)) (node (lf 1384489) (lf 128108608659625) (lf 3539327) (lf 1384489))) (node (node (lf 1630343) (lf 55531042021381) (lf 3080313) (lf 131953475846196)) (node (lf 3556941829) (lf 132506252353681) (lf 3522841) (lf 15302516836)) (node (lf 6509830169) (lf 139103322218701) (lf 3375457) (lf 6509830169)) (node (lf 102816082649251) (lf 1941613) (lf 1695751) (lf 102816082649251))) (node (node (lf 139277) (lf 1477224663142154308) (lf 141304224522429) (lf 16912924796)) (node (lf 1252047976952643590) (lf 118761551593620) (lf 3375405) (lf 123159664394326)) (node (lf 29139809902627) (lf 9445746397716005191888) (lf 3457383) (lf 29139809902627)) (node (lf 401449) (lf 139104127639781) (lf 16644104312) (lf 401449))) (node (node (lf 2214731785) (lf 5436448837) (lf 3162371) (lf 1695811)) (node (lf 972865490711134356) (lf 136904298930329) (lf 3506497) (lf 136354877866086)) (node (lf 99517145063557) (lf 1603340847750348836) (lf 3473785) (lf 99517145063557)) (node (lf 169328347856916) (lf 1974385) (lf 126454038577176) (lf 169328347856916))))) (node (node (node (node (lf 1597573) (lf 12617949348) (lf 141303419347153) (lf 12215189544)) (node (lf 5436219409) (lf 5167947789) (lf 3326211) (lf 14362894422)) (node (lf 155037179535378) (lf 6241869907) (lf 3227975) (lf 155037179535378)) (node (lf 1026913085091496068) (lf 127558718357668) (lf 3375485) (lf 1026913085091496068))) (node (node (lf 13221666949) (lf 565315) (lf 679987) (lf 12483723316)) (node (lf 1220629) (lf 1958095) (lf 3457297) (lf 15033172040)) (node (lf 10805829783) (lf 6510321741) (lf 3490133) (lf 10805829783)) (node (lf 97318121824421) (lf 136904835899561) (lf 12080021511) (lf 97318121824421))) (node (node (lf 22541666230281) (lf 117111747289221) (lf 8389615723) (lf 1597622)) (node (lf 117108257235091) (lf 6107619411) (lf 3440925) (lf 16643981391)) (node (lf 1335331) (lf 6510338139) (lf 3514795) (lf 1335331)) (node (lf 7315267597) (lf 8389501035) (lf 14362001415) (lf 7315267597))) (node (node (lf 148439304372230) (lf 12175328519692063703106) (lf 8255299679) (lf 1695930)) (node (lf 7895918115861830975622) (lf 1540282755446358038) (lf 3375413) (lf 138552827412566)) (node (lf 3557105701) (lf 9445746396616225063072) (lf 3408241) (lf 3557105701)) (node (lf 3288670225) (lf 1080994218402152652) (lf 12215058456) (lf 3288670225)))) (node (node (node (lf 1597603) (lf 103366241058964) (lf 141303419314353) (lf 11274879016)) (node (lf 14027071633) (lf 14832738501) (lf 3482023) (lf 15302418532)) (node (lf 119857371898002) (lf 14832853147) (lf 3457353) (lf 119857371898002)) (node (lf 1324114368157466630) (lf 1612349146651181126) (lf 3473789) (lf 1324114368157466630))) (node (node (lf 73735) (lf 1614019) (lf 2039991) (lf 12080242740)) (node (lf 5704425491) (lf 62128917192777) (lf 3227927) (lf 16643981384)) (node (lf 1318945) (lf 8389369941) (lf 3424599) (lf 1318945)) (node (lf 792726454291169416) (lf 1117024664621465768) (lf 1523719) (lf 792726454291169416))) (node (node (lf 79790579942186610048679940) (lf 56630687899719) (lf 2072701) (lf 14228570196)) (node (lf 117110136316053) (lf 1531274456545771540) (lf 3260711) (lf 117661971955796)) (node (lf 3422871587) (lf 1004422578034032798) (lf 3424613) (lf 3422871587)) (node (lf 1351139265060569100) (lf 8389533805) (lf 15301640199) (lf 1351139265060569100))) (node (node (lf 1302663) (lf 1925325) (lf 141304224751857) (lf 15302344804)) (node (lf 1261025489527668744) (lf 123709622509781) (lf 3506485) (lf 136354475212896)) (node (lf 3557072901) (lf 7181492323) (lf 3539313) (lf 3557072901)) (node (lf 132503030800529) (lf 7584211051) (lf 10201137176) (lf 132503030800529)))) (node (node (node (lf 4630585349) (lf 12617998490) (lf 9445818464107209818288) (lf 117659019165736)) (node (lf 1543675923) (lf 1695823) (lf 3227913) (lf 16107724912)) (node (lf 6241394701) (lf 68725987057755) (lf 3342667) (lf 6241394701)) (node (lf 127005875314855) (lf 13208364209366475784230) (lf 3383707) (lf 127005875314855))) (node (node (lf 1122439) (lf 55531042054213) (lf 2039929) (lf 123157382692916)) (node (lf 5704458261) (lf 101553901283135817486237712) (lf 3408153) (lf 14362992726)) (node (lf 6509830161) (lf 139103053766869) (lf 3440987) (lf 6509830161)) (node (lf 1044931881915941000) (lf 15906726059) (lf 1597575) (lf 1044931881915941000))) (node (node (lf 92919001391241) (lf 40136939708425) (lf 1711436586065690716) (lf 15436529766)) (node (lf 47830433718291) (lf 119311307415701) (lf 3457321) (lf 131955623329876)) (node (lf 93469629776035) (lf 1585320401457250336) (lf 3359079) (lf 93469629776035)) (node (lf 11745452199) (lf 8389501005) (lf 16107044871) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 1925315) (lf 141304157634800) (lf 16912957564)) (node (lf 119307280507017) (lf 136904298930389) (lf 3408193) (lf 136354743648356)) (node (lf 99517145063587) (lf 1603340847750594596) (lf 3408249) (lf 99517145063587)) (node (lf 3557187603) (lf 132507192090799) (lf 117657945423896) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 16912982196) (lf 1007699) (lf 131952670539816)) (node (lf 5570224147) (lf 909391) (lf 3244303) (lf 16913031292)) (node (lf 1279072873855795212) (lf 8389369947) (lf 3375445) (lf 1279072873855795212)) (node (lf 10920688686960707141640) (lf 132506789404841) (lf 10200743943) (lf 10920688686960707141640))) (node (node (lf 1122313) (lf 97926090784102505085681668) (lf 3080313) (lf 136351522422836)) (node (lf 5704425477) (lf 1008921229322190992) (lf 3195163) (lf 15435874383)) (node (lf 6509830161) (lf 139103053717709) (lf 3408225) (lf 6509830161)) (node (lf 128654538793122) (lf 68727060930667) (lf 1105999) (lf 128654538793122))) (node (node (lf 5167521805) (lf 1477220814650114056) (lf 140754468831452) (lf 1523779)) (node (lf 87421443301523) (lf 120960574849172) (lf 3391789) (lf 125358687682646)) (node (lf 55528088969251) (lf 8302034753247350751392) (lf 3506535) (lf 55528088969251)) (node (lf 7583703081) (lf 139104396091621) (lf 16912449543) (lf 7583703081))) (node (node (lf 3288473609) (lf 6241787981) (lf 3195139) (lf 1597519)) (node (lf 972861642219094152) (lf 1117015867454570708) (lf 3522881) (lf 138553901154406)) (node (lf 125906229469349) (lf 130307766132901) (lf 3506553) (lf 125906229469349)) (node (lf 1387137825643986964) (lf 1657386792662171728) (lf 131951596797976) (lf 1387137825643986964))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x422a3c693002114ee34780108a6f183400845338cf60042289c67f002113ce2d9801084eb09d40084225844a0042135c26b002108be1178010890f13cc24344d389e6134a259c4f3096512ae27984aa893313cc24c40678a76019a001c53b000513362b984cc895f15cc25745078ae6141a280c5850a2511fe2c2847e8937160c24d44d98a021362272c50109c914362bd850c893f151c24f45118a8e14ca287c5470a2102262b68088895315b42b544a78ada1572251c56d0a1d0c2e29b830a8113129c044449f89520222033c4a300cd126e24d8066890b127c0334003890a000a243c48700050fe611687ec869b00bc39c418f8066063a0c6c0330319036601880d8856f0a6415b4241844e090215cc29d0699090e1138242847f089c11f4053805e014a028c02f00a1013e017804e84a300d412842b585320ad2125c2990571037601880dc81b700c406d405b845e092a01bc03700b5016601b8058857f0a8415f40e78072039a0cdc03b0335066601d8198849b08bc126434f854e0fe2129c2a5069d08c6118825287f70a9c1fd41d983b2200a409c2a50542204a40ac3f106d20e42250c4a100cd201e197880688ff11fc001481386be1aea2cbc3eb072115e6212837688a3111438b8450885310940ff42958b2e10a2011c0570af2040c14a802300c91e963d281fc8a4f149c10147838f061152408c01309011f6e3ed8102901f0d2c3b4480d86a6095417248078182201a2b1c44508a912862b184a08ee30b043b8843c8b170b0416744eb888a13aa2bcc0570125106615382a1083114862bc85770af6162c2c6852108aa107c166480b85820ba2404c3d3079e1bd2403c4eb03f91ffe21e87150ffd201622287b18e2e1152275c4eb0f621152401c3b9037d20060c083848fff1e8438847fd858e0d14172447d8b0611f400145058ae614123fdc5790af615a224bc573092d1dc63b882cc8ff30f8c22f473f83fa1cfc167476f87521dba3fbc43d0aee162c29080c10f4a1c4228bc32908a9099e28b82668feb03b43e482228fe703bc3a1c74303f90c4e19b83128fe30abc246c441091a15e222bc421084a115c25e83768fdf0b0411b82d10a4a0dd23f6c36f06e21c7a3eec2370fb91e9621382ce8f071e941674551849e0e4a25ec7830aa112e62bd84b88927124c25e47eb83c61e1224ec49d00cd1fa63a180ee8fcf078c3f147e5849e0da41c747c583ba1e123afc7c5087d135e3af84d6891f123c26b47e382721e123f0c2c1087e1dc416747298e52069226ac57b09a91f7e1cd83848e531ca426a45158a2a099a3eec36906e91f6e01f81a48fb304f407547d586461f523ebc2370e651f5611b82d2826704cc3e9c04d01dd1f461ce83848f9f02ec16847118e2211023e6c44101d61f2e2bf84bb8a8e12ea3e4c72909711ef61ce87bc8ae305042b847118e2207f23e3c377083a114a3e2c71103f51f0e05d82028a57165c29547c181420c3c08747bf830209241c347bd82f20e123ddc1ed00ed1ee61ec83828f6f033416e47b586d20dda3d9c44508a51ec62bd858c8f5f0b0417347ad84be020412e47ab817607f421382d08f5318fc0b686f68f4f1b5c23986d08f4b1634291c57b0a451e8e1f9846c8f43108422a479f87e20ffa289c51304cd1e760bf820a891312cc13384890a2d1e6e0ca82128f1f1e3c08d4565836a05440db45578aca155a3ccc73f05a11e5e0bc81b2898b162c262479587be0e123c9c3bd062a117a3c8c291051e117a386c48b040513a617e870c8917122c274478f8e62088a3c6c3f107211d7e247857c8917122c3af478b888a0f4c22947898efe1e1e2a6843a8f0b13fc1114713839e1c4c22947838ada163a3c0c191035d1dfe1b483788e4f1c9c1bc45258aa215b4292477d8322084a264c49309911c4e2c784e38ada138a2a6c7130a991dee2b387798b1615323bbc177040d12361ac848d0a811cce16082d089ff13fc399843a8eeb0c8c16944bf8b0a12fa26fc58b09bd1dce062820889b7161426d47718e4215da398c73109891dbe23784428d071a0c008470d88e2110a330c67b0b761c32270c4e10a9f15ec2a745b18cc216c4008476d8c1e1aa41d286ac899f158c267476b874e110a096c12d021d15962cb85648ed3019c133849d0b0a144a3b3c72304451d9611982dc8ec70bdc19d82da8a8b151c2a2476186aa16262c4858b0a7d1d7e27b82228ebb1cb42b3475b819208223acc1e30445156e2bd855a8eaf0c8c3aac13906a916562cb85948ea715ec2bc47518e5615d23a7c34906a91d362bc848d09f21d2e0ee87498262088a3a3c34308d91d162cc852f8af614ba278c49309e11d0e274858b096d1d061de84528e7f1244277473d818e0b6a39dc32f08a915c60a18076885315c4214473980ce014c24d858309291296033848909491cde0b381fa8e6b05c40fd473389261602293c71b0b19124624885268e63162c27b472f89ee1cb62c585888e57165c2ab47298af613e2241c00300ce11fc2c2849c8903000c24184808e4f13b4392c56d0aa11c8e24984fe8e43162c290471f8006099c24085730a291c7619d845e8e371234275471988a61c5e21d87158b121c4e2c585768e2315dc387c58b09d11c360bb817d00211c2e331866f0cd208dc166470982a606fc13bc27700211c1e18c834506a9) (ReplayFast.packedGroup 6 0x1dae0b883cb0f690b5e1f8855e85230e9c3b5817f0f3a242c1c3838505ae0a42485c027070d24261198386920f029c43548278562209a482c2b106ad240e1b485509203111423648ff8e421f5247ec72d062a116247dc2dd05b60a3c12645578aae100247cc1610901039e1e787b28147028c07348f7830206da435c139064621aa47ac3c90eb923ce05b889c91e3086c45748ed8436085a28bc72d0a2d22761978782869b0f2444e88ec847b08f41a648ef85b60b64064822e91db0f243da486b90d60d52475c21b0ce904ae21a83490dc9039e09580e691d306f40ab402181fa008408042ed8a560d2c06c82ec91cf002c0028184811b06c404681b28463030405a85f4807b00f411848e586921a2e09c844506521d822afc24f0692157c20e84230d15238e36483dd07ca1742470c6c907c60f6c2e848df82f6081a46ec1670c0d236e168842306e91536212854d087d236618c834706a90db61b5836c91670c7c459442985b20b6c11980a708520de2281c47d0a0608fa46bc7150f6523563d081fa8a9b15341bb48d386461fda093c103024e03fa393c2db05b2029c1198727040523461ac88cf810e1212466c4cd0909232e05681fc919307ec463c42506f123160b2848091870e6c1c148c180fe0204202484190820b9245fc751072922f60a481fa907b111c41e48bb87ae1da245cc3f30ed122de12782ea914b07f44528454916b04f41908354915311243fe88a908a922ce2248454916311542298289062e1452457c42f0c8522b60f38884915711d41d1844291531cb42964345868a1da2453c0b502621fa63f48202914b029c18a82da9147080c0fd80b90b65228624e848508fe16cc05481fc913f15e40fd439783120e5a44ec54f0b1a1eca44dc4f102e21f0a44cc0a70405218e163834b07e2218a44bc23305bd0efe1df88968b6f16dc3b48897888e114a1f7c3ef0ed11d863b084548b13162422a4895804200940d9479f855e1e7a449c189072921ae435853e912312f43ee4097812e0362447c24f04c1223625780d88fcb0fc43f2488b87e21d7242fc85f05d5222615783568ecf1d9c2a4486f90de0e0a443c0cf05b5220e0f582228897112c4414885827e088a441c44d0ed12206211838e90ff0cdc16d487d889a11b243dc72b071d21e61d18383051621de20d841103aa0fea43ac1dd044521ce0b687b490e30e0c1c2879110df00a402d486d87961002435c721059d21a609e82228abf0e3c2af855b0a221664172841f10a507fe11b81fe8a4b149416641ff817607fa433c12904a5219614a84e68e170b04165870a90b31a7c42c840090c7093c345486188d60d5a42fc5110abd2176251854290b7216411147298e52088a1c0c2df070211923cac3a50f29216625484fa8b7f02e43868223002a16fa3ddc1d702aa06fa3d5c1ef0f75096627a84f909f61cac25c84a9071e03bc12c84028f331c3c39087aa8e8b213425c84f90d3d07fe0b68745084a108c3cc81fe8e8b05b43a248578e461a7a059c0270499010602080b301dd215616382c90e3d214606b84828ebb1ecc3ae84008b1f21441e987250b1e114a429c34908d90ffe229875d07fd21461e9869a909f0dd421182cc909b02dc3e9484b88aa163429182cc90930c843d84847858a0b42422c2a906cd210e15a84029083108c1c9436d8a2a0db4240483f865e201241ec3c708a520ee0f3813b8276088a41cc299053a0d4a0afc36d02bd20de09887ea906b04ec2424833834a05240d148318d9a003c003800d0b05169635a85a4905f0f7c22f45ed8bda20b61ef83e50d8a003c003800d002117b637a86bd07c6003c00385ec905704f43c2415f82be0dda3a6c74d087520a60988784904f04dc1ac4825806200bc076482384fe09f4169482185320a741ab4283859e0a0c168481b803e11fc26542b990360ae240fc22b044e0b4240ec047027603ba40dc2c3060a0b3a40cc34901b9205e14f829d08d9200e115822d05291fb63098007001e003429947d382621f4a0c7c4cd031d1f261a1877b87e211b22d2c0070b491d26026816903ba069424784fb0e911d161bc85550aa613c424881ff084e1f3a39cc1670e191a7e0f487488d3705a41bb46978c9a003c003800d0ad91a4e3bd84008d1f02dc3ec468b88da1d1417246878272088a341c2b1055618aa33fc32302720d6233dc4850a0e0942323c369072516c600385b08ba3001c2e8462b868e1da2306c04d034917b600685368bc30b1416745d9817607f22d8c00f001a16c22d2c00f0b491746007800d0ae517260f184048b8b10ac21686e08b830e1c1c282918522016a2dfc7c901dd16ee308860b090516de1df87688b6b031c07080df01f61e6c02b80768b6707d40fb84808b530a4c14882de821b043410b40df81be0424052410d821a09d22d2c00d0ab9168611782de8023176400845858b9a16122c1c5e10b0515ee2d0857a8ae717742b9456d8b5a15b22b5c5a90ad515762e286828a8f17242ae453b8baa151a29bc5d10a7514ce2d285368a2716ec299427b8b8209ea279c5bf0a2500b601684f2844b16d41124231854608c2128c29b0452094213dc5b704f5003e007827a800f001c13d400d801a09ea008c6970021161634580108b071a7c008457b8bda00422b9c69b002115b632380108ad718ac008455d8d0e)) (q (ReplayFast.packedGroup 6 0x36005800c879b002c283400f8016003a1bdc00b0ae101de005807686c70dec11982e0852f02ec3ec427f85b2009c16d40b385b20b6c3c880b284e7078c24585d884d313ac0fd414b86aa09fc1ab406d846e1f3a005c76b0d92110432683cd029618c414b83630d9a01b41fe800b04e609a4333821b08ca081c0bf83e6852f052c318866706c61b3410d87c08297052c2c087230d420a5c03681e304461f8c09781310d76204c17c85f2852f0d8c366806d062a0cec35d81390fe1052e2c086b509e21c8c036867d0b7a0a5c0f180c1044607f41018135029607dc0b784828c27035410942a782fa0a9a005c00b0c251ade1f882a183c60a822c7c24f05c90d8e32683630f6616343a9843b079b10bc3644271879a0cc422c400b84e2002c1b1c3cf00d909c63b586c911ae002a0dfc90f0425002e00586cc80eb215c2c04073819e0822005c27304e209a42d88363042a085c139827100ea01cc087800b037d103e494820286c709cc13882690b621dac364806d03d219f42de8297043618c40b3843b0b021c8c278822304061cdc09a892a865704f40f4876711110c6e160834910d50a9e065820e854b0fc40ef82a082ab05540cc42a383d2059c49842a1879e1d720f8c0d505d507061b484450b1d01b63b5806c80fb05fc3ca406d80da17cc15382a103821b141b1841503b620a4364406d881e1b3415382a103821b141b184150d9201d40368941054a0be417986b703e21a8435a82a705420704362841503b619f42de8297087a20143c285770afe0cac18d872d0a1e20f4326876900fa0214151888f0d810a8e0cb82a2854b1b340ed82a1054a20143c28315025e0d7a4a0c40f054e0a840e086c506c611e42084517887a145c2bb44e182ce080a207c6c906c61b1415382a10382104423984150d76076c3f143638d92103c36684e103821b14239827104e609a421d85810e4616c438e86b506c60c54230821b0fee18c21b1c2a103820a9c362847306c6105a49ec0870ed11386364843909c216023e0c07500e609cc10a8217037e1f040a9820c910b07743f144e18d76103c36686c90d8a13843188723027209c403a827304d2088c0ee86130b62086c10a8777037d1af610d820889c31aec33e85bd052e10ec2c085770e4613c426c877909c21af40b881fb040610941bc801d0b6612140f0888489c319f42de8297074a184c35081670e6e07743e281a5027e01142d98484881f1b2427084450d8a103c30983a50d7a0f4c38c440f888a10ec2bb872d08aa103c19786b4881f10ec22285770e5a115418a86bb03ba10ec2c0872305420a94111812f06be0be441485f286c70a8415281db081e088c09783628e2b04fc25244e186a2113c0e086c505420a9c23c84170d9201d4036845b0d7a0e940f8445b8e2a10e220cc3291009070613883bd0ed61b240e0882d11ae1b320e0c76b03821af40b486c90d7a0ef44a389490d810fa63bc87dc8383184c49e876b0d9207041de827104e60fa436685ed08b619340cb84e1128e1b021f4c3bd1281072e0f0876883831b1449e876b0d9207041de827104e6072c35e85ed11ae23420e5c3bd04e609a41b983e9039618c40b889470d82065c32641cb88320e7c0e544198832069c103821b0ccd072e0e586c0927b24f44a14945877a235a49ec6c505461b040e0827104e617b40e5c1cb0ccd13860ac81711279072e10a83bd043618c40b8864d085e251c36441c18d8a09c403a82730372250c2f681c1037e1eec0a989450c260ef44a486c109c2072c439893d840e18c20e5c55509ca05a40ee81ca89c3086c318887309c224f24a4c4330c9925164a286c105470e7c15149478f0e1ed24a2c9450ed61b224a2c00b077a10ec2bb87790f6a05c4318821b042e09c4039810e92870ef4366876b1283235c364493f8ea610ea49ec1dd02ce072a3b5c42f0c991a4e0f183cb0d261daa49dc3f1127310ec37e493789da1c6c392858d0f8d24d62c684250a9e0dda23ec47d0929063e0c7848491af235c21d48f587e223d2499c63d03d21812498c0b502621c32497c4610526118a3d0c70f0e5a1e840fe492d866e0cfc34b492b890a24a605e85b2815702ac2f047158e2a1e2a493c16f0b6524960bd820c92470f641c24921876e08520b5c4a1096203720aec16b02ba1202468c3e107b220c243cc3690f0e1a6a406c2fd075116d61f088788a0f00242da410d80120432151c2a3054e0e62128c321088a11542c3859510a614ac160834905ca163429182cd0b22151440687af053e00c41aa8353010a1214283825104fa126c28c83f1056d16de0f585b685db0b1c176486390422342341c29d0d050fbe14f83ee868b0a741a2485180622142407c29d101d18ae14e862a8a07089c281444d889a218a42ac22b10a916ee2d185ba825710bc09548c387be230a416c3dd105916c633385b08ba31b242e840df818e037a33ac8af0ce9247e0aa819a861b0c341294525846e118423183bd062a14943ee4553849e0b041b4823706f2152c2a9852b0a1e1244174825f05a2035401f891d814e03fa48dc0cb02fa082a48cc0fd122f022c01b4765814e1d921d4c3a908ea110a48ac21b08c5244e11d817506f11d0e3a180ea821b002c002810c9223093c440c52b0e562204174490f886a028a486c3dd08c1016604680590365) (ReplayFast.packedGroup 6 0x1e5204ec24f012e036404e82c905ca14d429884f1094e080432381590f2a1bda189c1390692093c18982ea891305bc240405f8692093c02f83278b3614442a282eb05ca04dc4ad405f82720d24127848905d61ff4172841f0592214c06c83f3095a12c425f85010942041c193805f0296047c2648548891304e41a483138a5614f446c813702961da422583f310a5004e21980130626035407286b50692258a189c01305ea10cc21a82ff0626002607484890d6a002434586fe801300c43cd80e90252002421e85750aee15fc29585950e5a15144ac8683121e12bc24a80a70e2210842138853102e0b941f9824f11621ac224ac43d0afe15143be803b0eaa015407d812f10420d5c4678784891312543388627087a15d42bb852b0b2a1cb44ac86770f66158c2228901121e0a2418b881707e61222009c2f50866004c06a80e501c203dc35a829d06921b8431a85c7087a02b43f185750b02076c39584f108d620440f0848490231a142e3840f02b206bc0c481910722151c1b888108d6b1ad431d85d30d221afc35586e1015a10f42ba857f0a5615141738137084e1214388875f017a23e235ac43d0aea15fc29585950a8a2564341895705ce0bac20f82c7053611b409c83f30f0a0d5c0a5893c8d071a9409c8137048d1256338843d0aea14ac33188b70cd50fe6043844b0f461da2009c43300260c4e1a48347053a10d437086350b8e1a143528139087a02b42ba857f0e561514235821303120e44212836f0e221a0c05e8359064e0fe2009c2f50866004c31d85d30d221afc355843d0b0215fc2788545027204dc44484850df6103c0ac879502e21bca009c2f5086a0bfc21e85750afe14ac2a28959002604e446c882106ae052c331866b0b5e0ac445c855e802704a421e85750e5614ac3cd8009002603343be82130a26151c0c4824f1081002621e85750a5625642bf85450b2a03a40048095079a037c0978077104201e41ab814b048e255c22584a5090a1dec28e84af056e036445b4247829620842e3844b094a236423683f304cd04a62d386290c5e18b431a824f027210e42af85750afe0fcc29585450ffa04dc0a58768802703a421e85750aee15fc29585950ef2143c2a289590efa00ec3aa801300aa03ec097882106aa0d5c0a5831505be08cc12482470d6a255c24a8145025204941898785000e021c1d884a1094a099c25882c7121e0b9a24ac19d00f2126c22584950a321dec027886b056d1ad62e386a50dbe0ac405686b50efd1d562d083150ea921ae127825e86a70b2c4aa88d306a518c601d8631042520e6165843505fd1cde469863a85eb10bc39b86190b961a2435c82f50dde11042c085770e461cb44a78949018a032c07a85850cda086c1098151040d1cde41c873710720bd4435861505e2033c30b82090692182410d868b0c4521ae41c886b1026188a435c83905ea10d430b8349058221ac05382090436182241cc42f05ea20e44b088a9069222144b2c68b0e0922a641c88a905ea20e44b0843512c710643734961910a1b644a0c0cf11d60822454c6e505e21b6241cc8a9128220e4128870490730b8c074843b0aea14ac4628323107125064548591102610d437348a985ea22142c88349058223ac48382088b2310d437242f592820bd42c84783865e1e0a2c8c42f0ddd0bd64a082f5085e18fa1a9c2510c8104fe22283490ac61d844548591027e15143b482ab06a51eae47286e485eb250417a8737885e188217ac9410f56258417a82fb12be1acc2e186810e6e1a8a4b0c6c70d32176c36c86af05e21cdc37247a58e1e1c843d2495f8dca0bec367491f83ae247a4aec4190db5256e164888d911a12124acc22904561a141a482e492a3119423183df08f525064a089510866221430e86118c22182c2d1861702720d2421d857f0c1e151409b855f0e0e052c45c4957806200d417549558c6a234c367495383c2088a41cc57f0a8a20e42ba852b06921f843d78355012e04fc257848492a30bc4442860511a6185242bc5810e46215a4a7c6f1088a114c22a894d8512252e459883d10ea099c09a84a4929308244a1c21b0cd9241643a8608826f04dc48249418c6e1ae434485cb0c3224de21e858109e202b40ae892b0f0a079e0f38484925704d4242415d82ba103a056c1f7015a1c42494c0c109c1243e04b80d9013a1c4233dc29b0cf5231601880351016171a447c1f701b1103e20781fa90af07743434849910a1812403c28f100d204e2228848900f230c1ef805b00521f7a3f8c79704151f0606280cb0ae51cde1a487368ebb0d243ae4737827207740b382230e1a13dc27e80bd0e1e151439b83570b660ac424247b78c7e1b643aec2c10eb91ce60ee87388f0703042228807084e1e0a3d5c1dd02ce04e4060870c8f2f05dc0be85728ed7082c0be88fa8d831ddc10486c1040d1d9e12f87ad009d1d76060886a8d9b0cfc35dc007001e1aea364c033031d1b1612487b68d8300942b946bb801a15ea35ac8c509091a86208867d8122104a2e8c3390ba1199e0c887968c9b065c10945bd867e16f2318c19500ed17ce2b883868b7b0034003800f0b09061600381848ae30924122827b001a003c1174507926e07ea01dc0390076084a275c1890425122e0a881988907076c154841a87cf0cec059400b80161eaa003c00b000d))) (q (q (ReplayFast.packedGroup 6 0x49e37786eb0da21a9c36e86e9049e08dc21c825f094615f206fc29d0de501a600484eb00260fe401c843300d100e606780ff0416246c01c8177045e0b72061c3490f2e1b6410582c1120d01be3958595072210743bd4069802613ac00483f9086a01a437786eb0da21a9c36e84230582093c1058439019615d42c2852b0322184c1744069886a01a4037834901861bf406f86d481871254189406f8dca1b3c35286e308760abc2bf85450cfd01a621a80c30692129c03486fd0de61b541a986aa80d30a741898127007201a4037814502010c4e1a48312824f0d24127812703e2029c28f87d7027e1b62253c17f074a082c06585c0818710d41fc83270186082c36f80cb074a170224ac34905ae04fc38040c38dc20da406143f9818a038407f4353846e10e42ba85770a561c843d7873301aa2472189c6af0d46037e06f8756824f049c07f800b01aa03843838189035e05642a9849481871b9436786a5046e10e42bb87210ef20de40ac80c30fa90a7637b86df0eaa1aa2004c42f08660022108c1710405002600486eb0dde10d436e86a7013b04fc127843b0aea027406a846b110102762ba872b0539002604e80090e0a10d43d540098866027427584350422258c1a4800901aa1ad2108c3530c66234c4ae413f849e1cda06fc13f0871027621984eb086a037c31f86fd0dca04ac3db809d0d5d04a61f88692813b176c34c86c70626027433a40df81be10d41088129069210f42ba85810afe14ac278854512b2255c1fc86bf02720d5c3c28087085312140b8840e87f30d2421e85750a56255c1fc81f08423129c06f843509d6004c31a86e1027210ec2c08723044615fc2a285770ef213c42ba85950e560da434283730d0602b423583910312084c070821100aa03cc47d421186d20e440c481db0b8e06bc408815910c60c5421440df886a13ac00982110dfa1bdc372812b0f6e1b1435785dd0bb61a6436382d706261c0433a80d5074a0f7c3ca838302f208bc06383cd01be03fc02b8144842313ac00984a7086a08440948634842310d4074843b0afe151410885d30d7e1b843558349026e1ad4056888c842310d421d85750a5625642bf854504220d244ab8530842310d436f86c50fc619ac0ed803b0c4e015c3f880e101c608442a3807702f223a23f8c77d0c62037c2a346278d8a10d431380e10422151c0bc81ae8c4f03fc3be80c70a8d129e21a84a70692189c35a8031087615d42bf852b0a8a256429843f985360fe23aac24f06921cde39b843882530d2431f81290c75027606a809c8e6f07c42ba44eb885e13aa164c5a90b26158a0f8c52b03e20b22383c903049e217a2e6c40f090913ae27585cd08661baa2e6c4eb0b9a1a2e21986fc8c4f1cdc36a46118b0210ea2e6c88509d610cc30e44eb89d619b427586ef0c22029c30c85cd0c6e033c36886270fc20c5419786f10436254423286e9077a21e2313c4350db9184633686190b961a2435c85cd0c6e1af43788445087616042bb87230e5a1c644a685628b9b172c34486b9126d16a639184f10b37079c0aec15d03ee232a0f3c92b03ce088a29ec14b0e0e1da2275c43509d610d444286108a6304e441083f88a5f086c103409586920252275c0e909d61b92288c2850a0513ae2ed86990d8e017c35743f982720d2421e87850aea15fc2ca854506ae052c38383f88957021c1ab44a792aa1b9217fc2a906b1004e217801285eb0e3c201841d06de0acc15680e5901e1dea009c2f50026039417f80e101ea108c10542ff81ca004c21982ff05e9108e0bb817d0b090bfe37786eb0d4e10d436e82ff049e033c105817f0dd210e42ba872b09d6191a072c01308661bac17a84a701aa039407180f70dba1bbc31b843d0aea1cac29585cd0d4e093c1748881084e108c1f883930dda062400581af02b21d7a253c6eb086a1b74377843d0aea1cac353824f05920a7623588930425023e23f84cb0319004e00982f5011e00e407280e101ea0a743f8449582ee05f42ae432782ee05f42a3429d85fe082c0bb817d0a8e0d2421c8755027f15142bf408f802610cc04786fd0bb61a6436386af086a1b9417f824f019e08242af83f3027e23ac382413f865204fa123c21b04121ddc06280cb0a8d030e053820a812b0c9c2bf408f802610d40fc82f5086603a417f82cb019e0824105815902ee05f40bf81ab011e0a741a383490d0a1a942a386df012a029409c8105087216042bb84c90ef21dfc3da8233046a08ec1e282df04ce0c5425580c3023906ae37984390aee1cb43c5867104361bfa047c43900260bd421a82ff019e082c0bf85750e56023c109866b0cc619bc0c48902811f004c21a85750a5625642bf85450aee1de42ca82f505fe033c105817f086605f40bb81590412086c23c803b04261d540d583cd01be04bc0a2808f1042052c1aa8079062a091c16f895704660934225877f04de16a43bd88770de90c9e2a28756859314ac39582e5084613ac1c94013886620e4009863f0d8e1a642ed86fd0db20bc4357895f05920354189c24f06920bac297859906250b2636c82f112be0d244b286d905e2257c21986fd0d5e0bd433a809d8692093c2ed86c701d20c9c3cd82d70e020d2412785dd0bb61a6436380e906261df41098189013a12c42508079026e01dc29e80df0e5615cc32386f70302) (ReplayFast.packedGroup 6 0x10bc303842f0f9f196415286568f8323340c647a5858223ca3bac89500b11d86231833511c21182166c7790e420b323a8c2c10cd917060bf83a70b82242c105472f8f160f4c44843e98d1e0f2c1f485668b8305fc1d385c08d1f078c43644cf88e60e941ef869b0f220e1a258c369049e0b0439582950d1e191c0fa84b1099e0632233c41d0e56119c0f8469b874a0f7c1c1468f858214ac14a888f10150b361608733059a029c05f80af065a0c74105836d05391a2e217868a8cdb0cbc4254589843614bc3b98144848f091c335453f82ee160a298c08700fe0982233c467071d129e25387008a4707a4186444d82f6060c0084321845208b41c7431b8582163a186c24f07e211342018401071e0a04159836f0ed10c2609f824f08d622fc21c42058a621f020b5c2050076086c311817702fa05ac2c142c58bd2180c35e821b11da009410a80a102a615ea07ac21b0c4603d410541f388721d4448140f5886a00ec06580c50b0606443be80f501c603c40798157035e06f400581f308ee02441b2830d06cd06ae3c583d3097a1ed20b5c0e104261e6c0d4837b01f505160bf814482570da434d40dd86120b14083401b812a0b2c329842f0dde20fc00d86f0815705ec1c2409585960c6c04a80ab045500c6018816a81570b2c04a805f0f2e0c84222813d02560d640558087035502ae45a8349064204f4410844508aa164c2c684930a46209405580dc83571154397886882570c842228588812b017c18d853f027a0254222832110261d8409581aa812b1c1432e843b086a0254373453f8c06204c300449985fe105a18dc31b0f4a006e18d801b12860c6c377849908761604391801b026219b443a861911da1af410380a108450c8e0be817700210c6e00d83230932086c05b86430636131e21a866a86471a3c24c813d003622bc4768105016e0c8c398811d03c6077426384c50972148c29f80ef0f9e0b4a347c3230932006c347867511da1f2c31081dd0ee91f2e35e80a10d811dd64768105027a02dc398c2230e620472347c13d0eea1a3c0f087848d1f04f421e857f0a8a20842bb87210b02124c05583550692037624284af01ba1a3a3dbc3df074a10523bac5db104a1f2c21e401b81da006c029c42f0c49006e3db849901da18dc09e863f087616042bb857f0926132439085450f0a02dc19187750246078c00d80528f9f005c02947b7893203b431b813d0f6e12e427c88748f6f2134316449980be1e5c02f80ed0bca12642f187cf0bd2086c476820701421eda3e7c05f0bca1af42f447b782ee05f42bd449980be180421e88570bf102062f4821b11da1184231892f061e248435d405385a60d6407780811046096c15b8053093214723abc3a70ead072e41e81ca845710bc32e40ed845603b43d7c42f0c9d08ae076822b0f491eae417880711851e962178652852f176449387c284571eac09e80bb00be0c8c3d284f7096e14fc111829704551eae076805f0f2f10bc2f340ed81da1bbc36c832300be03b430086ef0db202ec09e85db0f4a13dc25b853f044608ae3ec835510c60d2425780dd03ee12aa076c05f01da17e435c86890b961b4405d843d0b0215dc27884930e421c4410184270f9e007c2d981310f0a03bc03f848481db017c21e85810aee15fc27884930e42151414b822b11a617d4359813d0f0a03b405a871101de07d400ac07f002a2282076c13d03f6080c45181f503ee02e4242847f00fe020c256881901d91dee2d981fa845708ac11386810f9e17aa14bc0310b860a5c2cf43538196060c107405f80be0d4a3b7c41f0506112a3b5c0c504150e1e400805a84a30e741c3405f80be0024128865d0832196a06fc0cf0ed500e606f80388ed7082c0bf876a84a3094418980090e0d0946128831300121dec17d842b0ede10b416bc6570cb2194416b86488ef70c4c004865b0272192c32285ab087a1e142c084f103c2078c24284290cb2103c32a86c582b21e522dec35910c6021c20784a10986041c0e1811e84a30944004864e84a31dec36280090cba09442de477b8d8a002432e88130cb517261e582af0b911d7602a80fe8eaf0f741c244ab816212aa39bc0b1108d1b1618980090d8a1cdc31286dd115d1cde36280090c9e10b43ae86508d6b060435a46c58012193c18986c50e0f189432186dd84361ddc35e891b018a15b2362c8d30cb51ad60bc856c8d2716cc0b081fa86270024189865280d301a410543138626017e00480e90b561914325842b0cae10b4324805f0ca11a0e34e8445100519fe19b85708c4f0c54402406f87e201ba06dc2c1058a036a2f0c0b10bc116f621686508a63054c10a44eb82a615b2255c2c50e7d0c4e00483130c0d128e0bd81830ae512560bd81830a750dfe19b85bc86a7002432943138012221432d412782f6049a14ec15906f106b61bf84608107020c25541ab8cb6193c409865c828b060c0bd8532824f060c2b640c3846e1dfa034c8fb00520b72004c42f0011004e06f83f90071002600484eb002601a406f84330185037e02a80cf041605fc47d40c389d601a402b80090026030c06280e1014a03f40928144818710d402a803f035a049c06f80c30dc9037e06f829d062614ec0d5877686270d2409f8312853b1b3c3528327041610e405388ff0aed06b602a817f0b82082c0d680f30425)) (q (ReplayFast.packedGroup 6 0x14bc48d87770ee614dc0ac853b0796251a161c2c50bc9095e06d82570c1210ec2c08723076610ec2be84a90aee1c842c08723086a19ac0f485af0cbe199424282c300a2088a161c5af0cbe19941854051895e125c21d858109b215d4295805084af036c12e82c3021e1814499843b0b021c8c12b83b3826a21d212bc2c3021e18bc2d38485021e181421d85810e46088c2578497087615f425485770e42160426c85750a5618bc2d3862905ce0c2c028c0bf015e045404b84810ee2202c419825700a10c2e16087e105060c741f7876907821002173c4350c69043e10d88ed041208543b9803b0a5e032c0a98275021e01c438442d3862a0c7423283ef0b810b0e2f1843b0afa12a42c087230aea1cac0f48223026a0b9c15cc4330bf9048609080a7022608340ac81c88243128429c876f057211b416183ef065a048416942c385860c7418542c5889e0b1429742e78be2167c24d851903d217ac00d835107e210042018281056a148c08bc4350bed036e12e80bb0c02036c05d86750cb610cc37e83f1086a1b9412e82050c7e176c34c80c1022e13d427b872b0e1e1c842854117817619d432d82050c7e10cc37e84350dca045c0f5c1eb039f04d411141178176176c363848501820b0434c87590442045c210844b065a1cfa08bc5db01820b0434c81170a5213c4207892703f9045e06086c70bb61a6414182cf05a20c7408b876906de0a1c27384ed052a138c2d983c102de073a143c40f0fe207f200cc4f10992103c0fe811b003216ca090c2870241036e05d86010cea081431f80c101b613dc38784e081b702ec2ed86c70c0219d4102863f0d3216a42b78529018207a42cd81e70446139c25781350ede0b9c06c80db03ee12ac1418295063a1da41f783b308010b9e05d85db0d8e07a433a865b040a18fc11181350d3216a4060859101761b1c2ed849b0a3215bc29a852903d20b0440582e705060b4423587450cf6095420147458ade15840f480bb0d8e176c34c801b06a2148c421420591d6082410282068b830ef420045b5826202dc075425d84ba1c0c05d87050cba10f42ba857d0e5612a421986ff086a1b9c365869d0bbe078c18686b08a5b249c207425d888a1cec05d825d088a1cec38b852c8ab310cc348452d8176149632d84330d6e1bf2285c2c103fa080c21281f503ee0e440c6881b05a111d62c987230eb10e8621a88c484e70f3c46b425d8e2e1c0212cc6fd030f10cc32d407580ea10ea05dc68f04ba061c00d82cb071a02ec23a82590f2a1a6c0c0850a84b3061c00d80bb101a10bc2f388070cb902ee2178649003609741d082a1030e10bc1d384e90bce19641f880bb03c604c41398223084a0962285c5b500b50a4623a82908743061c12e842f0596170431242a1885e197435b865884bb1aec1508525085e10b412e8649074202ec32887d70533226c294425d8036061c14c842d085e20342928649046e179c05d87990ab214b428588c5046e0da43228651049e1fbc18d838f0f5a09741f98281101d0a6629282a10e8a208c21783a1085a08dc3cc84f7017607e432c864b0ca21f5c29484f105310e8600d8187085e179c32b83a109d11d16292842f02521962292c5250d1d1cbe21586568d1f10ac2e2c42f0cad14961508823085e189400d84710b8a0b0447885248b8b10b4217865085431aec11582a10e5e1a3c22287a50b891cbe21787d48d1f006c0c3880d0f2d0f260ac84f104050d362178658853318942d586450f8617640ba81650b66228441a888282930fc41e484450f660d3447a83ff0b0e07ac14c872b102a00cc0a487c0896f1bfc219865c87d30fc434742a1886e10ac15087030d5a1bd439786fa85430a84345865685430a8435886a903c623d2150c3f107d20a8437c43e987e20fa20d6c5fd0866179a0c3c813035a04c40d6818701761ce20c3c1ad00361d441658187096e18b43868746896f208c23888f108c2118c19a87451059061e0d680e900361d4423882cb103212dc0c3862c896f006c3a888390c72006c2388237016e213425b87210ef20b4c3c988da90730b2c23880e9030f22bc069c21b08c61184497833507b60034003800f030e034c10648199032208e2178648903306b421787450cb11fe632188ed042a118c230892f061e0edc34b47478e8a18f235dc42f0ca906b600d8751059606b435d870d085e10ac32486570caa05b411b836906f2155427887fc8e1b11c41d183df070a0e0c014805b067a1fe235dc1ad00361d4423882cb0d761c341d183df10e11c36215842f0cae006c21782fd0c921954216865102d2154a35dc01b0ea211c40d685e50bd20eb610d846108c624bc1ed83350d7506b600d8751035a10ac3cb82fd085e196400d84710c9616ac322865707e2059c0f4801b0b5203042b7859d0e1a1004201812f026a0f44154844b0e8e0d920d6c01b0ea210bc1d685e705fa11c431288af088614bc10d81ac875b006c3a8881908560eb42744819803611c404085e48ea31d4411545b584de16d22a7c44504d21154212858d0a9e0de2409c42f0c0d2046160844511e51d463a88807885e10b422287a50ca11f5639786488ea31f5400d8751085e179c401c2fd11551d46222842f0caa10b43288649046e1d42400c90904bd1ff606082028fab10ac3ea47f1803e16ca3eac42f0cba) (ReplayFast.packedGroup 6 0xbb4083811e82eb0fc41c7404f80d21abc300865b086a1b9421986fd049e002431f870500be011417c86c70bb61a6437b8369009e0c54393404f8ac6153c1348587046a08ec0fa81f708ae16cc23f83c30a2a12b4176404b80d2196c21a800900d218fc38286210bb61b1c34c85a90b26013c19886af0cb61b9421986fd02ea0dbc0254029805208ba0bac00900d218fc38286210bb61b1c34c85a90b26158402783310d5e1bf4127838f07e6012e0ee804a809f01a400486210c7e1c1436385db0d320b22025c8b30ed2012c09a8728808b0024034863f0db2036c380804f02ea1c1402281590f2a059c310404580d205d4382804f0db2036c380860100be133c034862100d21abc004863f0c02017c36c80db0e0205d438287fd09da123c277849108e6013c36385db0d321eac41781dd0dfa0c540d281a1008a012c0c584850bc212020bac069001218fc3c186d882db093c295872b10160c6c06a846b072e084a0b2c24f0a561cac18d80df88d60e3a027c06904b201a432d80690dee013c034860101be067400486d90c7e176c34c86af046e10d43728553049e05b40ba81650a12147c3b3873708f9013e034860101be06741b480090db218fc02f85db0d320bcc35786e5046e093c0b685090a3e152c12f87ad0e6e244c1bc804f02ca11f20b6c24f08ce12c206fc069001218fc36c862102da0da43fe84ed0e4a0de411b86ae80d31e5c06f806908560e9c217805f101a13a4150865680d31a3c0048797012e037c029805f00d205f4238833b085e0a94102c607040a1962152c471105d08161f881e911ba1c741de83e507ba100434b856f10fe13c444c417d8456204c3cb80df00d210bc02f82a51156196206fc0df0f2e025c02f80690456049e23883e681bf1e5c06f817d08561bcc02f880d024d05f63cb80df0856171402f880d033a05241a640df81be1aea093c6b70de9037e347842f0382181a04bc0bb0f5d01a617e805e8013002432d817d0012025c093806900be0bec067876301be188a034c05f00d2081430f82fb01bd081606782050f3a181a167c05511f5081632a81490e5d049e0048127039a1972093c19d02fa0c4c0be8097001201a4093872e80d30bec067880300d1049e0be809705f600240678659041607a41f888f50caa0f3c09384010e7a23f42b3409783f2025c004864e82fb179c004c1f9012e08140be842f0db2188400982f9001108160fc8097040a05f421786d912821c1214bc0d1019215ea102c68b088a06740fc809702fa017c21786d9019e0be4105815905ba0b6c1198029062a0a5c10286f6852f0da41bc84bd08a9081625180e112320fe20bec42f0c0105ae21986fe8197032c0c1820a81eb025c102829701ea20fc33b40f5803620fc31180f5040e1dcc0be853e81eb10dc0b580f4852f10ec2c087230aee1c842ba872b052e108420e84450d0600d436581e703ba21d409a843508961b9c19680510b150a5e21d85810e4615dc39685750b2a205c39d85df03ce10ec2bb872d0e76177c34e85750b2a205c39085810e461cac0ee8875026a10d437382c100a20a0c2c5831d0ed20dbc1f9838f049e1ac201ac03500660e4a102c097030f20fc3014097817618fc05d8187017619d432d8601040a1c1422284350dca036c37e8297012e188214bc2c10d5e0b2c3368237094e1bda04bc4450e76164c39180bb0d8e176c0f38445017612bc39d85870a560b0444e80971016093c3574265813600c212ec421102d036e06d883704ba0b3c06d826509ee1c3c26280bb0d8e1a642ed80b1816202dc09882970982121402e811b02460c3618e8106859f02ec31f42658376036a104c63f0e7218820ddc1310eb1028610d821511da06ec10382090eee00ec01280a104ed09760f180db105201d20ddc7bb042501d603a80bb0cb501d621781bb00ea188433a82cf11d901d60dd8075039b190c476821b0a5e1af410a8025014213aa03ac433039a01d433a41cd8376086c4768105085e073403ac07501b507360dd80db03d21bf41f88131039a02dc23283150e6107360f483bd10b106ee1fe825c80c309941e880610376073206dc3fd01b50c2e410853c850f089c14342d388e60eb2167c21b0f9508b6116836c858b11cc3b0425786760dfa0ebc3df11a105560eb8154816302c4090c1f703f9036e06d825d04ae179c32181210dba189421d85810e4613c40f581b9818207f42d586450c9614b424241218c0e10ec2c0872310ea04d432585ab090a190c3228607126e189410d8215037223b4082843b0aee1c842c084e509921c8c2ba85950ea607a400d83510446048421d857d095215dc39082c100a20a0c16982ce84af036c12b82c5086a10ec2ba85810a561c8c1d081eb086610ec2ba85950182160427881fd0842205c0fa85770e421cac0ce8485099a063406081fd084a0c2c14387330f1a1b82185c22907261562162c43b0b021c8c0f582c2805f00bc01985a303d2068a161c0c109e207f40fb81f50406059c0b785ba84af036c12e801b06a2095c16186650cbe16bc21a84330cd619c40f1843d0f0a15d42be81350e5612a418542c3858610d421982c50c6a18ec21e85810e4607ac21e857d095215d4395862f0b4e18a400d8351061608843f5430b893614641f8830d0802100c14082b4858b10cc0ce821b0b12)))) (q (q (q (ReplayFast.packedGroup 6 0xd542a484c90e46085c082811d044602d40ee863f031e1882024c04500da1bbc00486af0dca1b1c2ed86990002086c31f865b08661bf41a48049049e02d409e806f040605bc0b0811e809304f402481e10562017409b80890a8501be1a484e709de14ac2ca854505ca0c2c20f87a280db0114036863f0012000405a813100861b9435786c70bb61a64104806f0e021a6c1ef879508e61e440c0871d00b501be05a813103c624c411185bf02c213f408f80490566017424f406d808a0004021821b058a1c0403a86d906761194471810d094614ba021c0450d5e1bdc00486e500de18fc03686ef027a1b1c2ed804280db011437b86e500de18fc03686d9000200240228171016a080c27687250cb6025c38084730e3a0ef43da868a80db002402286af05820a64036406f80de0114000807b0dde025436c818f043619d203dc675000201bc022821b058a1c0403a818f0db101be02280bb0dde002403780e906020114372865b086601143108009027a0d24357804d0bb61a6437e824f0abe037c03d83f30a820ac418540bb8cea011435786210012013405d863f0f52229a05dc001008a01bc19d86f70d5e1884372821b058a119438083bd03d209643f283f10aad01be02286210dee1abc000800901d21b6406d801b03fe1c04239863f01a619d2029c6a301b61ab2022c001001201bc06b8045085a02ec02987af085e19440768653027a0d24083846f105e0c5449680b506aa1d5c1e48548820f10ac16b40ed88e20cec38e842b105e0ef432b865902620fc40f1885b0801035e2168009000201bc02280d7085e181c324865101da194c1a4832b0cb20e8c23783df105e110c16a838281db00240008045085e01bc06b805308e20bdc455842b040a195a06bc0bb0c2a18cc076870d05461b5a037c42d00dd025e0f18171126101be4118045012e014c0378131085e195432585ab0ca2194c021c171069202d43f48203008613bc27684bb0a8a1c94075814b11b20d5c06b822d04b60de2037c2f7024d018610d87f8808b10bc0e6400180c2000432d4041860615c2000c4350001006618b81188003018421986fd0d5e002437287050d8e176c34c814d0db2010431f8131016a000407787f3114e12e40fa816f09f2254c08f4001816a04c4222804300921214250811f0032130c000816106e2041c1638044808301bc030804108661bf435780090dca03a40bf820b014e034406481310ae606443be877501aa0e940758701096a0fc4488414d80122044382411987ae0f1c133404180c2188421a81dd00c21abc00486e5009a1c1436385db0d3204c43fa822301ae13dc27c84df0e5a12e426a80ef00821ecc2b1883d11660f5c08c8267090e056c0cf814d0391063e3ad86c080df018432d80610dee018438286af0b2210cc03786fc8123126c28c824a80c308ac030842d085e02420c5c3e10705052606880c90b0904a61b7838e80c301840048675085e04c405a85ab0c8a192c0fc821f042e041400c81e100ba1e3a00cc4850032164c3d9883d116622ea030c0610252014c21782910856196435b865682530184004842f025210ac1d1842d0c0e077432486570ca20134127813104461ca427c81590a1a2002094c1290c0e19641c683cf03d2192432585ab009a04c434f872909f213ec0ad84d50952068c20282b3031d04a63e78606823f214424285b30e8503ce3d989350a0d037e02684b90a1a04cc3b2825e80c308ac03086ba80f70d5c42e826080c310b42178061012e1cbc03d80918ca22394329407b85ee052430383a90cb101be12783690f16161c39580df03e101a606880c9002101860e0806108561aaa030c7490011012e18282c705c9011645185b310c9002603480090e02012c0ac860100be011417c85dd012201bc1d2892300c203cc1c2807b03621024205800b02820d9a03dc0690322196a030c3330ba1002603480090c4201bc300804500be0be408f833b01e61abc02581590cb610d40c886e502ae1a2c1278060801301a4004807b0c7d047e03485250e0903ce027873d0ae5024603480090c7e188403dc167009501be0258069001218fc0b886f68097012c034865a809701ec0348601008a017c025833b05f21cf435784350dca04a402784330ae61bf40c88179049e1e540ab870100c30fc40c8814700d218040ce804500be0cec17c85dd0d8e176c34c811f0efa19d407180f301e206f40d7807703b6024403c835f090a12741a184cd09b606341ca806f0ab613742cc806102fb112c2364129809601a437b8601008a002431f805f05f2062c219870102521bf203dc0690c42180402f804b008a0cec0be82a10e0207a421a84330dca1abc03d85610ade16042ce8268854311cc417404f8492013a134c5db0d321bf449d824f05e905f6025800900d218fc37b8621008a180402f86c70bb61a642d4817d0d5d062e19d8473016505f621a86e50d1615842aa87e510e61c041de84730e3901ee00480690c4218fc36385db0d3216a2027c0cd05c1012e03486af0096180432d84350dca10cc37e824f001218fc382805f008a0be436385db0d32013c03d83150e7a047c05380cd040615cc38d877d0b1a03cc33380e7074a1c0208fc2f905b501ee2b182690b0e164c0fa81f70e4613c42648203081e02f42608485125611fc11184ad00f6) (ReplayFast.packedGroup 6 0x400d863b06a21afc34885d300be04b42fe401583fa07d4101813d01de00543c2414d865202b421e85810aee15fc27884c90e5a151445985bc8037006c32b40bf81a2083a01bc10f11da0854051891f037d006e06b86fd017e006c02886d5019200dc3ce8164806f02fc00d80510daa032406b86fd02b61bcc22d86fe803702fc00d86eb01ae1bf42fe8037008a0be4009873d0c3a0cec0a64037817e17f407080c500361bac3ce800305f200da001c0030da902fe05f816b8daa059e0288002817f035c37e80bf014e0344067853b0bfa04c40b381910bfa184c3e6416781ae1bf405f80cf0bfa05963a6861c817f035c37e801b0dd605942fe82f90416004c24a861d0de610ec2bb80bf02cd05960b2816782b61bfa0b2c0d70dfa1afc34885d3087616042bb87230e5a018640288b30f660a24030401b81ae1bf400d84190dfd006e00d861d01ae221437e401b86a2006c36a815b01a2032429d81770a5e19c20adc6bd0ce105360a686fe8033115400c8452817f1cb43bc8169017d0536379871707a605a43c387c682771afc34885d3025b04c405a843b0e221e142c081f509e2124c101801501dd04860b3812c815302a4090412d879e07ec094c4210e31049e12481830711047e1df88b304e21da42db81ce821b078c22087fb0809041e13d800f000e003411782d8806f082c07e80ff0306050c01b40f58a0a146a076c20303f6029c212836281bb17e42f5859f0be210ec2c084f10bde04e420c878501ba07842e64049809217d206ec5e70572035c30080f50bca10f42be84a902e217ec06e80ed0bfd03d630181590a5e17a206ec0dd0d8a180a076c2af0f3e0fc40e2840281bf0cdc36640dd81ae180444285e281af10dc00040d387da04a2061c21b0bd1030621d8000817f0f4c3e340bb8286017a05bc571031502c60bc81b0815f05c43da40a3842e10d405180a0813b20b42f683db0de9026e3c883e50705025e0b8806d8a9a1d7a030c83d039604ec3b4405d862204b2029c3b90f7501460288001087a15dc3bc87210b0213242498723026202dc41f85b50446209407786cb01aa01fc32e848509421414261805d00a610cc21a82130dfe1b9c0c487330612005c030824080bb0cb414180dd02390146036805d00a20674000843d0aee1de4390858109261c8c06d8131016e088c41280ef103e19cc332864300fa10cc21a866f0ce219ac03082cc8103121441a895280bb0174036c001087a15dc39085810992124c2788723003604c405b85b504462094077807f00da0204219809701360274317849d04ca12fc186858a80c301fc030823c813b000421e85770e4202dc40f8581092604c441284c909e215d42ca85d904ba02c204bc0b7023604740e381c3062a1f0c1508639128e18ea040c1b90c4901b6000843d0aee1c8405b881f0b02124c0988825099213c406d86c3016218f202ec21b00a2000421e85810926006c06d85b501aa028432c84730ff10146000843d0b021c8c0288131120901460288001087a16042498723026202dc11180ef00fe014c161860480a71d3400040518436000421e858109921c8c00d80db026202dc4768105023a0c54231847310ea187a001c0490002036c036800300a21a542eb86c3087616042d4863d00a619ca028c00100060114036805d0102190c33285af0cbe131c0ee87c5026a24ac02883150541020602e804500da11cc1ef800300020a842308315043610ec2c0872309e20ecc494862f0b4e18a40ee87c503ce1894173805180a21f82037c86f0709014e087865880070114036804901b6025c02980030c7a16243394003800210f42bb87210b0213c42ba872b01b6187c36185d70d2a03043fb80ad0ffa02040378711065a0c740ac8515046608e421281f504a2000c37d84d107e606341c8409780da0004022805d012e182423983df00fa0874230409788e60f7c1508461062a0cf410d80970fee181204bc3df0d360e941c340958aea165440b408181820a1c037406d800201b432e843508661b9c358809d0dfd0126024804501b617fc02e8473000202042f282a1062a1fda044c693090101d62cb841280c31f740e280c2808b0184022864f0bea19a408786330da6000434085c30d661a8c21d85810afe1c8c278850f086a10a421986cf026a1b54111824f0a610186022805d01b6022432a865908e601843128001018201d4324406180c2190a044c0450112025404b86390d52000421e858109e215d406081fd084a10d421986df02da1bca04bc0450112025404b407b887601ec2c04097800210ec2c084f1012e03041084097800210ec2ba862d086a10cc31a863b06d2059204ac001021e131c21e85770e421de433785af0cca198c38582370fae0cb418e80a7015e02fc116829d0415022600080db008a01742fd85e90bfe0b4c2f2823100ea17ba03dc4f1042101d611b843b0aee1c84037c2d1084e1c42036c83f0001017602f801b0be9011600080450df220fc3694045808a000402e8001087615dc3bc872d0f161ac4320823702e2231c3af404580020174022845b0cb901160008045087a15dc396878b02d5017622d86da8093061c000404583f203d2021c87b0ae9002610d84648003011400084350cb5000633a8043008a1b94000806d0dde025436c804912a20c54004813d0692)) (q (ReplayFast.packedGroup 6 0x11208dc0a702350ab636d882f008a0ab431982b5922a19a2156c001054b170c340812c854700042e1868104c718cc0c2c27b0c21054e36b87a708c2118c49783db0545013602680e9008a0674327866902a61b6c222843b0b0215dc38c872d0ac60a2439185c30d020a420a9c16b00fe043c417809b0462054c0e68184809b012402686d30876160426c816903ba18343514091839a0254128404d82d60ff42e186a3009a11042c085770afe1c8c396850f054a1b6c22287b10f6620ec14483bd0122098c1198382854b01fc10b42a3839a1692150c4450b0215dc391872d115a099400c415383ce248c3dc83d90776239c0a98028853f248c2f9411f8aee1cb408f414982ce18ca030c0610291062e030818a8033018400c412d80c204b20dfc061037d0536030814c853b0184364417d80c205f208fc061023d046603081188537018438f409180c2024214cc0610851072e03081ca852301844a5428780c2112a141c0610b3509ee03085a884ef018438a427580c224aa138c06110a909ae030876884d30184280426780c2099a132c06109490986030849c80cf0184033425d80c2145212cc0610909066e0a8819a84af059c3344251801a003c003805c830b003c0c2424b82fe1daa0f8c0dd017207c2122c575087d090e0e7803c811f020423140338066023a120c3cb012d02de13680b68147043c051423f86a20d0211ec35108f508e61a882be80d70d94035422b86be01aa0f8c35d00d507961b3806a8287050c0354141828201aa0e6c33500d506e6199806a83470bbc035419786b601aa077c2bd00d5037615d806a81730ce40354095867a01aa043c2f900d5020619d806a80ff11cc035401588e60052030c061038e192a030c00100c2107404a843a80c310ec2ba872b05360a7c1c7405f83c61b5a018c35906aa021c1a24015800201ac02f813d087a15fc2a288210b02124c27885750a561e14054801512b2018405a82e301de01fc018401580d6017c09e843d0b021c8c2bf85451042124c4128081027a1e140f0843d0afe1514410858109262094278801501721a4c450405f80be03720a4c43d100a15dc18b83250e5a072a05fc0cf041501ae06b86ef00be17e411c806b03e207340a4822b0c6e017c2fc80510da208f4374817f0f7e0162035c05f0bf2035c377823901ae1bbc05f806b08b61ba2035c22b0c6e017c2fc80510da207c406b80bf089e05fc1d2892308f2065c1de838b0412091415f806b03721a820cbc0d70dde235c05f414980be17e402886d1045618dc0d18619032e05240c88652832f08ac31b819703ca082a11ec0bf07a6035c46b86ee832f068c30c81970ca5068e0c481dd00be17e406b86ef0d4e013421f84d7034503d613e823f01ea0ad20f8c0d70dde08f437641d383a6122a0f2c0bf045618dc0ac817f03561ba20c5c34b087215dc396883d0f660f5c28a8505023212cc2bf850f0b0213c42ba890f0a56093c1748427101e062c3d6401b849e0f3c22287b307e2222c2c383ff03ca1cac0f882ad003508f613980bf800202fc18985f904731d3430c423187be081205fc05f017d08be0e681c0817f1bc41158637017e250c3bb40bf845618dc2fc80510da21bc44a1875b0b0a108c05f422d83ce0eea115c0d70dde017c2fc85cb0d121ae409640ed89e21de4076421d8e560fc4127889304390896071807682cb033c0b2403b82e2251a014c03b0051087e01d88ee801700ec0054199807608ba08ec03b04e901de01d8076820f074c0cc40eb86521142050c1930381018605a87d880bb00ec016857b04d609d413b805f020e0172016c001087600ec01680510aba087c2bf85450b0209dc03080a10b42095c09e874f0a8e10d42b640a180761324135827504ee029c098811d0b6204144764061807601442ae821f09261c8c135827504ee0c542d080a7026203ac2d880d50ada028443a8532805b160c2bb872d0b021c8c279802d044a0182083c35105f2095c083421f8ad613cc0168225025908761f88613122100de1c6803680071f4400142178f56000a10ac64d000508261c68876840b1f7c00142019186000a0ffc7bd0005064e0c9800283cf0fd40014197832e000a0e7c431000507361cf800283930e7400141c78866000a0cdc38d033507061cc800283730e341fd419f871a0eaa0b5c39b0005056e1c683ae82770b2c0b340d3928e007c1ba405d82ce157201dc03b0b59006e069880e800719c400d816b043e04ec0748003000210dc0dc813b02b61bac17c816b0baa07040cf8215042e1cf40a981bd00ba0dec1b0835f08ee10342038384838305ac37f801b0c761bcc079c17107a603ca0dcc315000205ac40286fe833f04ec0ad86eb05f2013c39e853a82d7056c375801b0c76000421b81b908e61bec0b586f3033e24e20b5c15b0dd605ac19d813b05f21cf4027853b028e00040dc84730df6078c00d863b086e1afc34885d312721e142c084f1037f02b44958489081d06e60b5800102b61bac19d813b05f21c741de81bf03721bea0dfc15b0dd60cec09d82f9054202ca0dcc15b0dd61fac09788450219048621d858109e2048209dc01b0c76035c37e813b0bf9067e2c0857709e21de40c7c73502e20f2c2bc418b8486007400f8200830f05e43c0416d80aa23da058c1910161059617882da82b7) (ReplayFast.packedGroup 6 0x40c01580b90286018a005c0db004a00141b980850c7a084400580e30282022c010402586e6009407080e300ba18f4108800a80bb0004029862d00ba071a012c00100a60854012862d00bb0874122402580ba0dcc042863d04220af42b58149010e031c05280fd05b600940a081b902210176042805d0117021c0a4400b80160af40b6856a810b014c06b863f010a071a015c249030200aa042c7550c59017602b81430201014e21a80e900ba18d40428045019e082c19380e100a619aa042c79d019e021202ec001010a017436f808b010e1f8c33581db00a6038407b81e3030e03b42a383a502d9017604280010d0a171c02e8087087604e42c0878509e202660f0829880bb022c000405380a61df415c40538f36014c04380ff01fa015c15f40538002014c31a824712c5014e000843b0b021c8c34384190dce1df415c8053079a03ec02a805c80a7084c000843704e6076c05d8631024a086402987bb03c609bc1db80ed0472105a045c66b010a026407080c7079a03fc04580248133021404c80e30162151c15c8055020604bc05d878500ee076c0ca81af00520b72058c43b0cd6160427880850d0a171c072878503b6078c0f080ed05321b7c1d280b081cb051c09780e5014e07f410181f702de0aba072c10301ca015c03b40e5832206f40ab8179059d02663be854705721d72042c1670d9d009605281090c61004e01280e9010a0264316824b008a004c07c83cd0cc5026604286790b72067404c86a9086a1a9403a86ad0eda042a042c02501c204ec35180c7014a03ec09280bb0c61009601280850d5901d621d857d095215d42ca83f100e9021621a86a507e219e42dc843b0aea15f42ca84a900eb078c201878508020a0404283c1050e0392012c0750c5a00941fe819d01321db203ac661004a0e9407480f2804b03a4012862d00ea0154085851302ee03ce05f804480eb01d448d851280eb06440bb81b2804b01d414281a901e6009400580e30282040404382c4804b06dc2b2802481e7042c08f407580ae07bc0db8565036a0564289818903021aa41b4843b128e03cc2ba83bd0d621cac00a8074850b03a40d4828501c6050407d80fd0216021c0224285835203a40058077032a06c40da815902161aa4022845b0f12021c3588233055906a621d85810e4606a408fc6a9013310ec2bb87790b0213c42dc817100f6047c0fd87b5003a07d404c82850276140a0d4c2bd0a2605b40ed868682170af402a851301c2042c0d482128217015415e8513058a038402b80c7014a18c4085829e858b059c35142bd832202c400580e3042503be077819e804b009428942b9818e03342a342118c7a0e9431c414d8db603342c140ed8cb203b421a86e281db053438182bd02761b5c162808101da029c16d40ed858a03b434a85d7087a02b438885750b0210940fa872b09e20ae413d821104061bd40ac816f00061ab40198550858b0af409d86d70d2a175c043812d0bfd03b60a6870302761b5c076809d10fe1ab405386590d2a175c0e384350dc610ec38885750b0210940fa81f70e5613c413d8551040605bc01940ed877a0534381813b0dae0af40408171087616040768576857b10ec2c082b90d5a0af4056843b0b021c8c34386950bae07840b0816f0902096215ec19d015a10ec2c084f10aea1cac34a81fb0406196421281f5017a10d40e380330aa21b8a0a6c2bd0d2a175c09c814d0f090af615e85ff038b02d4098843d0b0215dc39184f10e5a088c10181fd0842071422942bd82761b5c15e80870c4e013c39e82c50022029c0a386950bae10f43ff80ad0b0215dc198831f059313c43968203107a05bc14d42c582761b5c161c08705b50b060a182bf828201da15ec0f30de90ae627887230d2a175c141861e856b014402242af890209d2156c08105c10a8604380810e7902860e487bf01420472147c3df08c9020e1a4808284e7005411e40318afe15142bb872d08aa111c018401f8e421de4427401d803e007410141df82de022208fc17111910436040845e808710fc1278042812b0cc40e5408d887601362c08723023d009e013805f009a1b6c36b83cf11160252026c001004e1b5c04686690436013423183dd0fce0ae204ac001004e1b5c04a82730db5025608682b5012a02340ef83dd0b4a073415a41df809a19a2086c001004e1b5c086861503be1f8a086c001004e0434046428b827a1faa086c6d70d4605fc00183bd055e043211dc8df0ee60d4c2ae4027800208ec2e18681004e1854334804d04131b6c02dc8d708760f5c2c085770e461cb4148404d84361182013c04d011a08ec0bf83a50716248c104828b00b6009c3ce423b800208ec046404d800202340b585c30d0208ec1c2838300de05fc1478615055a013415080c084770ef41ef88d70db5023606b808d0db2116c369408d808a1b6c11d808d0c2a1b6c33482bb8146193a046c0d70db2096c04681dd1056013215cc1cd012a169212dc6d301ae1b6422d86db01ae1b64369823b040e05644a383bd08c108ee10d866882e711ac09f40f582e608ec1bc408d8572000203cc36900f210dc1e585750aee15f4395877909521ed41ba840502b205cc07a82550c8e067c0c4808c802f10ec49f85810aee15a426c8779079605a40ef81a506fa1014460801704b603d215cc05f1052))) (q (q (ReplayFast.packedGroup 6 0x1c0434a85d700d310fc3c285770e5a22cc04a880480cb19cc06b870101da014431e86d704361ddc3ad806900c9004615387770ee60042032c323041d006e2c0857709e21de400d406183320b7202cc0cf00c9012e132851c80930e9403740418b0215fc39185450446076c071401d887615dc3bc858109e2015400dc171003900262f4801b0c06002400084370092167c2f580410bca09cc21d858104f6178c02580990bf6030c072404b88c6118449080de80830004004801b0c06086c21d85810e4604e443a85e30146179a00dc001088a145c0044019800210ec2bb872d0b021c8c2228061003209dc11140098bce00040048603087615dc39687b307ae1604391859f0bd6006c14885e2803700243018001087615dc39687b307ae039c2ff878b0bf620f42c084f10aea14ac22287b1062a0124165859f0bd60e9400d85e50bde010405881c70316093c2c782eb0096027c06c84b30231010616c82db114a029c0fb81f5040605640b7892300820a6a00dc59f0bd605fc3ce80d1052e06442f781c7086a01642fb83a5003617fa004c0490102025c2fd80ef0bfe00242f2800108761604278859f0bd61fac0df827502c2103a004c049010203c400485e881e3012404080970bf603bc2ff8001077a078c21c857d095210041f881ac81df01fc41740978092020407785ff00fe04341de80970bca24542f44097812e0002077c001087216042bb84f10ef203bc0c785e481df17a41e58001087215dc3bc804901020b2c00b85e30a5e05640bb837d052e225a072c5ff0fce0002071c31508ba126204cc0010272167c2f5843b0f0a160427885e9043602642f240c3827200041ef83a50186179400a806308761e1418a857f03b6151417f841a81b7035c21d863e819b002c31240bb81da18f2059c1670dad023e100882f0cfe085a042c1e7039e00f40e04067826a09aa019c80f0b1e0b1c135402386d2008c21f85810e4621d42ba872b0f0a0784047878503c2008c21f85750e56160427885770ef21c8c43a813b00660da4127838f00aa1ed40d5877f077a08cc0338147010a036c03f80cc810b008c21f85810e4621d404285750e5613c42bb8779027600cc05d803f00aa02cc034808105bd036e08680cd82e6197205dc369004610fc2c0872310ea15d439584f102e207ec3c281f503c2019a01fc023087e15d4395858109e215dc3bc872310ea04ec019836901ea0154042863d0f0a078403381630f6a06ac1de803f010201fc22f403f8d3a19040b881fb03ee07d401f40b3804610fc2ba872b0b0215dc3bc872310ea0da439687850fd6078438183d30f8e023e0b18066810b0da421f85770ef215d4395857d0952078c1e587b5080a058c159806680670da407a8681120601541b987e508b6011436b86db00fe00cc12d8632804704ec02a8369087615d42c085770e561c8c2788779006a21d407a878503c6078404280230dc61b3c342845b0dce19ac03f808f025a18d2047c21b011d008e0f081e306d203d402a837304b2116c01186d70d021b6c03f825b016618ca011c023086a190a011c02301da1c0c32c863d006f086c01b4023804601fc054402383460dcc01180a9886a1972042c0850152096422d80b300f102160428053022d02ce0b8877a816317d40d185f68153182c32280530bd502961e283d504d1024e0298085886a185a03cc0a50cb9015609c84390b021c8c43a8079015210e42bf85450aea1cac1b4808500aa024a054c369087215d4395803500f2089c3f181e104b2133409c85810e4621d405482350aee1de413583c50f6a058c0c640a986d210e42ba872b027201e42bf85450c8e0e4412a8860814b181c38385e6812709541c74085810a0d62045c34710f9015621c857f0a8a022c1b485750e5600d412c84cd08d611a41aa8357060e095414a8647029e0152045c82705620216182835680cf093c01a805500ce134203cc369087215dc3bc8375010a0f541e2837902c605a42ba872b006a15fc2a2808b099601e40c6839104d611ac09b408b887215dc3bc836906ea02141ea83c504d201e618c8078810b0f4c1de84390aee1de41b482270d3a0de40b8862900f20c54004865e80f310e42bf8545104e15d4395813906aa01e4235832080f30f541e28369006a18aa03bc67d047101c607e891701fd01960d182da80c70054417405d888e112412e4055831a0e4a019c0a9006607d445e401d83f6232444f81f503ee0074288403f806607ca015c3370165008e04080b28043000407180710042082c10380cf02ce1a042e1861504ae086c10440218426066c0e3400b801603a4022800b010a014c171802b019a00fc02a80e301e200840e3800100ba10dc0778087004607bc0cf40238126008c032822b04da094a02ec00b038e008401f802b019a031c2b58191059618e404281b503b607bc31e8079087500860e38085001618e401f802b019a031c2b5805501c601dc00080210c8202040c8808705b208cc02e81af03a2055a02ec1590f11015601580cd018e1df42b5403f80560334063856b028e002c31c862900a6067401f862d038e0da41278001087e04fc2ba857f06961cac2878647071e097c1f98235031a134c133402b810a021c005863900421904012c08105b5008622d8000801702140128055001618cc04380cd009e) (ReplayFast.packedGroup 6 0x2c004401d80720074354868d0b9e000421e858100ce002413d861b0caa014c3aa81c6803b00e4000803f0176009c00a81710596000409c8037008e118422f833f066e094402585b90d4a00740e7404b80aa10fc0f38040808f0ef4036403f8482000201cc001005602ec12086550d1a173c000804b0c36019c0238008806f04e400082e3069210ec05985750b0215fc29584f10a8a25644ab80830531008e0118027000200dc01f86490c0e190c21d8581092600e435e403f800200fc087800902621f1430780970c3500fe01382cb0002182421d85810e4621d409c802b007d00e60678039001100de0ce802303f2000401b86490c8619542d5864500f2086c476843f026204142c085770afe13243bc8545106e1e1400881e10056236403f81590386046c106407f84c20294051837d046a09aa01bc001038e00dc331866f00aa10ec01585750022087426340618b021c8c09881bb10ea025201fc66f002e19ca002c0050e0500e605387d280471be43588023000210ec2be84a90f0a12dc02a83e90e06001401c40238d621be400084b70442008a01cc1310c05003e34e85df03090016015805f010e0ff4067807f001e1be401f80bf024e00140bd821e801f00ac06b870500be021c067800f0ed60b7411981590056035c382878900c1003e02f8087019e00e4105862302b210ec0ee85810f0a136409787da800b00ac02f80cf010e003c3ce80bf024e05ec2c180050cb9018601584b6803f003c20981970829003e0158293011e007c41883b7076a0ff401f86f900020ef418a800f00c200ac358809b031219740e381f301521b9a04dc02b0d6210ec2bb87790762177c04d83690f6a02d41ba815902c608cc11a80c9015e1b9c062864081930da421d85750a5609c42c7804388d6010a062c1a305ba055c016409b848608ba030c02b077a000404783fd003e00fc37c862302d210ec2c085770e4613643bc812b02be07741d9829d0341007e00083bd062a1142007c6b10df21b6c11b801f001b15dc21f40078372021c0678007001e0034030408f8372017a03bc02b011e0f7c0b5809b03ce01da05bc1c70c490106020802a816b0da40694071830a0002002c00500e102ce3c2800081630e9415e403f86e600fa048c3db0459009e15a802680f7069c0e94071818e01c2033c001038a019c34e85df0259019e41b80ed00ce00ac031813d087a0c543c2858109e2132405a81230386080a033c0670d1a173c096407588ea039a033c0b500f5014601380510011019613780b680bf059c013404b8876160439184f103d601160ae8258804f01140008027088a1c6421d85770e5a1a042e183c703c202c2022c001004e10ec3c284450e3215dc396845505121a042e183c71166019a013c6810b861b6c0138615008a00ac059804b0012193c023c00100a601d40e340458002012c02280470fc5012e00086810b8604b431986db0cd2086c01382bb0c29011e0ed80270c2a1b6c334804700be00ac1ef83a5002a018c20d8413051a08fc187879502f2076410c40478db6009c30a81e30c6601f405940278db619a400080650da60a8c10d8027002e054a013c1dd0cd20a8c36d821b004e000421b8065087615dc3bc858109b2124c02286d30b8604f411e83fd0c9e012c02381690121012e21d857f0a8a0d5c1a484350d9d011e0238159041a029c099881d0095011e30681a5008e012a048c27d05020df2032c0010d02170c13186db0cd2086c048823b040e237c0c180648123000406480c50121032633486bd0db501de03b8410813b021c03fc1b905b5012e02582b680b30f3c29387b280930cdc031403f813a075c381403b83221dd2015c05900761894024807f007e073441780c90012021c01540c9800200ec32285ab025900fe01d807f0092073441782b50c9d00ee03f8049039a20bc00080590076032c022403b8192021c004804900fe04341de81cd105e000402c81c7026210ec2c08493104a00fc01d868d025900fe316803f0c71032603f8049039a20bc01580c900b2000403f8049039a20bc065c2b5054a18ca064c07f00920734417802b0089016602c807f0092073448a882f0cde000409886430cc6025e01181c680b301fc02481cd105e0024064808700b2025a064c07f00920734417804481231d340044049800201fc064882f0102024406581670292170c340818500921852065c0c900fe20bc0408167004d032603f80cb04a20f8c06440cb80fe0f6c064c10d056a000401386330b861a04096804481870ad4369404987b609bc02440a386d60f141bb4031800204ec30a85a30c16182410d86230146030c2f1808705e204e419484ff0c2e1a1c075843d07ae00c2051c6070c12086c311813b0c2a028c30d80c30bc6033c065809f00e3038403840c38b46182c034c13100d102c6459826b07ae235a051c6090436116c311409f828a082a04cc2ab04d5015e160810301fa015c112402d819e0324068802d052d025e16c827f049a09b406e81f110ce079204ac0110c3d0226007800d000e0196016857a802301942ff8673012a1c0c044863d0436004204ac0d70e02235c03285ff01ae1c041de80890c7a20240bf879d019e1b5c1c4832f0466148421d408981ae03b4380405d87ae022402e406582620192037c1f505910196032870301ae)) (q (ReplayFast.packedGroup 6 0x2c0068711087610942ba872b006a0fc41908070801b005400680810b4e18a40058007087615d42be87c50b2a12a409781350012000c0f48015010e0fc4201840105520a0411582870f91003600380290017001c00780a700161384387800c8017005400386290b4e016c00540078006009c00780a7002a001c01580bb0876160427882030e2210942ba872b006a078c0b7878504ea16cc1148174800f00240018007087615d400b86230cba007c0094017801e029c0038017004d001e00780a7004e00642d1860b0c4610ec2bb872d0f4222cc19880068033002405d800f018e0b2c00c814d0162197200cc019001e029c21d87110b021084278871904060ef40ac8046801f002400a8087004a006c0ce800f0876160439184f109b200bc01681eb0062189c34e80448063189c3204029833a10ec2c084d9005e18a40268640801f006c01680290c4e003a014c0150c4e002a00dc009002a021c012801b0052181431185a3008500a60048003003610ec2ba8013005a189c32e801f843a014a00dc01f0c0a188c2d1860b087616042bb84f10e5a00b418a801a803f002400a80bb013a021c00c802902b2009c16d82dd062a020c018865d00ae07b41fb801e806310ec2c0857709e21cb446a402d801200541614029817600640048015013a02fa00ac00102721f140118009003a000444287e7017604e4014803f004e018c00a8049062a0cfc230802d0b46182c3f683b10c1e1e1421d81e10aea1234020859505560fac045826a805b04e400c878509061232014c009000601dc358865d0eaa024a00ec0cf0596007400480b9013d004e004800300261922013c009019a1812011c0e90011006e05687b10ffe116405e805c802f0f3c0948710802304bc035400980020024030805107fa0024000801b002e11042c0872300461d2c00840238002002400b84410aee1cb42c084930e461ecc1eb813110ea22cc3c288250c16072a00bc01b0056005c1fe80370032008c013865c8047005c1fe8019000210f42bb872d0f660ef40478022804f028c01d802c8037005c004800100ee006c0138029018222140184029802e01dc004801b004e000409e8315067e0cdc04483b1088222143f1857f0b46182c30781e10a8a236404c8358804f00044428622803701f400d4023805a028a00dc001027a028c053802d0f9a03543be865c802f00240008027002e00ac03388490012009c00b802b00ce036c2bf85450b021c8c2ba85950b4e18a409e8023086a006c1a4835702960aa411181db03c205f41f5809a804f000c0008009004e10e42bb872d0aea14ac222802300ce18a42d3883d08a60f5c21a801b105207840194011812a00ac311400b8c8200ac31e4007887a02b4388858100de15da001c05f01ae00040e380070022002c0408087009e000c067821f018a086c3214003800e002c0e7803d0006189421d85810e4613c42d586450506181a001c0110102021c027802b054202cc02a8059000602ac014804a80ab02cc13c811d0142064c036805480b301a403982508017002c3218011019e00e4003821b041a01fc19b833f04a2030c11e80a901220554042400b800e189400587e7017501561a781d50361002e00a800a80870484305808c800f071c32280068023071c322800101920044004802b106e1962013c0670c59004600888850c0d004600880370045004600480c9016a0a2c008401980860042003c65d0192001c0008019014a056402a80c7012e009c303405582b2000422281f9013a015405d83cf00ea078c02c81130e25015604380a900ca1a5c05b808503ce01540a8807b0ada007c39e40a58b5600040fc808d0176251405240c9800e019c004406180c210ea03bc4190001002e03b800a80cb019400540498092002a062c9250015027e04f800a80c7018c00540b18162002a061c90d00150306147800a8143028400540bf853e002a05cc24b001502de3dc800a80fb01f400540b58462002a059c1c90015000e001800a815f113400540ab83fe002a054c16b00150296102800a81471e74005404f809e002a04dc7b70015025e35a800a811f02ac00540838ae2002a03fc381001501e6416800a80e70f74005406d82f2002a034c3e500150156124800a80970e0c0054047870a002a021c3a5001500fe1ef800a806f05fc0054007838e197431280370012000400c80070cb216ac04640078016033c04e8087007205ac14f818302f6087c003808503ce041c00f40198b56006201cc00b019e1e7201bc65d0002189421d85810e461d2c00584450aee1cb4303817f0e82000a00ec6150bc600c4039400b8002002c22d801c8047179c0338624800f02e4003401d803a1be401186390d1a173c00080c1100a02b42c0857706620c7c278872d107a09740ef840e804f077421d87850b0215dc278872d09c2045446a40238002030c0058023006e009c2fd403780161a342e78068804f059436f88e5010e221a011c0230102189c37c40238832002a00ec44f0015006e0338634802f019c320400b8002009c011800b0bbe1a7437c864100ce180c21d865d00e2188c02984b706d2005c021813e802f177c165801a8017008c00e8639001618b4000802b00aa02da005c001017600743168639004e0b2c000843b0afa12a40f185c9002e1e1430281310c4a) (q (ReplayFast.packedGroup 2 0x1c8c0068005001607a4003800f07fa0054067809d010e035c1f884770cba100c01084350552094c0088874801f00e400440058012000c00a8007019e027406b800b033a001401582a100f202bc0ad8046800b00240038015000a00360048015000e021c31388868017008c004801d000f000c00780a7000e) (ReplayFast.packedGroup 0 0x17c0008009002a021c00380030102221a001c43b000600242be84a90b02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h44 h52 h58 h63 h64 h92 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1313 u30 30) u58 58),(R (R Z2881 u52 52) u64 64),Z3957⟩,⟨(R u7 Z341 7),(R u37 Z1908 37),Z3321,Z4085⟩,⟨(R Z597 u92 92),(R Z2274 u100 100),Z3620,Z4162⟩,⟨Z906,Z2586,Z3864,Z906⟩⟩,⟨⟨(R u65 Z63 65),(R u32 (R u31 Z1614 31) 32),(R u57 Z2925 57),Z3996⟩,⟨(R u65 Z418 65),(R u101 (R u71 Z1988 71) 101),Z3386,(R Z4104 u100 100)⟩,⟨(R (R u14 Z677 14) u30 30),Z2341,Z3708,(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z992 u28 28) u52 52),Z2682,Z3896,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z155,Z1735,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4032⟩,⟨(R u14 Z459 14),(R u57 Z2067 57),Z3445,Z4123⟩,⟨Z791,(R Z2377 u78 78),Z3760,Z791⟩,⟨(R (R Z1073 u69 69) u86 86),(R u22 Z2757 22),Z3920,(R (R Z1073 u69 69) u86 86)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R Z1843 u44 44) u52 52),(R (R Z3206 u122 122) u125 125),(R Z4052 u29 29)⟩,⟨Z522,(R Z2169 u122 122),Z3530,Z4142⟩,⟨(R u22 Z869 22),Z2484,Z3792,(R u22 Z869 22)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2791,Z3936,(R u32 (R u22 Z1196 22) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2900,(R Z3983 u29 29)⟩,⟨Z360,(R u37 Z1913 37),Z3328,Z4089⟩,⟨Z637,(R u37 Z2294 37),Z3652,Z637⟩,⟨Z917,(R (R Z2592 u113 113) u122 122),Z3874,Z917⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1672 1) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4020⟩,⟨Z443,Z2011,Z3397,(R Z4108 u100 100)⟩,⟨(R u71 Z740 71),(R u14 Z2345 14),Z3715,(R u71 Z740 71)⟩,⟨Z999,Z2691,Z3904,Z999⟩⟩,⟨⟨Z159,Z1758,(R u57 Z3111 57),(R (R Z4038 u27 27) u100 100)⟩,⟨Z476,(R u57 Z2080 57),Z3458,Z4127⟩,⟨(R u1 Z814 1),(R u63 Z2388 63),Z3764,(R u1 Z814 1)⟩,⟨(R (R u22 Z1097 22) u30 30),Z2764,Z3924,(R (R u22 Z1097 22) u30 30)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1889 101),(R u63 (R u31 Z3226 31) 63),(R Z4056 u29 29)⟩,⟨Z546,(R (R Z2194 u44 44) u59 59),Z3564,Z4147⟩,⟨(R u22 Z877 22),(R u57 Z2490 57),Z3828,(R u22 Z877 22)⟩,⟨(R u32 Z1200 32),(R Z2804 u86 86),(R Z3944 u29 29),(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z1387 123),Z2906,Z3988⟩,⟨(R u71 Z370 71),(R u101 Z1937 101),Z3337,Z4093⟩,⟨(R (R Z649 u69 69) u78 78),(R u101 Z2317 101),Z3658,(R (R Z649 u69 69) u78 78)⟩,⟨Z945,(R (R Z2616 u52 52) u59 59),Z3878,Z945⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 (R u65 Z1698 65) 101),(R u123 (R u121 Z3039 121) 123),Z4024⟩,⟨Z450,Z2029,Z3427,(R Z4112 u100 100)⟩,⟨(R u32 (R u14 Z770 14) 32),(R u14 Z2349 14),Z3721,(R u32 (R u14 Z770 14) 32)⟩,⟨(R Z1018 u92 92),Z2700,(R Z3908 u29 29),(R Z1018 u92 92)⟩⟩,⟨⟨Z163,Z1788,(R (R Z3179 u58 58) u64 64),(R Z4042 u27 27)⟩,⟨Z486,(R (R Z2141 u44 44) u58 58),Z3505,Z4133⟩,⟨(R u65 Z840 65),Z2435,Z3780,(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),(R u22 Z2769 22),Z3928,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1895 101),Z3302,(R Z4060 u29 29)⟩,⟨Z573,Z2253,Z3570,Z4151⟩,⟨(R u22 Z882 22),(R u57 Z2503 57),Z3833,(R u22 Z882 22)⟩,⟨(R (R Z1229 u86 86) u96 96),(R u63 Z2811 63),Z3949,(R (R Z1229 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1499 u89 89) u95 95) u125 125),Z2910,Z3992⟩,⟨(R u1 Z395 1),(R u37 (R u7 Z1962 7) 37),Z3359,Z4097⟩,⟨(R u14 Z670 14),(R u14 Z2333 14),Z3689,(R u14 Z670 14)⟩,⟨Z964,(R Z2643 u113 113),Z3883,Z964⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1727,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4028⟩,⟨Z454,Z2035,Z3434,Z4118⟩,⟨(R u32 (R u14 Z774 14) 32),Z2366,Z3754,(R u32 (R u14 Z774 14) 32)⟩,⟨Z1023,(R u101 Z2742 101),(R Z3915 u100 100),Z1023⟩⟩,⟨⟨(R Z189 u100 100),Z1825,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4046 u27 27)⟩,⟨(R (R Z514 u15 15) u27 27),(R (R Z2164 u105 105) u122 122),Z3515,Z4137⟩,⟨Z864,(R (R Z2461 u44 44) u64 64),Z3786,Z864⟩,⟨(R u71 Z1171 71),Z2780,Z3932,(R u71 Z1171 71)⟩⟩,⟨⟨Z334,(R u101 Z1901 101),(R (R Z3313 u96 96) u127 127),(R Z4079 u100 100)⟩,⟨Z590,Z2262,Z3616,Z4156⟩,⟨Z894,(R (R Z2565 u52 52) u58 58),Z3860,Z894⟩,⟨Z1288,(R Z2856 u127 127),Z3953,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2884 u52 52) u64 64),Z3958⟩,⟨(R u7 Z342 7),(R u37 Z1910 37),Z3322,Z4086⟩,⟨(R Z598 u92 92),Z2276,Z3632,Z4163⟩,⟨Z910,(R (R Z2588 u113 113) u122 122),Z3866,Z910⟩⟩,⟨⟨(R u65 Z66 65),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u57 Z2926 57),Z3997⟩,⟨(R u65 Z424 65),(R u101 (R u71 Z1997 71) 101),Z3388,(R Z4105 u100 100)⟩,⟨(R (R u14 Z678 14) u30 30),(R u14 Z2342 14),Z3710,(R (R u14 Z678 14) u30 30)⟩,⟨(R (R Z995 u28 28) u52 52),Z2684,Z3899,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z156,Z1737,(R (R Z3104 u92 92) u122 122),(R (R Z4034 u27 27) u29 29)⟩,⟨Z464,(R u57 Z2070 57),Z3446,Z4124⟩,⟨Z802,Z2382,Z3761,Z802⟩,⟨(R u22 Z1088 22),Z2758,Z3921,(R u22 Z1088 22)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R (R Z1844 u44 44) u52 52),(R (R Z3207 u122 122) u125 125),(R (R Z4053 u29 29) u100 100)⟩,⟨Z525,Z2170,Z3531,Z4143⟩,⟨(R u22 Z871 22),Z2485,Z3823,(R u22 Z871 22)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2793,Z3940,(R u32 (R u22 Z1197 22) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2901,Z3985⟩,⟨(R u71 Z365 71),(R u101 Z1932 101),Z3331,Z4090⟩,⟨Z638,Z2299,Z3653,Z638⟩,⟨Z921,(R Z2593 u122 122),Z3875,Z921⟩⟩,⟨⟨Z87,(R u37 (R u1 Z1677 1) 37),(R u123 (R u121 Z3027 121) 123),Z4021⟩,⟨Z444,Z2022,Z3420,(R Z4109 u100 100)⟩,⟨(R u71 Z742 71),Z2346,Z3716,(R u71 Z742 71)⟩,⟨Z1000,(R Z2694 u100 100),(R Z3905 u27 27),Z1000⟩⟩,⟨⟨Z160,(R Z1760 u100 100),(R u63 (R u57 Z3116 57) 63),(R Z4039 u27 27)⟩,⟨Z480,Z2117,Z3500,Z4128⟩,⟨(R u1 Z819 1),(R u63 Z2394 63),Z3775,(R u1 Z819 1)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u22 Z2766 22),Z3925,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1890 101),(R u63 (R u31 Z3231 31) 63),(R Z4057 u29 29)⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z2195 u44 44) u59 59),Z3566,Z4148⟩,⟨Z878,(R u57 Z2493 57),Z3829,Z878⟩,⟨(R u32 Z1202 32),Z2806,Z3946,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2907,Z3989⟩,⟨Z386,(R u101 Z1939 101),Z3339,Z4094⟩,⟨(R u14 Z663 14),(R (R Z2325 u105 105) u125 125),Z3663,(R u14 Z663 14)⟩,⟨Z947,(R (R Z2618 u52 52) u59 59),Z3879,Z947⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1712,(R u123 (R u121 Z3040 121) 123),Z4025⟩,⟨(R u14 Z451 14),Z2030,Z3430,Z4114⟩,⟨(R u14 Z771 14),Z2356,Z3722,(R u14 Z771 14)⟩,⟨(R Z1020 u92 92),(R u37 Z2706 37),Z3912,(R Z1020 u92 92)⟩⟩,⟨⟨Z164,(R Z1813 u100 100),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4043 u27 27)⟩,⟨(R Z488 u78 78),(R (R Z2143 u44 44) u58 58),Z3506,Z4134⟩,⟨(R u65 Z843 65),(R (R Z2456 u44 44) u64 64),Z3782,(R u65 Z843 65)⟩,⟨(R u71 Z1161 71),(R u22 Z2771 22),Z3929,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1896 101),Z3304,(R Z4061 u29 29)⟩,⟨Z574,Z2256,Z3613,Z4153⟩,⟨(R u22 Z883 22),Z2541,Z3854,(R u22 Z883 22)⟩,⟨(R (R Z1232 u86 86) u96 96),(R u63 Z2817 63),Z3950,(R (R Z1232 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1533,Z2911,Z3993⟩,⟨(R u1 Z398 1),(R u37 (R u7 Z1971 7) 37),Z3382,Z4098⟩,⟨(R (R u14 Z673 14) u30 30),Z2335,Z3691,(R (R u14 Z673 14) u30 30)⟩,⟨Z966,Z2674,Z3885,Z966⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1728,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4029⟩,⟨Z456,Z2051,Z3437,Z4119⟩,⟨(R u32 Z775 32),Z2367,Z3756,(R u32 Z775 32)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R Z2748 u113 113) u125 125),(R Z3916 u100 100),(R (R (R Z1049 u5 5) u23 23) u29 29)⟩⟩,⟨⟨(R Z190 u100 100),Z1831,Z3199,(R Z4047 u27 27)⟩,⟨(R Z515 u15 15),(R (R Z2166 u105 105) u122 122),Z3519,Z4138⟩,⟨(R u22 Z865 22),Z2475,Z3787,(R u22 Z865 22)⟩,⟨Z1182,Z2781,Z3933,Z1182⟩⟩,⟨⟨(R u7 Z337 7),(R u101 (R Z1904 u69 69) 101),(R (R Z3315 u96 96) u127 127),(R Z4080 u100 100)⟩,⟨(R Z593 u92 92),Z2265,Z3617,Z4158⟩,⟨Z899,(R Z2566 u58 58),Z3861,Z899⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2858 u127 127),Z3954,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1331,(R (R Z2885 u52 52) u64 64),Z3981⟩,⟨(R u7 Z343 7),(R u37 Z1911 37),Z3325,Z4087⟩,⟨Z599,(R u37 Z2278 37),Z3635,Z4165⟩,⟨(R Z911 u86 86),(R (R Z2589 u113 113) u122 122),Z3868,(R Z911 u86 86)⟩⟩,⟨⟨(R u65 Z69 65),Z1659,(R u57 Z2927 57),(R Z4017 u27 27)⟩,⟨(R (R Z436 u89 89) u105 105),(R u101 (R u71 Z1999 71) 101),Z3390,(R Z4106 u100 100)⟩,⟨(R u71 Z733 71),Z2343,Z3712,(R u71 Z733 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z2686,Z3900,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z157,Z1755,(R u63 (R u57 Z3106 57) 63),(R Z4036 u27 27)⟩,⟨Z469,(R u57 Z2074 57),Z3452,Z4125⟩,⟨(R (R Z808 u78 78) u96 96),Z2383,Z3762,(R (R Z808 u78 78) u96 96)⟩,⟨(R u22 Z1089 22),(R u22 Z2760 22),Z3922,(R u22 Z1089 22)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u37 Z1876 37),(R (R Z3209 u122 122) u125 125),(R Z4054 u29 29)⟩,⟨Z529,(R (R Z2191 u44 44) u59 59),Z3534,Z4144⟩,⟨Z873,Z2486,Z3826,Z873⟩,⟨(R u22 Z1198 22),Z2796,Z3942,(R u22 Z1198 22)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1339 u89 89) u122 122),Z2902,Z3986⟩,⟨(R u71 Z366 71),(R u101 Z1933 101),Z3333,Z4091⟩,⟨Z644,(R u101 Z2304 101),Z3654,Z644⟩,⟨(R (R Z938 u23 23) u27 27),Z2594,Z3876,(R (R Z938 u23 23) u27 27)⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1678 1) 37),(R u123 (R u121 Z3028 121) 123),(R Z4022 u100 100)⟩,⟨(R u14 Z446 14),Z2023,Z3424,(R Z4110 u100 100)⟩,⟨(R u71 Z746 71),(R u14 Z2347 14),Z3718,(R u71 Z746 71)⟩,⟨Z1006,(R Z2696 u100 100),(R Z3906 u27 27),Z1006⟩⟩,⟨⟨Z161,(R Z1761 u100 100),(R u63 (R u57 Z3117 57) 63),(R Z4040 u27 27)⟩,⟨Z481,(R (R Z2138 u44 44) u58 58),Z3501,Z4129⟩,⟨(R u1 Z823 1),(R Z2404 u15 15),Z3776,(R u1 Z823 1)⟩,⟨(R (R u22 Z1100 22) u30 30),Z2767,Z3926,(R (R u22 Z1100 22) u30 30)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1891 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4058 u29 29)⟩,⟨(R (R Z571 u28 28) u44 44),(R Z2196 u59 59),Z3568,Z4149⟩,⟨Z879,(R u57 Z2497 57),Z3830,Z879⟩,⟨Z1215,Z2807,Z3947,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1495 u89 89) u95 95) u125 125),Z2908,Z3990⟩,⟨Z387,(R u101 Z1940 101),Z3351,Z4095⟩,⟨(R u14 Z665 14),Z2329,Z3665,(R u14 Z665 14)⟩,⟨Z948,(R (R Z2619 u52 52) u59 59),Z3880,Z948⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1724,(R u123 (R u121 Z3041 121) 123),Z4026⟩,⟨(R u14 Z452 14),Z2033,Z3432,Z4115⟩,⟨(R u32 (R u14 Z772 14) 32),Z2358,Z3724,(R u32 (R u14 Z772 14) 32)⟩,⟨(R Z1021 u92 92),(R u101 Z2729 101),Z3913,(R Z1021 u92 92)⟩⟩,⟨⟨Z181,Z1819,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4044 u27 27)⟩,⟨Z493,Z2154,Z3510,Z4135⟩,⟨(R u65 Z849 65),(R (R Z2458 u44 44) u64 64),Z3783,(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),(R u22 Z2772 22),Z3930,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1898 101),Z3307,(R Z4062 u29 29)⟩,⟨Z576,Z2259,Z3614,Z4154⟩,⟨Z884,(R (R Z2562 u52 52) u58 58),Z3858,Z884⟩,⟨(R u57 Z1244 57),Z2833,Z3951,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1547 u78 78) u86 86) u96 96),(R u57 Z2923 57),Z3994⟩,⟨(R u1 Z401 1),(R u37 (R u7 Z1973 7) 37),Z3384,Z4099⟩,⟨(R (R u14 Z675 14) u30 30),(R u14 Z2336 14),Z3696,(R (R u14 Z675 14) u30 30)⟩,⟨Z970,Z2677,Z3886,Z970⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1732,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4030⟩,⟨(R u14 Z457 14),Z2057,Z3439,Z4121⟩,⟨(R u32 Z777 32),Z2369,Z3758,(R u32 Z777 32)⟩,⟨Z1060,Z2753,Z3918,Z1060⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R Z1839 u44 44) u52 52),Z3200,(R Z4048 u27 27)⟩,⟨(R (R Z519 u15 15) u27 27),(R (R Z2167 u105 105) u122 122),Z3527,Z4140⟩,⟨Z866,Z2482,Z3789,Z866⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2784,Z3934,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1906 37),Z3317,Z4082⟩,⟨(R Z595 u92 92),Z2268,Z3618,Z4159⟩,⟨Z904,(R (R Z2567 u52 52) u58 58),Z3862,Z904⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2859,Z3955,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2899,(R Z3982 u27 27)⟩,⟨(R u7 Z344 7),(R u37 Z1912 37),Z3327,Z4088⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u37 Z2281 37),Z3645,(R (R (R Z625 u5 5) u15 15) u29 29)⟩,⟨(R Z913 u86 86),(R (R Z2591 u113 113) u122 122),Z3873,(R Z913 u86 86)⟩⟩,⟨⟨(R u65 Z70 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),(R Z4018 u29 29)⟩,⟨Z440,(R u101 (R u71 Z2000 71) 101),Z3395,(R Z4107 u100 100)⟩,⟨(R u71 Z736 71),(R u14 Z2344 14),Z3713,(R u71 Z736 71)⟩,⟨Z997,Z2688,Z3903,Z997⟩⟩,⟨⟨Z158,Z1756,(R u57 Z3110 57),(R Z4037 u27 27)⟩,⟨Z470,(R u57 Z2076 57),Z3454,Z4126⟩,⟨Z811,(R u63 Z2385 63),Z3763,Z811⟩,⟨(R u22 Z1092 22),(R u22 Z2762 22),Z3923,(R u22 Z1092 22)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R u37 (R Z1888 u5 5) 37),(R u63 Z3225 63),(R Z4055 u29 29)⟩,⟨Z541,(R (R Z2193 u44 44) u59 59),Z3563,Z4145⟩,⟨(R u22 Z875 22),Z2487,Z3827,(R u22 Z875 22)⟩,⟨(R u32 Z1199 32),(R Z2802 u86 86),(R Z3943 u27 27),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1340 u92 92) u122 122),Z2903,(R Z3987 u100 100)⟩,⟨(R u71 Z369 71),(R u101 Z1936 101),Z3335,Z4092⟩,⟨(R (R Z647 u69 69) u78 78),(R u101 Z2311 101),Z3656,(R (R Z647 u69 69) u78 78)⟩,⟨(R (R Z943 u23 23) u27 27),(R (R Z2615 u52 52) u59 59),Z3877,(R (R Z943 u23 23) u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 (R u65 Z1692 65) 101),(R u123 (R u121 Z3029 121) 123),Z4023⟩,⟨(R u14 Z447 14),Z2028,Z3425,(R Z4111 u100 100)⟩,⟨Z758,(R u14 Z2348 14),Z3719,Z758⟩,⟨(R Z1017 u92 92),(R Z2698 u100 100),(R Z3907 u29 29),(R Z1017 u92 92)⟩⟩,⟨⟨Z162,Z1773,Z3158,(R Z4041 u27 27)⟩,⟨Z482,(R (R Z2140 u44 44) u58 58),Z3503,Z4132⟩,⟨(R u1 Z825 1),(R Z2434 u127 127),Z3778,(R u1 Z825 1)⟩,⟨(R (R u22 Z1102 22) u30 30),(R u22 Z2768 22),Z3927,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1892 101),Z3301,(R Z4059 u29 29)⟩,⟨(R (R Z572 u28 28) u44 44),Z2250,Z3569,Z4150⟩,⟨(R u22 Z881 22),(R u57 Z2499 57),Z3832,(R u22 Z881 22)⟩,⟨Z1227,(R u63 Z2808 63),(R Z3948 u100 100),Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2909,Z3991⟩,⟨(R u1 Z389 1),Z1958,Z3353,Z4096⟩,⟨(R u14 Z667 14),Z2332,Z3670,(R u14 Z667 14)⟩,⟨Z952,(R Z2620 u59 59),Z3881,Z952⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1726,Z3052,Z4027⟩,⟨(R u14 Z453 14),Z2034,Z3433,Z4117⟩,⟨(R u14 Z773 14),Z2361,Z3737,(R u14 Z773 14)⟩,⟨(R Z1022 u92 92),(R u101 Z2736 101),Z3914,(R Z1022 u92 92)⟩⟩,⟨⟨Z184,Z1822,(R (R Z3183 u30 30) u58 58),(R Z4045 u27 27)⟩,⟨Z497,Z2158,Z3512,Z4136⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2460 u44 44) u64 64),Z3784,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1167 71),(R u22 Z2773 22),Z3931,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1899 101),(R (R Z3312 u96 96) u127 127),(R Z4063 u29 29)⟩,⟨Z581,Z2261,Z3615,Z4155⟩,⟨Z892,(R (R Z2563 u52 52) u58 58),Z3859,Z892⟩,⟨(R u57 Z1245 57),Z2836,Z3952,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1552 u78 78) u86 86) u96 96),(R u57 Z2924 57),Z3995⟩,⟨(R u1 Z402 1),(R u37 (R u7 Z1974 7) 37),Z3385,Z4100⟩,⟨(R (R u14 Z676 14) u30 30),(R u14 Z2339 14),Z3707,(R (R u14 Z676 14) u30 30)⟩,⟨(R Z991 u28 28),Z2680,Z3895,(R Z991 u28 28)⟩⟩,⟨⟨Z141,Z1734,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4031⟩,⟨(R u14 Z458 14),(R Z2059 u100 100),Z3443,Z4122⟩,⟨(R u32 Z778 32),Z2372,Z3759,(R u32 Z778 32)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2755,Z3919,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z1842 u44 44) u52 52),(R (R Z3205 u122 122) u125 125),(R Z4051 u29 29)⟩,⟨Z520,(R (R Z2168 u105 105) u122 122),Z3528,Z4141⟩,⟨Z868,Z2483,Z3791,Z868⟩,⟨(R u22 Z1195 22),Z2790,Z3935,(R u22 Z1195 22)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 Z1907 37),Z3319,Z4083⟩,⟨(R Z596 u92 92),(R Z2270 u100 100),Z3619,Z4160⟩,⟨Z905,Z2580,Z3863,Z905⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2880 u52 52) u64 64),Z3956,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
