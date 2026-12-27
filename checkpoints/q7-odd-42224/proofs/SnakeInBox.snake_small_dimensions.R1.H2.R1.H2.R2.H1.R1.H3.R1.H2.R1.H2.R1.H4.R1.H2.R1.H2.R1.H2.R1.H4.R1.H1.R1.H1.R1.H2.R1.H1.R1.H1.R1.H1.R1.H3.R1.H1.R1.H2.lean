import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2299601 : Store4 := (node (node (node (node (node (lf 57349) (lf 925745) (lf 16175128745) (lf 1105999)) (node (lf 5435957261) (lf 16912982202) (lf 2023603) (lf 123157516910646)) (node (lf 84122774184073) (lf 1695943) (lf 3482023) (lf 16913318012)) (node (lf 29139809902597) (lf 8389369947) (lf 3260747) (lf 29139809902597))) (node (node (lf 872488965) (lf 12550856883) (lf 16040960235) (lf 16912449543)) (node (lf 1677893651) (lf 1728707) (lf 140754200477880) (lf 14228676692)) (node (lf 1279072873855746060) (lf 14698586323) (lf 3326231) (lf 1279072873855746060)) (node (lf 96218610196643) (lf 53332690034775) (lf 3408225) (lf 96218610196643))) (node (node (lf 581639) (lf 846777897163456660) (lf 7584194637) (lf 98967321215016)) (node (lf 117110136283269) (lf 1630405) (lf 208915598770268) (lf 15033172047)) (node (lf 2214846489) (lf 52232775720983) (lf 3522857) (lf 2214846489)) (node (lf 7181033515) (lf 12986944728738600452128) (lf 3252619) (lf 7181033515))) (node (node (lf 139277) (lf 101717107875993) (lf 1080995317913600174) (lf 12080144436)) (node (lf 84023517438318590189256710) (lf 5436448837) (lf 141304224751841) (lf 123159664394326)) (node (lf 2886000675) (lf 66526426865689) (lf 3391803) (lf 2886000675)) (node (lf 11142328842871013457958) (lf 15772442787) (lf 3359103) (lf 11142328842871013457958)))) (node (node (node (lf 9518817198302440767492) (lf 1466419) (lf 1974501) (lf 14362001415)) (node (lf 3288604689) (lf 21475229728) (lf 1126035161941164210) (lf 136351656640566)) (node (lf 828750302635278472) (lf 62128917192781) (lf 3326217) (lf 828750302635278472)) (node (lf 6778298373) (lf 6241820749) (lf 3342673) (lf 6778298373))) (node (node (lf 4630618117) (lf 1482805) (lf 9224444023324234498218) (lf 102264782405656)) (node (lf 3556974613) (lf 55531042021381) (lf 8389615707) (lf 15033983072)) (node (lf 6375596055) (lf 8043744303020015894674) (lf 3195163) (lf 6375596055)) (node (lf 127005875298467) (lf 6510338079) (lf 3391845) (lf 127005875298467))) (node (node (lf 1630343) (lf 1396146124410372118) (lf 132507057873125) (lf 13087604776)) (node (lf 1237015) (lf 1613961) (lf 141304224522429) (lf 16107044943)) (node (lf 794657) (lf 999917328870719638) (lf 3440941) (lf 794657)) (node (lf 129205167022243) (lf 1153045214564942032) (lf 3449251) (lf 129205167022243))) (node (node (lf 253969) (lf 833265998702641304) (lf 1657386792662171696) (lf 117659824472116)) (node (lf 100615985504407) (lf 7315497029) (lf 141303889133792) (lf 136353804124246)) (node (lf 11476983971) (lf 6376104027) (lf 3440961) (lf 11476983971)) (node (lf 16040452267) (lf 1603336999258325028) (lf 3539327) (lf 16040452267)))) (node (node (node (lf 1597573) (lf 3557187603) (lf 16712081577) (lf 15301640199)) (node (lf 1812127763) (lf 21475229728) (lf 16577781975) (lf 12482895930)) (node (lf 3959644179) (lf 12396644407632502292496) (lf 3260687) (lf 3959644179)) (node (lf 99517145063557) (lf 139103322218715) (lf 3490135) (lf 99517145063557))) (node (node (lf 13221568645) (lf 169328347742228) (lf 68726792478821) (lf 116558433779736)) (node (lf 5704425477) (lf 15369674949) (lf 1007675) (lf 1884355)) (node (lf 10671579287) (lf 12544182333624451366932) (lf 3440925) (lf 10671579287)) (node (lf 1384489) (lf 123710025195735) (lf 3309935) (lf 1384489))) (node (node (lf 22541666164741) (lf 9076653869361651925158) (lf 139104396091597) (lf 117659019165736)) (node (lf 30238650343447) (lf 12175328519692063703106) (lf 1153060609606779068) (lf 16912449615)) (node (lf 6509830161) (lf 53332287348821) (lf 3424565) (lf 6509830161)) (node (lf 1351106279309082636) (lf 1153045214430625952) (lf 3187075) (lf 1351106279309082636))) (node (node (lf 1187975) (lf 1414197357163462698) (lf 1007699) (lf 136351522422836)) (node (lf 6715326495144419672198) (lf 15906480325) (lf 3219847) (lf 131956428636256)) (node (lf 1351717) (lf 14967070931) (lf 3547567) (lf 1351717)) (node (lf 1450033) (lf 15503777959) (lf 11275395112) (lf 1450033)))) (node (node (node (lf 1597587) (lf 12282405043) (lf 7449976939) (lf 16107044871)) (node (lf 10403111059) (lf 680003) (lf 25233924184) (lf 123157785346106)) (node (lf 1279039888104259596) (lf 5839167571) (lf 3424531) (lf 1279039888104259596)) (node (lf 30239321546787) (lf 139103322218701) (lf 3359067) (lf 30239321546787))) (node (node (lf 1105927) (lf 846777897163571364) (lf 62129722662989) (lf 15436283928)) (node (lf 117110136283283) (lf 8412670172895966150788) (lf 16980598971) (lf 16644595832)) (node (lf 14966579351) (lf 120960574963860) (lf 3309863) (lf 14966579351)) (node (lf 1333091880732491784) (lf 1843297) (lf 3457393) (lf 1333091880732491784))) (node (node (lf 10268844169) (lf 9076653868811560468630) (lf 7584211051) (lf 131952670539816)) (node (lf 47830836371475) (lf 1794243) (lf 25636585582) (lf 15436775508)) (node (lf 123156108132496) (lf 53332287348761) (lf 3424567) (lf 123156108132496)) (node (lf 3288719399) (lf 15504023779) (lf 3416479) (lf 3288719399))) (node (node (lf 1433735) (lf 9224227824150620029082) (lf 679987) (lf 13087719478)) (node (lf 10330573015638421454868) (lf 647239) (lf 3326211) (lf 136354743648356)) (node (lf 55528894275619) (lf 1810525) (lf 3227975) (lf 55528894275619)) (node (lf 401449) (lf 1892581) (lf 12214919222) (lf 401449))))) (node (node (node (node (lf 155653) (lf 3288670225) (lf 2040039) (lf 1695879)) (node (lf 2214731785) (lf 105015911309487) (lf 2056403) (lf 125356540198966)) (node (lf 720660063086346376) (lf 1827023) (lf 3547567) (lf 136355548954736)) (node (lf 55528894308389) (lf 6510321749) (lf 3342667) (lf 55528894308389))) (node (node (lf 1409359877) (lf 12282388643) (lf 15906726059) (lf 16912539772)) (node (lf 3556941843) (lf 1859779) (lf 2056315) (lf 14362001475)) (node (lf 2214846487) (lf 14295916691) (lf 3424537) (lf 2214846487)) (node (lf 100616656707747) (lf 6510338139) (lf 3440993) (lf 100616656707747))) (node (node (lf 1122439) (lf 1499191) (lf 8389501029) (lf 100066832859176)) (node (lf 810731505810817156) (lf 13356277897) (lf 141304224768221) (lf 15301640271)) (node (lf 6509830175) (lf 12617996333166656897094) (lf 3195179) (lf 6509830175)) (node (lf 3959775267) (lf 12986944728738332016672) (lf 3375481) (lf 3959775267))) (node (node (lf 5167521805) (lf 136901614297241) (lf 1974385) (lf 13087703092)) (node (lf 84023517546408279781031942) (lf 6241787981) (lf 141304224686305) (lf 125358687682646)) (node (lf 11208532131) (lf 66526963769369) (lf 3350935) (lf 11208532131)) (node (lf 11879702699) (lf 8634112179769926238370) (lf 3383707) (lf 11879702699)))) (node (node (node (lf 1106053) (lf 3691421747) (lf 2040037) (lf 14362402902)) (node (lf 82209907429036952849055752) (lf 2621488) (lf 16712130791) (lf 138550679928886)) (node (lf 828750302635262088) (lf 53331750395921) (lf 3162383) (lf 828750302635262088)) (node (lf 55528894275589) (lf 8389369941) (lf 3391829) (lf 55528894275589))) (node (node (lf 2483200005) (lf 1387137825643986964) (lf 1941613) (lf 10201096216)) (node (lf 5704458261) (lf 11953868503918561476612) (lf 8389615675) (lf 15301640259)) (node (lf 10551960966121102983190) (lf 1744981) (lf 3244315) (lf 10551960966121102983190)) (node (lf 127005875364007) (lf 6376087639) (lf 3457381) (lf 127005875364007))) (node (node (lf 1122313) (lf 170427993604118) (lf 139104396091627) (lf 11274936360)) (node (lf 17044108140563) (lf 114362498449544) (lf 139104127525053) (lf 16107823216)) (node (lf 2214797329) (lf 1108007568553951382) (lf 3457327) (lf 2214797329)) (node (lf 128654538793122) (lf 1013431976714698912) (lf 3473785) (lf 128654538793122))) (node (node (lf 385041) (lf 1116994424628641944) (lf 1657386792661942320) (lf 123157382692916)) (node (lf 118209782161559) (lf 5167947789) (lf 3162371) (lf 138552827412566)) (node (lf 15235080355) (lf 6241869851) (lf 3473729) (lf 15235080355)) (node (lf 12819226791) (lf 13134568224772871192612) (lf 10200743943) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 1974441) (lf 15301927012)) (node (lf 82814444134824463330082835) (lf 21475229728) (lf 16577781943) (lf 13893058618)) (node (lf 6107389979) (lf 12396716465226540220432) (lf 3293455) (lf 6107389979)) (node (lf 125906229436549) (lf 139103053766869) (lf 3539287) (lf 125906229436549))) (node (node (lf 11074183301) (lf 103915996995733) (lf 7315742821) (lf 117657945423896)) (node (lf 5704687637) (lf 14295801989) (lf 8255135803) (lf 16107044931)) (node (lf 12819095707) (lf 12544200348022960848916) (lf 3359007) (lf 12819095707)) (node (lf 26940786663461) (lf 123710025162911) (lf 3342703) (lf 26940786663461))) (node (node (lf 22541666230281) (lf 9076653869361651925142) (lf 139104127590605) (lf 123156577386536)) (node (lf 47830836387863) (lf 1695949) (lf 1139548160517701820) (lf 16913129596)) (node (lf 123705863954585) (lf 66526426882133) (lf 3473717) (lf 123705863954585)) (node (lf 1351139265060618276) (lf 1859683) (lf 3219847) (lf 1351139265060618276))) (node (node (lf 1302673) (lf 1414197357163462682) (lf 1007667) (lf 138550545711156)) (node (lf 7895918115861830975622) (lf 15906611405) (lf 3227907) (lf 136354475212896)) (node (lf 2751766563) (lf 16846151899) (lf 3178821) (lf 2751766563)) (node (lf 401455) (lf 9076870067985174806694) (lf 12080021511) (lf 401455)))) (node (node (node (lf 1597603) (lf 12550840499) (lf 7315742763) (lf 16107233392)) (node (lf 14161240211) (lf 811075) (lf 3080313) (lf 15436562490)) (node (lf 1279072873855795220) (lf 6107603027) (lf 3490067) (lf 1279072873855795220)) (node (lf 30239724216359) (lf 139103053717709) (lf 3277151) (lf 30239724216359))) (node (node (lf 73735) (lf 846777897163571348) (lf 7584194661) (lf 131951596797976)) (node (lf 99516071190661) (lf 1468216364241534982) (lf 2072701) (lf 16912449603)) (node (lf 14966841503) (lf 117112082825364) (lf 3326247) (lf 14966841503)) (node (lf 6789194545579406164104) (lf 53332690018385) (lf 3482023) (lf 6789194545579406164104))) (node (node (lf 11342651529) (lf 101717107974313) (lf 7584210991) (lf 136350717116456)) (node (lf 47832446984211) (lf 1925315) (lf 25636585566) (lf 131955623329876)) (node (lf 123156108083344) (lf 66526426882073) (lf 3506487) (lf 123156108083344)) (node (lf 7449485359) (lf 15772459235) (lf 3441021) (lf 7449485359))) (node (node (lf 1433759) (lf 9224218816401005428890) (lf 1666398938913718322) (lf 12214460470)) (node (lf 10330573011789929414664) (lf 778319) (lf 3350935) (lf 138553766936676)) (node (lf 3557105701) (lf 53332555817045) (lf 3162443) (lf 3557105701)) (node (lf 3288670225) (lf 15504023721) (lf 12483354682) (lf 3288670225))))) (node (node (node (node (lf 286725) (lf 7583703081) (lf 16711999657) (lf 14227767303)) (node (lf 3288473609) (lf 105015911309471) (lf 1859795) (lf 15436529718)) (node (lf 828750302635278484) (lf 1958095) (lf 3383707) (lf 138554572243056)) (node (lf 55528088969221) (lf 6510321741) (lf 3178833) (lf 55528088969221))) (node (node (lf 2483101701) (lf 12282388627) (lf 16040943787) (lf 92369177608216)) (node (lf 5704425491) (lf 1613893) (lf 1024123) (lf 14362894422)) (node (lf 2080595991) (lf 14698602707) (lf 3473689) (lf 2080595991)) (node (lf 127005875314855) (lf 6510338135) (lf 3490145) (lf 127005875314855))) (node (node (lf 1237127) (lf 170427993702438) (lf 7315693645) (lf 102265856147496)) (node (lf 954846693886673028) (lf 14027382921) (lf 139105067180221) (lf 1884239)) (node (lf 270361) (lf 12617996333166656897046) (lf 3309867) (lf 270361)) (node (lf 7181131819) (lf 12986944727638820388896) (lf 3408249) (lf 7181131819))) (node (node (lf 106501) (lf 101716973658265) (lf 62129856946225) (lf 12080242740)) (node (lf 100615582834835) (lf 5436448781) (lf 141303956250849) (lf 15436791894)) (node (lf 11476967587) (lf 12691900403601495457816) (lf 3375425) (lf 11476967587)) (node (lf 11745452199) (lf 1603340847750594628) (lf 3441023) (lf 11745452199)))) (node (node (node (lf 1204357) (lf 3959857203) (lf 1876137) (lf 15033171975)) (node (lf 10805715081) (lf 2621472) (lf 16712130775) (lf 12482797626)) (node (lf 1269787) (lf 62127843418129) (lf 3211535) (lf 1269787)) (node (lf 99517145063587) (lf 8389369933) (lf 3539285) (lf 99517145063587))) (node (node (lf 4630683653) (lf 169328347856932) (lf 62129722712165) (lf 13087473688)) (node (lf 46732801155093) (lf 11953940561512599404548) (lf 1007723) (lf 15302418532)) (node (lf 12819112095) (lf 12544200349672429731908) (lf 3277083) (lf 12819112095)) (node (lf 8486285992611741450374) (lf 6376054815) (lf 3211631) (lf 8486285992611741450374))) (node (node (lf 13745036271621) (lf 105015642742935) (lf 139104127639781) (lf 13892911144)) (node (lf 30238247673875) (lf 876621) (lf 1153060609606910172) (lf 16643981391)) (node (lf 53328528744465) (lf 1108003719927611542) (lf 3375413) (lf 53328528744465)) (node (lf 3288686629) (lf 1153045214564941984) (lf 3506553) (lf 3288686629))) (node (node (lf 647185) (lf 1116994424494424216) (lf 1657386792527724592) (lf 15436513332)) (node (lf 118209782145171) (lf 7315628109) (lf 3187075) (lf 125359358771296)) (node (lf 15235113123) (lf 104576584825608357357961242) (lf 3506497) (lf 15235113123)) (node (lf 16040452263) (lf 1603340847750348836) (lf 10201653272) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 3691405347) (lf 2039977) (lf 1884167)) (node (lf 10134659219) (lf 565315) (lf 16577650871) (lf 116560715481146)) (node (lf 10404369013426501148690) (lf 16175079633) (lf 3326223) (lf 10404369013426501148690)) (node (lf 1026913085091496068) (lf 123709890928845) (lf 3211609) (lf 1026913085091496068))) (node (node (lf 13221666949) (lf 103916265447573) (lf 8389501035) (lf 123155503644696)) (node (lf 99516071190675) (lf 125908377247941) (lf 16980599019) (lf 16107724912)) (node (lf 14966579355) (lf 12544200349672429617172) (lf 3211559) (lf 14966579355)) (node (lf 1333091880732508196) (lf 1008928926708908190) (lf 3375473) (lf 1333091880732508196))) (node (node (lf 9739988966106397196292) (lf 9076626847213796245654) (lf 1080994218402152652) (lf 125355600674856)) (node (lf 47832447000599) (lf 1679555) (lf 1153060608667254972) (lf 123159530176596)) (node (lf 123705863905425) (lf 48934106603545) (lf 3522869) (lf 123705863905425)) (node (lf 1351139265060618252) (lf 7181475939) (lf 3375485) (lf 1351139265060618252))) (node (node (lf 1433745) (lf 105016045559979) (lf 811091) (lf 102266795671606)) (node (lf 1253401) (lf 8707854109071898083468) (lf 3252619) (lf 15436906596)) (node (lf 29139809902627) (lf 14967070875) (lf 3227973) (lf 29139809902627)) (node (lf 3288719401) (lf 16175128805) (lf 12080701492) (lf 3288719401)))) (node (node (node (lf 873787397950718084) (lf 12148170915) (lf 7449960547) (lf 16643981319)) (node (lf 7748434236364146507923) (lf 1614019) (lf 25233924184) (lf 136351925076026)) (node (lf 1279072873855795212) (lf 5704933395) (lf 3211543) (lf 1279072873855795212)) (node (lf 10846892702916925472774) (lf 1135030266232520908) (lf 3318163) (lf 10846892702916925472774))) (node (node (lf 188423) (lf 828761849185206420) (lf 68727060930637) (lf 136349643374616)) (node (lf 117108257235077) (lf 15503909063) (lf 208915598884972) (lf 16913031292)) (node (lf 1318945) (lf 120960574849172) (lf 3424553) (lf 1318945)) (node (lf 1400875) (lf 12986944728738600517712) (lf 3539313) (lf 1400875))) (node (node (lf 1155085) (lf 101717107974297) (lf 7449960495) (lf 138549740404776)) (node (lf 47832447049751) (lf 1925339) (lf 25636487262) (lf 136353669906516)) (node (lf 1335331) (lf 66526963769429) (lf 3522871) (lf 1335331)) (node (lf 7449468971) (lf 15772475619) (lf 3473789) (lf 7449468971))) (node (node (lf 927837191354318982) (lf 139100906021045) (lf 2023651) (lf 116560447045686)) (node (lf 10330573015638421454856) (lf 909391) (lf 3416479) (lf 16108011632)) (node (lf 2751766533) (lf 6510321755) (lf 3195211) (lf 2751766533)) (node (lf 7583703081) (lf 16712081639) (lf 1105987) (lf 7583703081))))) (node (node (node (node (lf 548869) (lf 7583703057) (lf 1892521) (lf 14228185172)) (node (lf 5435957257) (lf 105015844126878) (lf 1728691) (lf 131953610063926)) (node (lf 828746454143238280) (lf 1712209) (lf 3211529) (lf 138555109113976)) (node (lf 6778429477) (lf 8389402717) (lf 3211601) (lf 6778429477))) (node (node (lf 4630585349) (lf 12550824099) (lf 15772442795) (lf 98966247473176)) (node (lf 1677893637) (lf 55531042086981) (lf 8389615723) (lf 15033172035)) (node (lf 6375596059) (lf 14430134419) (lf 3522841) (lf 6375596059)) (node (lf 100617059360931) (lf 53332690001951) (lf 3514795) (lf 100617059360931))) (node (node (lf 1368199) (lf 170427993702422) (lf 8389501005) (lf 11274838056)) (node (lf 954862087049461892) (lf 1630345) (lf 139105067049149) (lf 1884367)) (node (lf 270353) (lf 1108007568553951430) (lf 3391789) (lf 270353)) (node (lf 10994736881380318601250) (lf 141302345490653) (lf 3424633) (lf 10994736881380318601250))) (node (node (lf 630797) (lf 136901614280857) (lf 1657386792662171728) (lf 116560312827956)) (node (lf 118207768879251) (lf 6241755205) (lf 141304157569248) (lf 131955757547606)) (node (lf 15235063971) (lf 12691900407449987498008) (lf 3408193) (lf 15235063971)) (node (lf 12819226795) (lf 1603340847750594596) (lf 3506559) (lf 12819226795)))) (node (node (node (lf 1335429) (lf 3557187619) (lf 2040049) (lf 15033491552)) (node (lf 1543675923) (lf 21475229728) (lf 16712130743) (lf 13087752250)) (node (lf 3959676955) (lf 62128917192721) (lf 3244303) (lf 3959676955)) (node (lf 125906229436579) (lf 123709890978005) (lf 3359063) (lf 125906229436579))) (node (node (lf 4630814725) (lf 169328347856916) (lf 68727060930667) (lf 10201194520)) (node (lf 3556941829) (lf 14295867589) (lf 1007707) (lf 1884227)) (node (lf 14966595743) (lf 12544200349672429731860) (lf 3391773) (lf 14966595743)) (node (lf 8486322024707362447494) (lf 105784551419033653416149022) (lf 3285391) (lf 8486322024707362447494))) (node (node (lf 22541129293829) (lf 7010591510958326464662) (lf 139104396091621) (lf 116559507521576)) (node (lf 47830433718291) (lf 876635) (lf 1153060609606910140) (lf 16644694136)) (node (lf 6509830169) (lf 1108007568553853078) (lf 3391797) (lf 6509830169)) (node (lf 7315267627) (lf 1153045214564843680) (lf 3539321) (lf 7315267627))) (node (node (lf 9961593105864873607174) (lf 1531963) (lf 1007715) (lf 131953475846196)) (node (lf 118209782210711) (lf 14832738501) (lf 3195139) (lf 15436873824)) (node (lf 8338730055520019054755) (lf 14967087323) (lf 3522881) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 1062975421309026468) (lf 11274616839) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 1925227) (lf 1884295)) (node (lf 10403094675) (lf 581699) (lf 2039929) (lf 117660227125306)) (node (lf 119857371898002) (lf 1728595) (lf 3457297) (lf 119857371898002)) (node (lf 1368103) (lf 139103322218709) (lf 3227993) (lf 1368103))) (node (node (lf 13221798021) (lf 103915996881045) (lf 68727060930661) (lf 125354526933016)) (node (lf 117108257235091) (lf 125908377182341) (lf 16980599003) (lf 16643981379)) (node (lf 12819095703) (lf 120960574963908) (lf 3227943) (lf 12819095703)) (node (lf 1333091880732508168) (lf 1004422578034032798) (lf 3441009) (lf 1333091880732508168))) (node (node (lf 10268778629) (lf 9076653869361651826838) (lf 1957999) (lf 15436415016)) (node (lf 30238650327059) (lf 1925325) (lf 210014909087838) (lf 125358553464916)) (node (lf 123156108132504) (lf 66526963769431) (lf 3359031) (lf 123156108132504)) (node (lf 1351139265060569100) (lf 6778806307) (lf 3391869) (lf 1351139265060569100))) (node (node (lf 1302663) (lf 9224227824150620029098) (lf 811059) (lf 12214362166)) (node (lf 48929945346057) (lf 663631) (lf 3285391) (lf 131956697071716)) (node (lf 55528088969251) (lf 14698569883) (lf 3342661) (lf 55528088969251)) (node (lf 7583703087) (lf 16711999717) (lf 12214255623) (lf 7583703087)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 7449960491) (lf 16644104312)) (node (lf 1220629) (lf 1630403) (lf 25233924184) (lf 14227767363)) (node (lf 1279072873453092876) (lf 14430150867) (lf 3277079) (lf 1279072873453092876)) (node (lf 10846928735012479320070) (lf 1826911) (lf 3375457) (lf 10846928735012479320070))) (node (node (lf 319495) (lf 846776247694688404) (lf 8389533805) (lf 138548666662936)) (node (lf 117110136316053) (lf 8486466157489704943750) (lf 208915598884956) (lf 14228774996)) (node (lf 270367) (lf 1761367) (lf 3457321) (lf 270367)) (node (lf 3959808043) (lf 12986944728738600517664) (lf 3359091) (lf 3959808043))) (node (node (lf 1140957189) (lf 136901614297269) (lf 13503521126143666798638) (lf 100067638165556)) (node (lf 84022336846697872777953286) (lf 1053962173398220994) (lf 141304224751857) (lf 138552693194836)) (node (lf 2617548835) (lf 53332287332377) (lf 3359035) (lf 2617548835)) (node (lf 7449468967) (lf 15504007331) (lf 3539325) (lf 7449468967))) (node (node (lf 1187857) (lf 12685099188) (lf 2023635) (lf 117659958689846)) (node (lf 10330573015638421438472) (lf 1712335) (lf 3449251) (lf 16644882552)) (node (lf 6778331173) (lf 6241869909) (lf 3244363) (lf 6778331173)) (node (lf 401425) (lf 1974503) (lf 1597575) (lf 401425))))))
set_option maxRecDepth 524288 in
private def p2299601 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa8419443e385460f8a1dbc303076d0dd618183748a23144403742bf80120afc28e44ef89de00222afc5e30abd15f623b83e688f7178c23d42d185a2117c2be85d30b591ef63b385c28f77125407782528a7f14fc117469381d60d222fdc6930bf51ee602d810a8f6f060c37b47b588ae119a1a7c45707e50d261a4847f069d1ece25284be8f63124415e834e8b5f13b42b945118b5e144234cc35d06c218d234bc699074a1a5a3d7c2bd068d1cee39d849c80d70c641a9806b09391eb618c832e8f3f061c0bd86548baf12942eb84be8f3b03241a545fb8bf601f23ccc0c9073e0d2a3cbc4a509b513ae2e884eb001115d62e0857480d701ac196458b869a0d3c19283b48b0312742e285d90b1602cc29f85808b07160c168479589421e3620784e68ec7097c3b1477b88fe0cda38cc31f0671037e12a825303d6037a2ebc5d70e3212723bcc73509391ce611e848706750dae1b583e68513084c14487390a4d1d76238832e8b57082c11640d181a2033427a453f88f20cba293c0d5048d0dae1b585aa8a47172429145038a06149a286c50d00dd1406280853e8e9f01bc2c285d10a1514f62e4853c8e6306e414887310a7915fe2bf82d08e8b03ac1a6471786be053c07c4713815a0cc22c0c581093905f60be81b88bbb120c28245c784aa03242d4c0f905121cc4291415582a605522c7c0eb04a9160638b822e8af712f43a0828a849300f401f82488aaf0f9c23784bc8aa311cc3c6454f8e2e08b22a4c0ad0461151e2f1858e8a630ec41e4452f87620c941a3452d817a0cea282c2af066d13b6276857b05a113fe07582bd06991186106822c857f174c27741e9880e0afa0adc4a50979055e210846103de07a413b407382ae01cc0ad441d883210741f24375826a0dd41da44fd896209c227bc47309b513c633881830df10bfe23984be85e315f416840858e9e1272041c35d093900861d284da800300040428083004600843cb811885a7121419c42b986ae1272000c04f010a00040f180830f55078e32d81a18806195a026c43b08d9012e2ec852e804b1e3c1184001809a00042038638803f0bc417784cc800f08c43bc854e8003001c00084070cd9000600084070c2d000620386b10192012c1328109004e008c0128083010a021c20d8407081a1e4c2788153020e02d403f801f0eba00743898001057201f40d081bb03c605bc1e983e90ef216a215cc2d305fe0c0415c82ca8003000436b4069857a12441a64005894a110c25e40038e8a0fb2000c085010601340348025004600840018001000913c6377877b0db1001614985670ad213f427f85470f32171c0e8879d0f3e001220dc407082a1bfa1b5c5bb0bb9068e0d1822304a9095e240825681bf04b403e406d8bb216a2003c795010a020c026806d00d200940118021000e000c00082310a9a154428284ff0aae14c42a4812103ae07441b582ed08360b44002858109e213dc28e852d01be1e9c08a47a9831a08e23d3c21304891dee3d4838306ba1dea3cac795010a020c01280210f4d1eae24d874f8e660a422b7c56f0e9e126a3d4c38306ba0cd23d3c28903a21e962b387a38bb2151a3d0c21f016a08ea3bdc3c50ef6162a3a2c7450b511e7e278851d01c108ae144822b0f1f1c542b34543816e041a294c5d30a8501ae39385c4800b01ac00285430f1e14a23cac06b009e00043ca80850106008c01080050512159c27e852f02420dac29484f10a6a0672350c6a100391e761a9849c8d7f181c35f807c8f370c541e8468f8d1e17ec00e47998a5e151c09082ed03ad1e560428083004600843ca81210f2f1de42974795810a020c012802105da075c2a3877989fa1de23c9c0bf020d1e4613382650cb51e3e1678113038d14a62be852900da01a40038003022a0714168478d8ee20a2a3c5c25f091e12823c4c7670b3d1e1e24684a08f0b01bc168850d0ba615f21cec2dd07391e0e1288255026e03ca3b2c7650aad1e061cb83388eff15b42d2c5a70b491df61df85d70ef717642d047798ace0a4a3bbc31f06991dd60a2828c8b6b1d9c2da4773843e02e411d45e18eca17823b8c4d90eaf1d5c2f047598ade1d6426d455d8a0615723b7c201051d1db61a8876b870605241df476982920a3a3b3c5e30bc11d96282856505191d8e10c82528ec312e4244475f8b92171a3aec21f043a00723adc3a5077d1d6628185e88ab317242ac47578bc615922aac5030aa91d5618f83468b7f02dc19183388a2b0e2c25f415582aa01f223dc5bf08f513ee03784fb0a291d4e0bd822c8ea3061c116474f8a06173a0e7c271097a073c145474d830608b23a5c14f0519176e39085da8e93083411747478e820a323a2c5d90acd1d0e14684bf0e83159c39fc5d90bad1cf613184a08e771cdc2e147398aca1cde2f185568e6b0a34399c5c70e6317242b4472f8242046c0328111021e13d6004806f09de174c28644f3801213d4279472d8b7616aa395c20b045d1ca6281856e8e4f17642c5472580120b4427985c10afd1c8e1cb84cc8e4313fc2a8471f897a1c7624d871b8bae1c662ec85c48e2f171438ac5d90a9d1c4e0c6819100391c460b281cb05b70b6c00e43a781ba0e9c1a28479048d0e86184838507890df61be83a1077d18ce1ab83630c651c3e15883368e1b19fc1ab86808e171c0c384c2010515) (ReplayFast.packedGroup 6 0xafc071442d85fa0bec26b43cd89620d3e1d484da85eb11b423483090a350836258814d88b61362087c2a909dd00a601481e28197193406540cd832e0d3a065c01100360064180402980520ab438340c58bc2171a014c0cd018a1a7401481f90ce2083431e86dd015a1ab411740a188b210b4234402980521c0c040c3ff0dfd017636784d509a2112c22884b70d2100a6040869d0d9e18f436e80a1096a12dc3488029098a08143ba86ff0ace15ac3d1806d0a1e0fe437c843b02fe11b40eb805d07d900a636e863d0d3a020405084b50d9e12dc34884a309aa10ac22986f902fe07f430e86b70d4a159c2b487a300da14f40eb81d307da0f9c0da81c3037e00a423b819f0a2e142c29a40a18d120864366861d0d6e13342158205028a02ac14985670ad215ac02587a30a7a143c05086f902fe11a40fd81d703a606d40ef8067038607140cf872f0a6a0dfc17840a1828a13343678453089a1a4437f8205052615943b387d707b2122419283710dd2171c1e686f281031a7431e86dd01021c0c27186f30d4a15942b385690ada1d9c02585230b4a171c1af814f01560e0c38b814d023604841e2810f0222019c18980e30a42162202ec05d054a0c1c17a40818c7a1a74366861d0dba1adc10287d90df21a9421d817f0ace15a42b5856d0f4601b429e850f03ae074c1f383ed036a11b404081c3037e11dc23a82a9033e14d429c84ef00de028406547dd8b6a11a23edc1bd03a91f661fc86fe8faf124c37f40c5818a181a2d7c5af0555031633187d30189142e08884ee81970444065850a8fab1f443a447d383f21f4a07dc03d007603ea3e9c0ad028a1f3a3e8c78f05191af635e834c8f9f05ec00347cd881e19ba3e5c2930f8315943b385c6818b031406687c10d191f26102828a8f8f05fc1f347c584a2095409b87c3812a03ca3e0c78b0f7f100c33640c589be031439247638e521a92392c4030df9031606680c48d7b03bc1818346818b0314245848f0d09031633180c50d191ae60f581ac8b8f12c401040c5840a1384201866d04be086420586bd02e21ae411e814f06be027c14985c70ad2148c38b80c904a607ac0d68017001e031235ec66d0432097c10284e10d4a15a4291853d036a065c12a80c90dde02ac38b46b982fe1bb235ac25f043208e2358c0210cfd146e22c82f085770c1428d82ba8d230044348462d87460ea43c2414d80a6053407f41fb83f601840eb40f788b21c92066c0cd0d3a084c31e86dd0d4a15942b487370ece148c29386e90dfe051405580f701f20af4064862d06911ab638a856705151a5638a85670d49192635286298ace1c543a9460380de16c422f41c186121e12066c1c10d2a18a432480cc8383198c35285650ece1cdc25885ad09b20bf435285650ad214f40fc840303821abc30146978d2e13da354c485068d145e0fc828b04e6145c2b346a583f20a2a350c4030ddd03460cd80d08d23006c00c85908c07014c02882130e6e091430180d183320342346c4030d09192632486798c7a198e20186388c9303dc319c69d0c1f100c34d40f783f2051414985690a7a15943b3873706aa03dc37486ff057a18b430783488c5b0e7c219c4b109b50ab6201870081ef16b407b81c18806102c0dc817f0de90336055814503f20a4c2b4852301f203fc02980510076159c39387a30aca1cdc31980cd042a18b2066c6910d1a03340fc80ab01a213cc275819b0ae6091423c832f06620e241bf82ad0afe05fc0e0843303a518ce0a280ab03f20a4c2b4852301fe014c02880f90aca1cdc10986030c5a100c36286af01a118b60cc82448c1f03242d6460788061b62301c213033609122ffc64b0c8e13d22f1c483067110be0fb842f0f0915862cb835b0ac117662ce83630b2d174e31986e106b618d22e8c3db09111726107821109e5170632a84370cb116ee241833a8b73082c12345a78416091200ec61b00391676307859c8b33188c2cc45978bda165a2c8c61f0b2115e62fc85788ae317d42b845638c0e1a822b0c60b0ac5152e30b85608a83184c2a543018be215020f4c30103d10b7e30182de853f012414f42bb85f20a5c15d42df8bfe0b7a00dc01b05bd004600882de8033006416f401d8d6a00722cec6a90039166635e801c8b2f18b400e45918d7200722bcc679003915c6331801c8ac71a9400e45618d6200722a5c6ad00391506324801c85b30b6400e429f853e0072150c2a100390b5616a801c853b0a7400e42a385460072004c563001114ee2b1853a8a43158c29045098ac61422037c59d00dd14de2e085968a67170429b451b8b8215e2178c5d305e113be2e984ee89f3174427c45198ae21502049c5c90125145e2ec85608a17169c28545138b4e16420f0c5bb03c1022e2dd808a8a1f16ec2dc436d8bc60db2095c5e302550db62cc836c83c3152c0f0412b8a6604aa049c5190125142e28d80928117145c045406f8a2601ba27cc50b00dd0c16287806e801313e400440d1807a0342168c2fd05a1055e182815683d30a7c0f445ad8426091a0cfc03f033d067601f819c86270bdc18942ad852a0ab222fc2fd08bd0ebe17d83ae85570a5415540558076015215dc04105750c4617b831081c700f407140e1807a03821dac48f0ec503ce02280f281e3011407841af808e06ba0d6c04703590c0e18183b48653)) (q (ReplayFast.packedGroup 6 0x13b20f4c1e907e516761cd859c90eb0c9c244477d844a1df22cec0190022006c2ce42b5856e0ad4439c2df10e3006400d829c90df006400d80110a9521b61cb880c8f0706a43c1486b85660cf241dc223107521a602280490699093e0228047049d219e21082de8d8f0804402458b8d8e162a008c6c700210066363801880371b1c00d40df8d8e037a0aac6c702a901f6363807c90cb0dd41a54863815a1c5a430c39307361a422ffc4b5096e1a4201ac6ff0dd21a241b886dd00d20af404a80450eaa17fc1b9836f09120cdc19c80350fe11b2e0bd80a90d95217e37f885d87f21be2365c14f03f2001a12ac22104a902561ef8485057a01a43aa85ff008a0dbc04a46c78d8e1b2a2acc3a50ab11d2627084a08d9f02cc3a446cb8d9e1b2c42dc49b10b3173c394870889eb057c27a430d861a11b23efc43d071a13022e4c4bb0501127e2e48230868b1f7c24f4317862e0d12363c4030d8d215e21b84a690ab1e3c2d5485381ca0952428c21904ba08ea427c47d02dd212e13e823a8d531aa41f9471b8e36126a365c84b0d95093612683f2909b0514144484b87fe1b1a424c28b0e820012423c49b0dfd21163c7872a908711cc12247998dea060c3364771894a1dc43e4458f8e6e1d9c2dc879909b513b624782630b1d135e27684d68a9f126c105854e8f6f19643db866e90831be438184370e0d20fe32982050de1208e25280208d631ac434048118c6a1f860548145000d0e76145878f0e990bce26782f309a10b5e16b839c8b9302bc2e4471b8e3600120f3c21d0fc1060609b825102de079c1434175830205d427944ff892a13fa1f0c31f0f01089e1f0822685eb0e9417a442f840e10ba0a6c42d0299203e1d288108fe70bf440741c185ee07023f7c03f10451af601e87ee8c5b0bec3164095890a0252275c29509d517fe24a86bc896717bc2ff40df9062037a15fc4b3057d1d1624a8744844f089c3f946918d9e1a420f4c04903d120f605d819104791d963b285a6832b065411f43718dba0c7c374413b82760dc4181483b844a16423c1c8310f05025619b8339006a02541514839813e201a2dbc3a50b6d04de12a813704a120de1918835090e08f241ac18d03220a82419c73f06f21302418c045008e0952417c1a504a903ce21f815a81330264079480782920e0c40347a9843a1ea2416c4b9043609f413c482b8dbe137c36d482986720cdc05c829c869f0d3c2864807900e0efa098c5d5097d03ce09880f28fa3088c0d482548e870e1c25281490e851ef63e882308efb088c14f4573816602a43184257874a052425283870ef9093e12b824e88a71ef424e444d8d9e1134229869089531b3c228844b0d210f5e1ea83d686d70dac0024381870212a2275c4eb0ae60aaa2c0c35d070616020c5c3e705d20aaa0bcc17903161724277822f814608ba413c22d08ee0fa22bdc2bd0fe9129e252857a886b129c21a47e98ece1fa2412c43f0ab5208e0cd819909e91e2626d8789077d03c618f848d03ca1ddc078813906720dbc18147dd8fba13622aec20b0e5215542ae8823051512a625484be904709140d9822c8e7b123c39e457d8afa08b2217c1f7085e1e1425384bc901f116c22c87848efb1df425f44318862056a403c8070b41203618f870e90130d2c12a81eb02760a1a3ddc18303691796158833c8b6f20341a145a3870e1eca2adc74702b503c61a683470272025407843bd90121d2a17ac5690b4616dc2f2829109ba00840a1815108b61164257878505ea070417683bc8ab3156c2ac85130bca203a2c5c349069a162c243813b0f75208605f8338903b12b440e481f863e0cda40ec4af0f09206e1ee8488806302f419d8031020d20661c98338902f0acc19b452d856614b20e0c30f038120560fc8730902707e4149481186b21d2c2b285470ece203e1a2880d88e200823bfc77f0521202e0a480b3052620263c7822e8e9b082c3a648078e4e0cba402c14f0521200e25a84ce9003099c25047ff872e13842684739891e086412f823b099212822ddc23d0e72087c10e85ba8ffb0c8c158833a8ff7121c19c45bb856e0a72063c0c7020d0796246875482d307940b481ca814f16ec17785e280a3014405380fe8ff311cc26c47f78432097412a47f5892a03ac3bb47f3839205ba3f8c223044a0a723f7c0d3019e13d23f6c215042e13ba2edc437030612f42ed822c8fd703b419380688f5b0d543d642bf82260afa3f4c39f0f2d1ef63de84da83b7076c16847e787f21bf21ebc57f07ae13ca0a6c14d0f09175e1c585d68fcb07d414547e38b8a1cfc28a4435886a12f222ec45d09b11f8610f85788c9b09242fb44d78b0a0c4207dc0fb09ae1e12014c64d0052189426a864e8fbf1ccc145417d80a205f20b9c173033206d2068c24501a2091a0c2c051030a06e23a7c74f06211b4e369801b002200642cc4763873e136a397c363093e053c39a46ad840a1a761b0814501091936290802885eb11b417a830f0a19178628d849c8a73052414645218936146e3b185ce86f70dec1df40fd807a00ec07e451785ee0bf423542e385c60b8419a433185420a8c24442e7865e0b9c198450b89de14d226bc299052a0cc20a5c053029603fa26ac361098b127423ac5cf06db1ca43ba4141828204a407c431b86360da419742bf86360dec1d1836c81c7) (q (ReplayFast.packedGroup 6 0xe941a8827503ea1dfa09dc87f0292171c35486dd07060c9c38386e90d4a159409d839f0e6504ee3b3873709b613dc37f84a30962091c31980c904fa04ea0fac20503ea0e0c0a4876b0f12167c2d08471095a12bc3b3872709ba0cb415382d08e6b21fc3ec404f809e022a399c5430dfd1aa636e86710d4702cc326c845051919263a186de8b8f001c0a486890cfa09e404144e9895213a22cec1ff0521162e240854e8af7063c0c985908a871d9c39b85428a9f0824243879d048d150e15e87b106eb03241ba450784161922066c39f090a13dc26e80cd04890dd6248824b048e065c23984f709b20e7c22b86a882771ec40348375090e04ea043c0870789139e1c9859c89bf086c25c88791095128613382c689331cd404143bf81661caa193c7470f650a7e05880a50fde0a7a01fc03d007e092a0a8c65b0ca219741d28150849300f42ac824885931e7c2a742c78436212a0a8c4a508a503960a880e48587086c3b0429f8fda0912072c45309ee1374256864d05fa180a02bc50700a9001e003841500ad031e10c826100b603940d14057800e016c0638219000e098407281a3080e015a0d1c0bf020e08f441e8045031a20d414e833a80af001c0638057092a1bbc13080e50dca068c1618499053e1b62161c1a3074a086413080ed0dba08f418c8838853f17342d28275874a1db202bc00704c2031c07280570dde1b941d281a30dfe1b6413a849883470d5c1a886dc80af09840758057077e068c14f42758b9a16943b64181830209d40b740e5816a039408340c7800e10540038407018d09460c38230818f1bbc00384070dfe1da406384950dc908be39a849a82d7010c08340c7818e1bfc3998886818f001c13080eb00b6068c06387530dfd031e075831f0a861fd203ac045008e01dc03c824f04aa0a1a018c4e70941001e01886a1000d00c6003848f04c612843c680070062031c2478263043220c405f8739109608f419e8339006e0c8c150816304a201d4164810a818f001c24782630062128425d80c70c1e12c4201816b0dca0e9401085e90bce1ca42d28149051e1db43278205105505ae13180eb0b160ed416380750211031e10c848f04c6222443d827d0972031c00b86b502ce05942bd4031800e1cf43c680070806195c00383270062100c336840b0e7a137c37283a502d61edc0a480b7851a15942b38767016d05ae1d282050f32052411782930bd2159c05bc71509ee08b2018c26301d60c7c1618031016e05ac3a244e787fa139a193c007064e098c2478794864f001c20185c70cda1b6437283a506a20c9a2e3c26301d6031c02b858b0c1e027c1638109027a1f54336458b891e098c1dfc0eb0b15001e00383878de61484329429f81760a7a003c6a30dfe196c00383bf11161ba412e8219017e08ec3be870702920e1c0fc828f0ace1cfc2608005087e1be41fa8702877f222c37483a50dba05241c18351077e167c3b385c70c66222441187069117097410c80eb011a1f44432488984ba0864249887b04fa12e411c8017001e0f7c0b288890af7122413d832986ee0ca2003c6a30dfe196c2bd80068b47222c2d1457b911a15ec374488d874a113c33844f1874a19c427b822d07f213c2445c7e50bbd001e35180070cb500960bd80250d49001e00386dc9113124c075858b0fa20a7a443c2b90dc91d4e3a986d8910b173c24d48838e66126a3abc7570a711a8e43f86a310fe195c39980830af6193a43fc1e9093509e643f85ce845f155439486150d5e1b14117413b827609e2404c5cf0fcb1ca42aa822f8fca05d60ba8211045d1f963f282f90519015e24a80eb0b16023402b81068e8b1254075831f0e8a2024129416b8972088424a80eb063e0954418833102d61d82351c7690ca1069e3a385a2818f088424a80eb0d4609541298017001e069c0b1828500b2031c440c27d04711df60a487ca81bf0d74151405780ae1df2046c49501d6041c082808d01bd21fe394881285d30ba427542c381d60b0a3c7c18308c10b0e24a8777063e04be1a5833906760dbc1618303025e040a3b4c1490e6a0ae2003c0070ce10dee1d1837a8e8b121c3be8744825b1e3c1464075825a01d414347538b0219b235cc38b0f651a8e11082550d72094a29fc7150e4e14fa227c1f9051615942b387670e2a13dc3a94297852e0a6435183a506850bd626984d1089e13a2151c73309390166021805883df081417a41e98b9e1ca43b44137892606943fb80e501d6086412e813704a220c4428823d04fa06340c88287054607bc0f4487d870210d44098583027e051c27d44ed871613b243dc25d043220c413e84b910a221e605a80bb06610be609f8147060905d60ba849e85770be415d45b78ece151c14b85b70d45127e24f822c8ed307e43b447338e6614e23e8c4930fa1050e0a183be8f9709f431981f90f95219605a80bb0b21201e3e4878f8f1e11823e7c7c10a710c9e18c8806844b07e43e7400783f205ec0a480b3000d03b60c681910b210276112832701da219404e483b8f5208ec41d8238903712d440d4783802e1e0a3fac0eb0fea00c414f48078166201a43bc3df07e520ee01985908a0320ec2c881a904a107de0fb828a82b30e54348407580ea056202cc05900f9076e20c81da89db1cfc3d941b78a0206da1f8c0eb063e1fd401883f10efa) (ReplayFast.packedGroup 6 0x156a031c31f00d1017e1c5871d0f65013e145828d03ee022409f808a8003000401384070ddd001e19088188003009c20a800111060bba000c027082a018c00080bf004e0994163805f000e013c02d87930216032409e828d0aca1cdc3b382470b5a1a5a02fc0bf063e0cec02f80a309020874434852d0539028e132805b0345013e13280bf0d12013c33a81490962028c33f870d0d620e942f3878900b61e4c289837901920c5c19c40a384ca0c7c02d87930a5a039c0f381a280c7001c00080630cbe0524051828d0cd2159418f8150814719c42f986610cca0cca031c027082a041c05188830d9a1adc30e86e9074a05243e785390eca15942b387370ece012c38a85b90042137406d80dd095a12bc0ef80b70e56057c05784ef09e61434295857f022a0e14031811c81470384083800101ea220c35b861d029214e43b285670e2a0cfc19585ab0e56057c05180af09de16541b240e1820e082c00080e1054609d436686b70dd20e9409d80dd029214e43b285650ada1d9c2d2802109ba0df41e184ad064d038607a833f063e0a8c35b861d02921d9429c85650e6e16e42b685a50ace1c542d5872b02be00ac04f80a309de0ce428e8379025e0382083c00711061a22045c50d060a05e424f400181160004324408b81161054013408b8002037c1774085880a1b62000c027082a000444186dc80030214083802701ea050c13e80df0d9a1adc30e8633029212c410987cf0a7215942b587370abe1d9c15f85ad04e613f41e68111037e070c0e280e10a3a147c17884ef0a22019c185800103fe022a0a1c26501be03b2083c10701be19c2083c0850b02041a097c3a9028503b63d48865048208ec10f80ec820f052435440e585fa0bec26e4085800e1a34003867d004e1a241ae8149010a0804065c4130d0d017e13280b501ce016c083404f84ca09f410d87a9109620f405a8578806f081442b40318d4a13b42b34027804e1a841c380278062009c16b4031804e032c01b8743006100de0038027064a082c3148538804f001c0278643004e032c01b865100be190412487cf0c1d017e1d286430bde191c32581490a721d942b285670ada1cdc3b387150b4a16e401084dd01b6037425684af03be16ac395815f005613cc259857f070a0c2c1e04037806e04bc320404f81ca032c013800703de013c30787cf0299013e12486690cbe17cc3308665074a14e42b2856b0ada052439b87670b4a13dc01084dd0f9a091412384ad095e116c102819901b603740e083c1070a1fcc2bf84f300be013a124c0bf094107be28381ee826709dc099827a83df0394003867f03d30e9422740e58196009c0728037891a0c7c43480bf04ce200438c833b099209043b9823b006e087414e40e5804e0c7c00380e50cbe14e42b281518e6e1d9c187866c81cb001c01380cb0a0e0392097c48d063e052414685650ace1cdc38a85b90e56032404f812f06990396342844f073e0af40f240cb800e032c0f4815101ca1c1c37487571045039612b80e50e861baa072c3a506ae0ae422985c30ebe11cc25287370a8e1d9c2db824504921b441d3819b066607bc07242578d1619fc386825683d3032c0f482c90c96191c2f7865b0ca20524199c357074a0ae422985c30b9a11cc25684af0e6e151c3b385a5048a0e9c26e83c3064f077c19342c983d2032c164802711061ba433887cf0c6605243e580bf074a187435b86cd09721a942b2856d0e6e1694199876706f2218401084dd09ee0f0420b84af048e091406e819b064d0cce19c84d109a60c8427443278382117c16885b3061613ea0f4c0cb000e190c003867f0d1207a415c42d78e861972065c0cb004e0b2416b42ef8e861c1a16bc31f0e8619cc38080bf09220ce419d82d705de1b4c1b787ae861f01a415e83748197009c164830f0c820c7c05f833907260e6c065833b0cae124440d821f043a0acc180430f804e0b240038521063e1a2433880bf0672218437f849107ba206c1618633096214e42b287370ece1d8c2a741518cb619441ab81508593001c18786430cb6195c1fc82c8861f0c3c0038327045205242ae828d0b9e17a42b3871509361ba427886fe864f1a242fb86770cf619fc40482b8864b17dc33b867b0b461a2a187c027063e001c187864302920a342b287370b7203240348656861f001c28386890bee19dc33d83098fca22120d9c325002e137a09dc5590b71009e09d80270341069e3f9881d09b1013626e84db095e1fca013c13b02920d44013804d034e1b7a026c14907061a8c1938030804f181c013840f0e4a0e0c026414d88061b92026c149040a0a442b685a50ad6143c2b287670e6e100c357840b0dea02840a683bb0099053601f83a907460e841e2830f038205340cd8842804f181c207872503660e0c0a480f5040a0a442b285670ad215b43b387270a7a169426e84db07820bf422c8471096212bc18783090c1e1efc133821b04fa212c11c809f02e20ccc0dc8295004e160c284805483670524105880b016e06cc3b2435186a204ea192c4b9043609f426f823902ce0594244827704f60c94099c133022d0d46003868c80631c0424586730e02099c018432d8aba17a43cb410f82fe10ec0b9810f07d909d612486088277052409d864f0932196a0fac7f9048904ee0a4887f0d6e1b7439a86f90276)))) (q (q (ReplayFast.packedGroup 6 0xbe4032838901620482052c0ad08c61c2a049c0ad10be020c1dc805480af1c242b4875f09361c242b3871500b202b434483bf00ad01863b3873708b6066c0fa405788c61c242b28737015a016434481050ce209f407681a90dfe081410d86b70c3a1d9c072856b0a1e15a429e856700da1e8c02584b901060184097813f021a03743748093013e0294058823f02e2035c37c810f00ae06e206bc49107b221d42bd40938d6e187429e84b90232024c08d811f00ca0de41bf84d30856035a06ec3ad01ba04aa06bc17301ee11a2049c217063a035c049410d8ece1cdc093812509ee091a030c27d043612e40a380610232027c11f817103f6074421581bd09a609ec1bc810d0239046625c812102320de408684d304f610ac3ed412f8d6e187434485650ece039439b850d053e1a242b4853d02e604ba0d4c20508b6066c2a88244825f1adc30e85650ece03942b387a304de0ee40378545034e15943b3812f0099069e166844100ce071c0ea412f8aca1d9c07283050a6e159c393812f07560d9c18d41a386fe0e24097406b854e01aa076c65b0c7a03b4338405980b21c242b4875f0936106a0ccc6690cda03ac3d8405990b60162043c56f051501662318087015a18cc32d82050516159c38a86cf0332020c1dc80ad0ce2097402c80550df1043e0fe810e80770bdc01d4151892605420d0c26307e104be07281a6807700ec097416585360f5a04ac49301290176271805c81db0994076415184461e0a020c041057505061cb84e6810f04140cc8087015a216c130815101da05020a8c27d028319c405980e98e12159c38a82310177061c0a04087820a0684056820102a20a2c2b4875f0936214405d8165050609743d080870442187c432871102ce1f5c07441a184fa05460568201051615a43af849b0cb605443384199815a216c31e4165844212e413e882d04ba214413b87a1049e021c05d816505b2045c03d8710823f0e24033811e832b0d840ca40f9828a02ac07c418d893600ae2e185cf0e6e1ca42aa85b9051a1cac01585aa820b04140c684070e01065642c849c831b129428a80ad021206320c8c6cd0c3a1adc2ef804f02831be41fd86fe81f7050418d80fa821308040844105815a041438381818a421972082c1050301063638e8702830302b402f870282f31f8c24d4105815a041432d865707f212942e0871e820b081425281050515050e0a1872a82ab129421b815b0baa1d9c21685df0c2a1abc027412387ca11a423382a7040e135a027c7290aaa013a06dc355028a02ac06d40ad882a02b208ac79f04021f82056c1a1081604543e980ac822b045404180ad081e0554307840302461bd20afc48f04be1d22091c08307721bf40bf81f9096210ec35281230c2a1f742b285670ad215ac22d855f0ece1e8c036853d0a1e136c0eb87c7037211b41728477025e049c13940ad8816103c08a80830806057c30780ad0dea060c40386fc815b100c3df80ad0de9057e0a88154815b13841dc80550c76200424586fc80ab05fc0fc843b0d4a159c2b4856b0f4614f428781fb03ae06e4236806505ca0154056831082ab138425c815509a2133c179839108aa108c3df800d843609ec099800d002e025c0ca415584fa1efa0a8c0b300490536102839c82531d342a687370b4e066c1ce84db09b2080c09486028287163c2a641158806045209dc27102c20672097c0530e9d048e21685b50a2d045638080310cad00ae091802a821310fc25341058e82145202ec05d07320e4434884a910050166082849300ea04241fb84930432016411e81ab10a615ea084c3f7016a15ec084410588161bfa074c4b9058604cc1bb827a80b30554082810b01d20162084c0b50176124c10c82390806219428081a907be060206fc219092a03ac046807504a61fdc05d80b5036607ac1808155050e058c08483b304721a4c16280de8223051c2ce40ff81760a8207ec4130dcd039e209870281c70eac37440df879613241e7408784362202041c0870d42020a06dc0d50b51020e04386f30106000406d40898322063400e40878106053c1af80ab070614e4043856d0b4a053c1af80e30111034607280d101be11cc1a740878ad215b429185a5010e03fa071c3a9025e1e242d087270eb902261af83c506f615942b385690ece1c9c291835f01fa039419a875d05c60a5404440df8fda0342044c0890626161c2c282f109f212b422e40838002020c31d80df07fa18e206fc0010c7a000406f409d892a027206fc0df0c69020e04180010cc5038610c825f0475020e00086350c7a216404140ad8a121622044c4d901ce136a01ec03d0daa000431880890152053c1128085810a193a047c46f095e0fa41f384390b5d00f60448001007a18d40a2828d0ace1c542a486ef080a05ec329403d81c200040a7835f015a0a341de85650ace15a423984790416083c10887670e2a1c9c291802109b61c4c2a4808f007a1c5c1d4802f01c5041e22d81e081cf0ea43f940e1811200042b98025082a1892044c0890de61b741c18001011218f437986dd06be02b429f85670e95022600080890c6a1b5406dc699098902260008089093a173c39485810e9618c2047c299052a1a7c389862a807b00f430288630bd502261b186990c6100ae01585b9011e0a2c14685a70112076427a408b8886) (q (ReplayFast.packedGroup 6 0x562011c02300aa009c33880850176196a042c17b0ce1009633881870df1008e02a802501ce009c02a86710046026c344402580aa217c02a863d010a009c338800101620e5c32d80230d12082c012870309c602ac3cd809f027a07e41154025804e01540a686708047008c02a84070dfd008e02a863d010a009c338800101620e5c32d802305620cf404f80248047009c02a8671010a18f400080b1072e008c381831509c61e6c1e4813d073e02da011c24300aa196c37c8205004e19c431e8085000202c41cb85bf017a16440ae861d0d6e1f242b385690e2a14f4118822d0f7606e4108855103be067c011850a817b02f443540b18162103420980550e0e009c06686708163009c02a865b0e0e19c4366861d0d6e02c2066c703108206440ad40b1894a1f942ef85e902b612fc1c084d905da10642bf869502e902962048702810b015403fc6ff0dba010403f4063827a204a02ac40b00aa100c37a4055882a009c33187bf00aa018c04286430cae0ff432c879f013721543844085810a024e2078724810b08141ce868c80c7000439e84e10559015602a84050dea009c3df8055082210140aa86fc80ab009c33180850f7e015432a86f500c6103c37b40638d861aac308820501361a0c19680630516129c3b886e30ace106421e83ab0e2a024a04dc6c30d5618440d086e30ee21f2422c85650ace1d9c38a873f0f2e056c1d5843d012705d42bf4055804e198c3df800100aa13941fe873d0cae1a1430a86c5016101563df80550c9617bc32386590b82056c02785de80ab1efc0c180550e4902163318093015a0294056809b0cfa1b5c04280ad0e9a1c842b486d907fa1f2436d40b1894a1d3401b855d0a9a177c2f48737086204a42dc409b815a026c36b80a587ee1b6204dc0ad04c6123c00087490dbe026c20283fd0c9e1b6c0c18054813702b436c4093804e024c3334063891a129418f80630b1e0de40984063894a0c7c38c809f0285015625285db086e11dc1b540278126009c02a86dd0c7a02fc12e82650f22000404d870301561c1c05286f90dba02fc344800101361c0c055870701620de41c783950d22105c25286b70d4a15942b387370ece1cfc3cb84d909820bfc2238245048e066c06486ff05a2018c07140b18dba02fc30f85bf0672178c19e82d30af6121c19082b7056a08fc150844907ea0a040e48227085207b40d740ab800e0e5c27184a90bc61c8a052c02700aa18f4055879081371bfc42e8001017e00dc3838397067a016e152800382fe10ec00186a480ab099c3314027812619e401386dd0c3e02fc00083b900b61c1c1cb80070b7e0ce42f18487106e08f432d857b0df2015404d405b8cf2024c01386dd014a02fc32d805b021604f441280e6814b19e404980270dba02fc30f80ab0df216ec3fe857a804f009c20a81e2804f19e405281b10162009c05f82ad0e9211fc3c040b18cf2029405f840f01620fdc30b86fd0b7608140c9818f0516152c21f8567106616fa058c40f02121bdc055c1f9109102960498679010a000405286df0e92122c36c40a58db20ff41fb86db006e1b5a04dc70309c612a4266408d818202e42cb4057891e1f5a018c09b00621c042f0862304320d4c02b86eb011a13fc3f587d101fd026e02f863e813303f4328405984261cdc2af87670f4e13f426c81df083e016422f853b0b65024e0528041015a01fe1ff870280af1bac075863e8083015c0ca807f00ae02ac0208093015a03a2049c0ad0ce101fe02b84d500ae01040558145015a01f633882250cb501960a2876e80a3096c249882e8083080402b869d014a02b402084070cb5012e39b87670ff2149a020c057040a1a7402080ad0d12012c37480ad0dfe124402b8205028a0a442b287370ece0af42a180cd061d012e02080ad0d12015c10280da8083015c35680ad014a010402586330962124c02b82050eea15942b487670a7a0af426d84d9073e115c1a383f9090a1be41f9819702fe06d2025c6330d6e1874374805706aa12c410281450eea02ac2d485650ace15a4069876700961c9c291820d09b613640a583ab03461fcc19a82eb0241010605280ad01060864032846304fa010404d82830972124c15e87eb0a5e04cc02884cf09a60e641e386910f620f74212824c80a312e40ab842302d221dc0e54041814a02b430f86e900820a14141807d00fe019413e84b907f2015c1aa8145040a0a442b4852300a215ac287856700da1c9c2b28767015616a406980cf06321b3435b861d01060ee403286f90f5a0b9c050837903460dfc269845b02ca10ac091404180ae02b4374835500ca09f425c80a509261b3435b861d0432081407a832b105a09dc04c8093037a096424481450156065c1ec82910b521be42b580d3020e0102052c0ad0dfd026e4168493057a1fac297811701de04d43d8409381360ca2020c05706aa08140a280410a060144049404180ae02ac18c8355040a16342c985bd05ce0cbc050837f00821e142928053036d024e05583550a06146407c814b036a05dc35e40918022006c19840418632052c17380fb00820d0a032c4630209016610984b102761e9a02bc85b00ae016405686890c66187435b86cd042612c404980a50aca159c39b855f0ece012c3d385ad04e209cc10684d902c2024420f8113033a14d429984ef05e2) (ReplayFast.packedGroup 6 0x5e0118145001e000c34482010516159c3d185650ece1cdc366861d0d6e0354144804b0a4e01cc125845908b6085427b819d075614d429481a705e10036007800d0ce2000c34480bd0045003600780030d12008c014832b003a09f431984b1042600344308397098e132c379809b0e961ba41b885650e6e157c3b385ad09fa136426d80c9037a115c1cf80170851003600780030d12007413e8633042612c401180290656187c00686f301361d2c37483710aca0ce405887370abe1d9c11b82330b5a1e9c27e84db0192065c0de839f02de005e23e834a801b00a400780030d12007413e8633042612c4011832b0c3e1dd42b287370abe1d9c2d687a70a4e13f426d80c9032e1ba41b881bd073e0f84058858b069608dc4274003801e0034338802301ea00740148003002e1bcc0a780a9081a01f2006c00f004603d400e80290006005c379814f0656086400680cd0cb607e4149856d0b4a00841bc839b10c200942ff86e906e212542e84021801e008c07a801d0052000c00b86f3101a0bd437484b90189003601180f5001e00740148003002e1024006401785620e5c43680270e1e0cf4243847f06460c8422683ef081a15ec019826d0b22058c3e24003801e1be40018021002e19c2010c021001e0202012c3590eb5008600786f30e06080412180290656187435b80230876003406686c70cb615942b385690ad605fc3b387a300da14f428781fb01ae075c1f681b502fa028423481dd02c2019c3168057009a13ac01a80d9101d003600786f30e0608040118145048600a4195800d0dd2125401a400d803a09f414787c10c65000e00786f9003a00a430f839700a6000c38180ab09c60c5402e809f0e4600dc21584a906420cdc40b82a50fe20034338802504fe08c42a9872d07d60f4c02b8760801b008c07a8029001e187c11a80b102a21bfa001c00f00461be400180d30ce1000e1008023028a003c37c82910ace1e8c00e802900a60e5c00180210c65000e37c843b04fa033432d817f0006074c15281bd066e0c8400640218046051414885650ece003c01483b9065612c410684db0dfe015c1cf8021075a00ea029c397090614142ff402180421ba201ec4b904fa134a01dc43b028a0a342b5850f080e11b432d817f00061cc4170803a806f138c25484cb0a6100a6007807e803b003c00e870702120292013c48507b6009c387401d801e007437c402186e21eba00ec00f010a1c1a00bc0b70045003e20a802301ea024c06e8021001e03c415e86570816008c04980dd00420514207800f01ea03c415e86ef0dfa081440285650ad21cdc3b3853d0d5e185434286f5030a0184029400f8806195c2058023012600dc010840f01ba123401480f5003a1bbc007863301b6081440285670e2a19b43c786f4801f0c7c1108761044212e401e83e3002e003c0b680c3000e04ca01ec22105ba109c099827b012e027200ec029006e0374010848d081e1e2c12f86b5043203843b980c100aa007401e854080ab0c7c0b38489096a12dc26185dd003500f618f854b02ce016a010c40301260374207803d0816195c19586ef00421b9c0f4866e8043008c10288050aca159c2b485470ece01b429e80e50dca0d6401082970f321bd42568185011d00f60498029004603d401e80ad08060252029c0d100a6015206bc8050f4a074a056c0eb0ca5025601180f5081600a401e8093081e051414685650ece039404a86e10c1a1a9c378883f0dda01cc34040958dca026c3424093806e00a406e83970ffe120c25a84b70117205c19b82af10e500de201803680f712141ef80b080e715942b4856b0e6e1d9c02580610a7a143c2938459030a085427b821709e60eac1d683050afe10e41864037881e102c38086570dfa00dc37a403d891e1ad412f821901c21f140b1803d080606b201ec25f091e08643e2807b03d61f0c1da4029882a038c0458093004603d401480ad007a102c039826901e21e1c26482c1103d01ce04580e3091a00a404980ad007a103c0398023012a18cc258874b0aca159c3b387150f7e136c1cf8755057a1bd43c78656812b0c7c011814f04421d8404a866d01ae03a2039c0290816039a014c0e3091a022c049802301ea09f431984b101da00a43a585650e6e1d9c06e831f01e20af426d839f069603242d68684805303b4045827d0c6612c4049802301ea01cc07184bb0f161324014881f058207941cf87590e9503b604986a081c7105407140c5818a18ca071c40b01c503ae328809b0c8503a632a80d30cb1038e07480e301ce100c32b86cb004503a607187be81cf024c376866b0126194c0c18023081e20fc3f040e38116024c011827d0c66100c37280c50ddd02ee10086588127024c205841500460454201866d01ba022c20183970816008c20a815f04fa103c31986fd0dea195c3428201109a000c05d86e48117102c0118145081e038c382808b0ded038e10082930ace1cfc07982ac81bb02b430340cd8432096c066405b8912130c02d881e807b00f433340db8cde1bc43db814f025903160a780c481af02a411240d38402061c3f040cf82b61ecc176836903b503363b9883a816f061c05b40bd828a02a432640bb854a207a05bc14501521ef2058c8171051026e06a880e810b008c0a2808a803b030405c801c80ab05fc40a4027871e))) (q (ReplayFast.packedGroup 6 0x172023c49b0086011401e8047017e040c09e804104f217c2023c0250bfa180401c818d0be900f601e86230092005400580450026158c1a9860b09360d243f485c2807b016424d804b0b9e1554023803d0c25011e1cb8025002a002c00985e510da027c0298560807b126c02583970b96143c2e2806d0b9e15542e187670e6e009400a800b002601bc30585610c2e011c01e868f08660d042d64047872e00942158075054a0abc1f283d3008e0ce404f8053817e014a023c049008e11fc190886707e501d6024804700861dec19b83ff0596121430d83070f6a0fca01ec0250bfa180401c803d005617d2037c045063e019e034802880a71cac2fa404b802a002c00980010bb1010605f826500a500962fc8041004a09bc2fc807900ee011c00a800b008a004c1438259041208642fa804b009a0054009800b000601d402485fd0c0200e402287770ac20984037404b800612742e185cf0abe1ca42aa84fd0516073423040258bf201e403b80710bf6012c0338045002a01e403b8071009201ec01280370eee1afa03dc045008e000c12a85fd0c0200e403d4067808a011c00182550bfa180401c806700f71fdc13085f500df0c242f84067800600540058013004a1584262405d802a002c009854a80b300540058013009b00d42b1404b8bf20106249802980ce010433686c50d5e185401484130cad010603f804b00821c0413e805d00b2013437784e300cf007437e404d8292012c020870100ba00f400786ff009a1144033404d80821c04025805d007a01bc02684b9043600ea026c00f0dfe02fc026405d8096010438084b904fa086c1c9839b10de017406080b9026607242a5406f80821c0400786ff0896019e03786fc80bb012c0208701058e0e5c3778149001e1bfc02e82650c720d8c3bc405d80821c0402582c7072e003c03d800104d5010602e865703f2129c02e86570d8a1abc30a844700ce173c2e287290e7e010443e405d80ba104c37e4067801e211a02ec00f0dfe1b1435786150936171439f85cf0e520172026c72f0c71012e001804b11061bba025c04b10b61bf2025c07300f61a1434d804b0e02138c026842b0c7201fc39180bf014e0202026c69b009a1bbc03f807b0d0a012c380807d0dea020c033863881070e5c05f85e480fb01f403d868500961c0410983e10dca020c31c852706b61cea041c3970b7e0ce419e8487054a028c32b849b0b8a01b40bf83ec810312dc25a886e80f701ec03fc6d9006b00dc01a407b801e1bfc03d807d817e01cc31c407b801e1bfc03d8639018e148432b407b801e1bfc03d86ef00fe1c041f086e506b601f203fc00f0dfe01f41ad86e5063e01ac19c407d801e131437f407b801e1bfc026c3b9009a016a025c49b0956084c025407388ea126a037c2010f5501ae2528379097e0db42ef404d8dde00040264067898a0d8c1ad86ef10da1b92002c0050c7101763ef805c80c30acc157887080bf0b7c00d801100320a7415083368077001c19c847f007500ce24d84a50b86173c2e287670e521cfc3cb84d90516056c23280ce800b01842e2873f07f218dc01980050c7d00ce03085cf00be1ca40198397051a007409e863b09c61e6a030c49b0005017e203805f0c4e18bc31585eb0052189202fc003092e00cc2f6805f007f00fc248831f057a01a43aa813906060dcc1b780b100f60874244405f800612742e787290a7218d2019c0330c61003e24b800e80bb0e04145828d027e10ba02dc2a30005016625c84d080af0e5c19b40558886155a029c04502d501460fc80ba809b0d8c31c403f8ba61ba401f863c8097170c2e785c50abe1ca439f81ce808307cc145403f86b21bca01dc2df0032024201bc4d5000500d6006840900821f9c0064033808218ec204800d801a008600b80208063104c327402780b21592010c64f003a104c36d401d90b6000a006c0210062003400b801d0826138c32585ef0c8e0c54001849b0b86173c2e287670e5201b4145828d022207cc09e813f079e009c3b14031802e0104011c659080e1bf2006c00d003a000c24d85c50e7e1ae435d85c30ece039439b803f00da173c394804102220a2c14681f3027e1444037850d0b3616c4013802309b1009e237881d054e11141f240238d761d9c1dc84db08be0b3c1ea841d075e0aa418c87ed08f5003600680170c860104065400d801a008602086f7002e104c32a40178a42000a006c017001a000c00e849b0b9e155401180210a36173c39485c30ece009c2098640804f138c00180e500820974145828d027a051c09f879b062a07cc1bc83cf073e104c26d85ef0c8e037c04c806b1039008e001800d002e126c2e785550e52008c02080210cdd008e020821904ba1a9432c828b03e21bf40d2813700a202d408080890375005e020863b0006126c2e787290d4a104c312400d8046041400b800d0da21aec310802700530c2400140178006005c33984a50bae14541a985d50ece136c1cf8198802f000c082801700be009e32e84010e010096009800b0b2d008e006863e804302cc128401d8002020c318401780060974018400d894a05e4001c00f10be00a4007802300061a2400686f301360cac29c85650e6e1d9c01086fe801b00740068029001e017438180030d120cac100828b0aca1cdc3b386ff002e00863748371061d) (q (ReplayFast.packedGroup 5 0x110c0178055097a0e340c4846f001e0f92000c0130c9e00a4021801f0c8600040128219007a002c00c80310896114401d80bf046a011c01f402780561952000c00100a20d1200fc0290026193c021801f017e18940a2802700a21eaa013c0130c9e00a4021801f017e18942318026803f00f43fd85e3067a01340128031003e0112026c051010d010e13782808053016c000c0130c9e013432e800106c60d5c3128651017e010a000c04d0cba004c32780290ca20d6c312801d000100a6009864f009a197401e802900e61892026c26f0b9100060008022808b112c01d403f817e02e4060803f011900b624d85cf0b8a1554036802c8003013c012803d017e0164000800700ba0eda00cc03d063e0062016c1870059004622584510021010601e84d2801300243374019809e00640204043800e010c022404b817e0cf2024c0bf04ca1ee2022c31f008900b611688270afa083c108802d05d100de01e804d006e0cf2022c04500ce1d5409c80608013126c2e7872900121034025400989361bdc2e785550ea20844107847704a2061c2e2806d00261acc30c80af001215dc0c5804880971a9432c403786460acc025400d806e003202cc04f00bd00be22184c0805b00bc01682308093061c4134031807a133200dc5210061006602c8000801f0aac2ba800f0afd004600c801b00220122020c0410016112c266406187720c0a000c3c90001017e1e8800080bb054c00040598762000202bc3910001013e18a8000807b0e5c000402589c60002007c2f705fa003c36680390c96126c2e5850f007a0094364403d840a11aa005c483096a12dc02040018006000431a8145007a19ac01b86d5092e0a342b4875f00161272013c4b1004e1dd2020c141011500f601e865302f607e40008810807b010400786f3007a1bc430686a70d821bb424d804f0b9d00a605f87188017002c014405380160182026c00b0161012e00582a08093002c01f859705aa0b6416d80010096013201fc00b05aa0b6416d80f500921664007803f0d21012600580370ac601242b882a100d620a2024c229006e158c07a804880970ee40a0805e807f00fc262404980160a7415080c3067500fe0058597053a0a841b085d900ae158a014c03f0051011e0a88028808b0af40144043892200a2020c401005100f61fd80288073101c014402b87f200a2012c3ff005100561f980288017000c012800b002a17d424e85fd0c0200e4015401580e201e403b80150d7e00f42f680bf0086011408180410be2002c24e85cf0e52018a01ec00b09890056195805880270cac01a400b807a005400580450026011c2b0831f00d2) (ReplayFast.packedGroup 3 0x15800100061c6c00286fb0d5600cc0014005897600060068001000a1bec33980030c420cac01640058002001c001800f003a0022000c0390032000c005849b001e000400285cf0e52051403288130045002e00c800100220012000c001000f220c0014001801a02fc003803d0096004c3fd82d300a6002c00b8000801700dc0058041047e10840b182c1002900660018181001a000c117813d028a012431f401388fe2082008c72f0005003e012800f00ae000c02c813d045d003e0128011001e000c01a801a801b0034010400f801600c2000c0030002191413e865d0026191c24d85c5004e1cfc1c0843500da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2299601 : (runProg 6 (evenMask 217) (s2299601,get4 s2299601 0) p2299601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h14 h22 h28 h31 h32 h51 h58 h59 h63 h64 h100 h108 h116 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2299601 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 (R u22 Z1197 22) 32),(R u116 Z2680 116),Z3919⟩,⟨(R u7 Z338 7),(R (R (R Z1550 u78 78) u86 86) u96 96),(R u121 Z2938 121),Z4043⟩,⟨Z574,(R u101 (R u71 Z1997 71) 101),Z3335,(R Z4160 u51 51)⟩,⟨Z878,(R u14 Z2339 14),Z3666,Z878⟩⟩,⟨⟨(R u1 Z36 1),(R u121 Z1274 121),(R u101 Z2729 101),Z3935⟩,⟨(R u14 Z441 14),(R u101 (R u65 Z1703 65) 101),(R (R Z3101 u108 108) u122 122),Z4086⟩,⟨(R (R u14 Z678 14) u30 30),(R u121 Z2096 121),Z3430,(R (R u14 Z678 14) u30 30)⟩,⟨Z944,Z2383,Z3759,Z944⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1340 u122 122),(R u22 Z2769 22),Z3981⟩,⟨Z486,(R u116 (R u100 Z1847 100) 116),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4118⟩,⟨(R u32 Z764 32),Z2177,Z3515,(R u32 Z764 32)⟩,⟨(R u22 Z1027 22),(R Z2459 u64 64),Z3854,(R u22 Z1027 22)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1428,(R Z2856 u127 127),Z4020⟩,⟨Z515,(R u37 Z1906 37),Z3302,Z4140⟩,⟨(R u1 Z823 1),Z2239,Z3591,(R u1 Z823 1)⟩,⟨(R Z1151 u31 31),(R u121 Z2532 121),Z3880,(R Z1151 u31 31)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1235,(R u116 (R u100 Z2685 100) 116),Z3923⟩,⟨(R u7 Z342 7),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R (R u121 Z2945 121) u122 122),Z4047⟩,⟨(R Z597 u108 108),Z2025,Z3359,(R Z597 u108 108)⟩,⟨(R u22 Z883 22),(R u14 Z2347 14),Z3696,(R u22 Z883 22)⟩⟩,⟨⟨(R u1 Z42 1),Z1288,Z2748,Z3944⟩,⟨(R u14 Z452 14),Z1732,(R u57 Z3111 57),Z4090⟩,⟨(R u7 Z723 7),Z2112,Z3443,(R u7 Z723 7)⟩,⟨Z958,(R u63 Z2392 63),Z3776,Z958⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1365 u28 28) u59 59),Z2780,Z3986⟩,⟨Z493,(R u116 (R u100 Z1860 100) 116),Z3200,Z4124⟩,⟨(R u32 (R u14 Z774 14) 32),(R Z2218 u108 108),Z3530,(R u32 (R u14 Z774 14) 32)⟩,⟨Z1067,(R Z2482 u108 108),Z3861,Z1067⟩⟩,⟨⟨(R u7 Z304 7),(R Z1441 u96 96),(R (R Z2881 u52 52) u64 64),Z4026⟩,⟨Z525,(R u37 Z1911 37),(R (R Z3315 u96 96) u127 127),Z4144⟩,⟨(R u65 Z849 65),(R u37 Z2278 37),Z3616,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R (R Z2565 u52 52) u58 58),Z3886,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1245 57),(R u116 Z2691 116),Z3927⟩,⟨(R u1 Z398 1),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u121 Z3039 121),Z4054⟩,⟨(R u14 Z605 14),(R Z2033 u36 36),Z3386,(R u14 Z605 14)⟩,⟨Z904,Z2358,Z3722,Z904⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2758,Z3951⟩,⟨(R u14 Z458 14),(R u100 Z1752 100),(R u63 (R u57 Z3118 57) 63),(R Z4094 u51 51)⟩,⟨(R u71 Z742 71),(R Z2141 u58 58),Z3454,(R u71 Z742 71)⟩,⟨Z970,Z2409,Z3824,Z970⟩⟩,⟨⟨Z155,Z1389,Z2793,Z3991⟩,⟨Z499,(R u37 (R Z1888 u5 5) 37),(R Z3207 u122 122),Z4128⟩,⟨(R u32 Z778 32),Z2224,Z3566,(R u32 Z778 32)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z2487 u108 108),Z3866,(R (R u22 Z1097 22) u30 30)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1469 u30 30) u31 31),(R u57 Z2924 57),Z4031⟩,⟨Z540,(R u101 Z1937 101),Z3320,Z4149⟩,⟨Z864,(R u101 Z2313 101),Z3620,Z864⟩,⟨Z1182,(R u116 Z2630 116),Z3900,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1265 121),(R u37 Z2703 37),Z3931⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z4058⟩,⟨(R (R u14 Z673 14) u30 30),(R u57 Z2067 57),Z3405,(R (R u14 Z673 14) u30 30)⟩,⟨Z919,Z2369,Z3733,Z919⟩⟩,⟨⟨Z88,(R Z1336 u122 122),Z2765,(R Z3955 u51 51)⟩,⟨Z476,Z1763,(R u121 Z3138 121),Z4098⟩,⟨(R u71 Z749 71),(R (R Z2166 u108 108) u122 122),Z3505,(R u71 Z749 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z2435,Z3829,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u100 Z185 100),Z1393,(R u63 Z2808 63),Z3995⟩,⟨Z506,(R u101 Z1898 101),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R Z4135 u51 51)⟩,⟨(R (R Z808 u78 78) u96 96),Z2230,Z3575,(R (R Z808 u78 78) u96 96)⟩,⟨(R u7 Z1135 7),(R u121 Z2516 121),Z3875,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z328 71),Z1496,(R u57 Z2928 57),Z4037⟩,⟨(R Z569 u28 28),(R u37 (R u7 Z1971 7) 37),Z3327,Z4155⟩,⟨Z873,Z2329,Z3645,Z873⟩,⟨(R u32 (R u22 Z1193 22) 32),(R u116 (R u100 Z2676 100) 116),Z3906,(R u32 (R u22 Z1193 22) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1199 32),(R u116 (R u100 Z2681 100) 116),Z3920⟩,⟨(R u7 Z339 7),Z1590,(R u121 Z2940 121),Z4044⟩,⟨(R Z594 u108 108),(R u101 (R u71 Z1999 71) 101),Z3339,Z4162⟩,⟨Z879,(R u14 Z2342 14),Z3670,Z879⟩⟩,⟨⟨(R u1 Z37 1),(R u121 Z1276 121),(R u101 Z2736 101),Z3936⟩,⟨(R u14 Z446 14),(R u101 (R u65 Z1704 65) 101),Z3105,Z4087⟩,⟨(R u7 Z710 7),(R u121 Z2100 121),Z3434,(R u7 Z710 7)⟩,⟨Z945,(R u63 Z2385 63),Z3760,Z945⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1341,(R u22 Z2771 22),Z3982⟩,⟨(R Z487 u78 78),(R u100 Z1848 100),Z3187,Z4120⟩,⟨(R u32 Z768 32),(R Z2191 u59 59),Z3519,(R u32 Z768 32)⟩,⟨(R u22 Z1028 22),(R Z2460 u64 64),Z3858,(R u22 Z1028 22)⟩⟩,⟨⟨(R u14 Z262 14),Z1430,Z2859,Z4021⟩,⟨Z519,(R u37 Z1907 37),Z3304,Z4141⟩,⟨(R u65 Z840 65),Z2242,Z3613,(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),Z2537,Z3881,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1239 57),(R u116 (R u100 Z2687 100) 116),Z3924⟩,⟨Z360,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u121 Z3027 121),Z4048⟩,⟨(R Z598 u108 108),Z2026,Z3382,(R Z598 u108 108)⟩,⟨Z884,(R u14 Z2348 14),Z3708,Z884⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1309 u28 28) u30 30),Z2753,Z3946⟩,⟨(R u14 Z453 14),(R Z1734 u36 36),(R u57 Z3112 57),Z4091⟩,⟨(R Z728 u31 31),Z2117,Z3445,(R Z728 u31 31)⟩,⟨Z961,(R u63 Z2394 63),Z3780,Z961⟩⟩,⟨⟨Z141,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2781,Z3988⟩,⟨Z494,(R (R u100 Z1866 100) u108 108),Z3204,Z4125⟩,⟨(R u32 Z775 32),(R Z2219 u108 108),Z3540,(R u32 Z775 32)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z2483 u108 108),Z3862,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1445 u96 96),(R (R Z2884 u52 52) u64 64),Z4027⟩,⟨Z529,(R u37 Z1912 37),Z3317,Z4145⟩,⟨(R u65 Z853 65),(R u37 Z2285 37),Z3617,(R u65 Z853 65)⟩,⟨(R u71 Z1172 71),(R Z2566 u58 58),Z3895,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),(R u116 (R u100 Z2692 100) 116),Z3928⟩,⟨Z410,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u121 Z3040 121),Z4055⟩,⟨(R u14 Z609 14),(R Z2034 u36 36),Z3388,(R u14 Z609 14)⟩,⟨Z910,Z2361,Z3724,Z910⟩⟩,⟨⟨(R u65 Z69 65),Z1320,(R u22 Z2760 22),Z3952⟩,⟨(R u14 Z459 14),(R u100 Z1753 100),(R u57 Z3124 57),Z4095⟩,⟨(R u71 Z745 71),(R Z2142 u58 58),Z3460,(R u71 Z745 71)⟩,⟨Z971,Z2415,Z3825,Z971⟩⟩,⟨⟨Z158,Z1390,Z2796,Z3992⟩,⟨Z500,(R u101 Z1889 101),(R Z3209 u122 122),Z4129⟩,⟨Z791,Z2226,Z3568,Z791⟩,⟨(R (R u22 Z1098 22) u30 30),Z2488,Z3868,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1470 u30 30) u31 31),(R u57 Z2925 57),Z4032⟩,⟨Z541,(R u101 Z1939 101),Z3321,Z4150⟩,⟨(R u22 Z865 22),(R u101 Z2316 101),Z3632,(R u22 Z865 22)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z2646,Z3903,(R u32 (R u22 Z1184 22) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1268 121),(R u37 Z2710 37),Z3932⟩,⟨(R u65 Z431 65),(R u37 (R u1 Z1678 1) 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4060 u51 51)⟩,⟨(R (R u14 Z675 14) u30 30),(R u57 Z2070 57),Z3408,(R (R u14 Z675 14) u30 30)⟩,⟨Z922,Z2372,Z3754,Z922⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1337 u122 122),(R u22 Z2766 22),Z3956⟩,⟨Z480,(R (R Z1788 u36 36) u51 51),Z3158,Z4099⟩,⟨(R u71 Z751 71),(R (R Z2167 u108 108) u122 122),Z3506,(R u71 Z751 71)⟩,⟨Z1017,Z2440,Z3830,Z1017⟩⟩,⟨⟨(R u100 Z187 100),Z1422,(R u63 Z2815 63),Z3996⟩,⟨Z509,(R u101 Z1899 101),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4136⟩,⟨(R (R Z810 u78 78) u96 96),Z2233,Z3578,(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1139 7),(R u121 Z2519 121),Z3876,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1498,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4039⟩,⟨(R Z570 u28 28),(R u37 (R u7 Z1973 7) 37),Z3328,Z4156⟩,⟨(R u22 Z875 22),Z2330,Z3661,(R u22 Z875 22)⟩,⟨(R u22 Z1194 22),(R u116 Z2677 116),Z3908,(R u22 Z1194 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u32 Z1200 32),(R u116 Z2682 116),Z3921⟩,⟨(R u7 Z340 7),Z1591,(R u121 Z2942 121),(R Z4045 u51 51)⟩,⟨(R Z595 u108 108),(R u101 (R u71 Z2000 71) 101),Z3341,Z4163⟩,⟨Z880,(R u14 Z2344 14),Z3689,Z880⟩⟩,⟨⟨(R u1 Z38 1),(R u121 Z1277 121),(R u101 Z2742 101),Z3940⟩,⟨(R u14 Z447 14),Z1712,(R u63 (R u57 Z3106 57) 63),Z4088⟩,⟨(R u7 Z716 7),(R u121 Z2102 121),Z3436,(R u7 Z716 7)⟩,⟨Z952,(R u63 Z2388 63),Z3762,Z952⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u22 Z2772 22),Z3983⟩,⟨(R Z488 u78 78),(R u100 Z1851 100),Z3193,(R Z4122 u51 51)⟩,⟨(R u32 (R u14 Z770 14) 32),(R Z2193 u59 59),Z3524,(R u32 (R u14 Z770 14) 32)⟩,⟨(R u22 Z1032 22),(R Z2461 u64 64),Z3859,(R u22 Z1032 22)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1434,Z2863,Z4023⟩,⟨Z522,(R u37 Z1909 37),Z3307,(R Z4142 u51 51)⟩,⟨(R u65 Z843 65),(R Z2247 u36 36),Z3614,(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),(R (R Z2562 u52 52) u58 58),Z3883,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R u116 (R u100 Z2689 100) 116),Z3925⟩,⟨(R u71 Z365 71),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u121 Z3028 121),Z4051⟩,⟨Z599,Z2027,Z3384,Z599⟩,⟨Z892,(R u14 Z2349 14),Z3715,Z892⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2754,Z3947⟩,⟨Z456,(R Z1735 u36 36),(R u63 (R u57 Z3116 57) 63),Z4092⟩,⟨(R u71 Z739 71),(R Z2138 u58 58),Z3446,(R u71 Z739 71)⟩,⟨Z966,(R u63 Z2401 63),Z3820,Z966⟩⟩,⟨⟨Z152,Z1384,Z2784,Z3989⟩,⟨Z496,(R u37 Z1876 37),(R Z3205 u122 122),Z4126⟩,⟨Z776,(R Z2220 u108 108),Z3563,Z776⟩,⟨(R u22 Z1077 22),(R Z2484 u108 108),Z3863,(R u22 Z1077 22)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1446 u96 96),(R (R Z2885 u52 52) u64 64),(R Z4029 u51 51)⟩,⟨Z535,(R u37 Z1913 37),Z3318,Z4147⟩,⟨(R u65 Z856 65),Z2299,Z3618,(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),(R (R Z2567 u52 52) u58 58),Z3896,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1250 57),(R u116 (R u100 Z2693 100) 116),(R Z3929 u51 51)⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z3041 121),Z4056⟩,⟨(R Z625 u5 5),(R u100 Z2054 100),Z3390,(R Z625 u5 5)⟩,⟨(R Z913 u86 86),Z2366,Z3726,(R Z913 u86 86)⟩⟩,⟨⟨(R u65 Z70 65),Z1326,(R u22 Z2762 22),Z3953⟩,⟨Z469,Z1755,(R u121 Z3136 121),Z4096⟩,⟨(R u71 Z746 71),(R Z2143 u58 58),Z3500,(R u71 Z746 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2432 u127 127),Z3826,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R Z163 u36 36),Z1391,(R Z2802 u86 86),Z3993⟩,⟨Z503,(R u101 Z1890 101),(R Z3210 u122 122),Z4133⟩,⟨Z802,Z2227,Z3570,Z802⟩,⟨(R (R u22 Z1100 22) u30 30),(R u57 Z2493 57),Z3873,(R (R u22 Z1100 22) u30 30)⟩⟩,⟨⟨(R u71 Z321 71),Z1475,(R u57 Z2926 57),Z4034⟩,⟨Z546,Z1957,Z3322,(R Z4153 u51 51)⟩,⟨Z866,(R u101 Z2317 101),Z3635,Z866⟩,⟨(R u32 Z1187 32),(R u116 Z2674 116),Z3904,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1270 121),(R u37 Z2712 37),Z3933⟩,⟨Z436,(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z4062⟩,⟨(R (R u14 Z676 14) u30 30),(R u57 Z2074 57),Z3424,(R (R u14 Z676 14) u30 30)⟩,⟨(R Z940 u51 51),(R Z2379 u78 78),Z3756,(R Z940 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1338 u122 122),Z2767,Z3957⟩,⟨Z481,(R u100 Z1799 100),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4100⟩,⟨Z758,(R (R Z2169 u108 108) u122 122),Z3510,Z758⟩,⟨Z1023,(R Z2456 u64 64),Z3832,Z1023⟩⟩,⟨⟨Z247,Z1423,(R u63 Z2821 63),Z3997⟩,⟨Z512,(R u101 Z1901 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4137⟩,⟨Z811,Z2235,Z3579,Z811⟩,⟨(R u7 Z1145 7),(R u121 Z2525 121),Z3877,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1533,(R u121 Z2936 121),Z4041⟩,⟨(R Z571 u28 28),(R u37 (R u7 Z1974 7) 37),Z3331,(R Z4158 u51 51)⟩,⟨(R u22 Z876 22),(R u14 Z2333 14),Z3663,(R u22 Z876 22)⟩,⟨(R u22 Z1195 22),(R u116 Z2678 116),Z3913,(R u22 Z1195 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1202 32),(R u116 (R u100 Z2683 100) 116),Z3922⟩,⟨(R u7 Z341 7),(R (R Z1603 u96 96) u127 127),(R u121 Z2944 121),Z4046⟩,⟨(R Z596 u108 108),Z2011,Z3352,Z4165⟩,⟨(R u22 Z882 22),(R u14 Z2345 14),Z3690,(R u22 Z882 22)⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1279 121),(R u101 Z2745 101),Z3942⟩,⟨(R u14 Z451 14),Z1729,(R u57 Z3110 57),Z4089⟩,⟨(R u7 Z720 7),(R u121 Z2106 121),Z3439,(R u7 Z720 7)⟩,⟨Z954,Z2389,Z3763,Z954⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u22 Z2773 22),Z3985⟩,⟨(R Z491 u78 78),(R u116 (R u100 Z1854 100) 116),Z3194,(R Z4123 u51 51)⟩,⟨(R u32 (R u14 Z772 14) 32),(R Z2217 u108 108),Z3528,(R u32 (R u14 Z772 14) 32)⟩,⟨(R Z1049 u5 5),Z2464,Z3860,(R Z1049 u5 5)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1436,(R (R Z2880 u52 52) u64 64),Z4025⟩,⟨Z523,(R u37 Z1910 37),(R (R Z3314 u96 96) u127 127),Z4143⟩,⟨(R u65 Z847 65),(R Z2248 u36 36),Z3615,(R u65 Z847 65)⟩,⟨(R u71 Z1169 71),(R (R Z2563 u52 52) u58 58),Z3885,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1244 57),(R u116 (R u100 Z2690 100) 116),Z3926⟩,⟨(R u1 Z389 1),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u121 Z3029 121),Z4052⟩,⟨(R u14 Z602 14),Z2031,Z3385,(R u14 Z602 14)⟩,⟨Z899,Z2356,Z3716,Z899⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2755,Z3949⟩,⟨(R u14 Z457 14),(R u100 Z1749 100),(R u63 (R u57 Z3117 57) 63),(R Z4093 u51 51)⟩,⟨(R u71 Z740 71),(R Z2140 u58 58),Z3452,(R u71 Z740 71)⟩,⟨Z968,Z2404,Z3823,Z968⟩⟩,⟨⟨Z153,Z1388,Z2790,Z3990⟩,⟨Z497,(R u37 Z1885 37),(R Z3206 u122 122),Z4127⟩,⟨(R u32 Z777 32),(R Z2221 u108 108),Z3564,(R u32 Z777 32)⟩,⟨(R u22 Z1080 22),(R Z2486 u108 108),Z3864,(R u22 Z1080 22)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1447,(R u57 Z2923 57),Z4030⟩,⟨Z538,(R u101 Z1936 101),Z3319,(R Z4148 u51 51)⟩,⟨Z859,(R u101 Z2304 101),Z3619,Z859⟩,⟨(R u71 Z1175 71),(R Z2592 u122 122),Z3899,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),Z2700,(R Z3930 u51 51)⟩,⟨(R u65 Z418 65),(R u37 (R u1 Z1672 1) 37),Z3052,Z4057⟩,⟨(R (R Z647 u69 69) u78 78),Z2064,Z3395,(R (R Z647 u69 69) u78 78)⟩,⟨Z917,Z2367,Z3727,Z917⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2764,Z3954⟩,⟨Z470,Z1758,(R u121 Z3137 121),Z4097⟩,⟨(R u71 Z748 71),(R (R Z2164 u108 108) u122 122),Z3501,(R u71 Z748 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2434 u127 127),Z3828,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u100 Z182 100),Z1392,Z2806,(R Z3994 u51 51)⟩,⟨Z505,(R u101 Z1892 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4134⟩,⟨(R (R Z807 u78 78) u96 96),Z2229,Z3572,(R (R Z807 u78 78) u96 96)⟩,⟨(R (R u22 Z1102 22) u30 30),(R u57 Z2497 57),Z3874,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u71 Z327 71),Z1495,(R u57 Z2927 57),Z4036⟩,⟨Z555,(R u37 (R u7 Z1962 7) 37),Z3324,Z4154⟩,⟨Z868,(R u101 Z2320 101),Z3641,Z868⟩,⟨(R u32 Z1191 32),(R u116 Z2675 116),Z3905,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),(R u37 Z2716 37),Z3934⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z4085⟩,⟨(R (R u14 Z677 14) u30 30),(R u121 Z2093 121),Z3427,(R (R u14 Z677 14) u30 30)⟩,⟨(R Z943 u51 51),Z2382,Z3758,(R Z943 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1339 u122 122),(R u22 Z2768 22),Z3958⟩,⟨Z482,Z1817,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4115⟩,⟨(R u32 (R u14 Z761 14) 32),Z2170,Z3512,(R u32 (R u14 Z761 14) 32)⟩,⟨(R u22 Z1025 22),(R Z2458 u64 64),Z3833,(R u22 Z1025 22)⟩⟩,⟨⟨(R u14 Z258 14),Z1424,(R Z2829 u51 51),Z4017⟩,⟨Z514,(R u101 (R Z1904 u69 69) 101),Z3301,Z4138⟩,⟨(R u1 Z814 1),Z2236,Z3589,(R u1 Z814 1)⟩,⟨(R u7 Z1148 7),(R u121 Z2529 121),Z3879,(R u7 Z1148 7)⟩⟩,⟨⟨Z334,(R (R (R Z1547 u78 78) u86 86) u96 96),(R u121 Z2937 121),Z4042⟩,⟨(R Z572 u28 28),(R u101 (R u71 Z1988 71) 101),Z3333,(R Z4159 u51 51)⟩,⟨(R u22 Z877 22),(R u14 Z2336 14),Z3665,(R u22 Z877 22)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R u116 (R u100 Z2679 100) 116),Z3914,(R u32 (R u22 Z1196 22) 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2299601 ok2299601)
