import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2202838 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 30239724216359) (lf 6241755205) (lf 3424553)) (node (lf 1812111379) (lf 3288719401) (lf 1827027) (lf 3277149)) (node (lf 10330320810210796666888) (lf 105565331456152) (lf 108203214755541699262988326) (lf 10330320810210796666888)) (node (lf 53330676293663) (lf 140200551833775) (lf 69826975096895) (lf 53330676293663))) (node (node (lf 13221568645) (lf 1384489) (lf 5839151123) (lf 3408183)) (node (lf 46732801122323) (lf 3557187603) (lf 1826911) (lf 3457383)) (node (lf 32437539397651) (lf 35738222026805) (lf 15638257833) (lf 32437539397651)) (node (lf 88521223381137) (lf 11806492703664571285536) (lf 3252619) (lf 88521223381137))) (node (node (lf 9740205143287027277828) (lf 1400875) (lf 990910679573217476) (lf 3506497)) (node (lf 117110136283283) (lf 1387141674136125476) (lf 53332690051105) (lf 3416479)) (node (lf 85835946946058649289785356) (lf 12953559197) (lf 1958097) (lf 85835946946058649289785356)) (node (lf 6644080675) (lf 14228693124) (lf 3211535) (lf 6644080675))) (node (node (lf 148437157003280) (lf 7449485359) (lf 119311441764553) (lf 3211601)) (node (lf 30238650343447) (lf 12819292311) (lf 876643) (lf 102266661453876)) (node (lf 6375858207) (lf 69823216705567) (lf 1728691) (lf 6375858207)) (node (lf 3557072931) (lf 12101532530700077023300) (lf 3195163) (lf 3557072931)))) (node (node (node (lf 10872832132) (lf 10847144907794660253730) (lf 53331750395977) (lf 3391789)) (node (lf 82814444134824463330082835) (lf 3288670225) (lf 53332555767885) (lf 3440993)) (node (lf 1261025489527668744) (lf 94902964506261946789871642) (lf 131407143297191) (lf 1261025489527668744)) (node (lf 35736342732817) (lf 9371806279240076607646) (lf 115457138711704186097745982) (lf 35736342732817))) (node (node (lf 13221666949) (lf 57727112241161) (lf 14295916691) (lf 3522871)) (node (lf 29138736029701) (lf 3959840803) (lf 15101321431) (lf 3211631)) (node (lf 10671595675) (lf 33539064504349) (lf 13355992209000575549482) (lf 10671595675)) (node (lf 106113677861009) (lf 12953559201) (lf 3350935) (lf 106113677861009))) (node (node (lf 92919001391241) (lf 11678343330) (lf 1761367) (lf 3227975)) (node (lf 117108257235077) (lf 1387141674136010772) (lf 12987084341976450695248) (lf 3441023)) (node (lf 103914654638235) (lf 35738356244535) (lf 974947) (lf 103914654638235)) (node (lf 11208532131) (lf 179227241021511) (lf 3326223) (lf 11208532131))) (node (node (lf 11678236816) (lf 7449468967) (lf 119311441666201) (lf 3391829)) (node (lf 47832447049751) (lf 12282405033) (lf 15436898466) (lf 117659958689846)) (node (lf 12819112095) (lf 106115691405487) (lf 8523800631) (lf 12819112095)) (node (lf 29139809902597) (lf 119311039013063) (lf 3440925) (lf 29139809902597)))) (node (node (node (lf 2483101701) (lf 127005338443943) (lf 15101206729) (lf 3408175)) (node (lf 10403111059) (lf 12953460911) (lf 1567305453124812828) (lf 3375461)) (node (lf 14563877015) (lf 94905178115550791936065562) (lf 1071984270166769830) (lf 14563877015)) (node (lf 53328528744465) (lf 35738356162593) (lf 17114710206) (lf 53328528744465))) (node (node (lf 22541129293829) (lf 10920940892388331929636) (lf 1744981) (lf 3473723)) (node (lf 46731190509573) (lf 12148170899) (lf 140202833862815) (lf 3359091)) (node (lf 12550660251) (lf 4362575901) (lf 69826438291503) (lf 12550660251)) (node (lf 7084274890716363292816) (lf 5704851525) (lf 3482023) (lf 7084274890716363292816))) (node (node (lf 756688309946753156) (lf 3288637453) (lf 12618104422856248573974) (lf 3424585)) (node (lf 117110136348821) (lf 34638307581975) (lf 12987084341976316379168) (lf 3244417)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 1007699) (lf 8117414157133615939732)) (node (lf 12013854883) (lf 15436677319) (lf 3227927) (lf 12013854883))) (node (node (lf 3288473609) (lf 11745452199) (lf 123709622395033) (lf 3539285)) (node (lf 118209782161559) (lf 12282306713) (lf 1603338648525766692) (lf 1572928)) (node (lf 12819095703) (lf 140200686117047) (lf 8523833451) (lf 12819095703)) (node (lf 303109) (lf 8560226109437932765320) (lf 3359011) (lf 303109)))) (node (node (node (lf 4630814725) (lf 127005875364007) (lf 123159329702032) (lf 3473717)) (node (lf 29138736029715) (lf 1466419) (lf 1810589) (lf 3506533)) (node (lf 14563942553) (lf 855787295844155546) (lf 7047274537) (lf 14563942553)) (node (lf 123705863954589) (lf 11806492703664705601584) (lf 211114890608736) (lf 123705863954589))) (node (node (lf 22541666230281) (lf 10920940892388331913224) (lf 1531274456545771540) (lf 3350935)) (node (lf 86321931657363) (lf 12550824099) (lf 140202699579551) (lf 3252619)) (node (lf 18143888236565) (lf 103916399665309) (lf 17114718383) (lf 18143888236565)) (node (lf 8265006124671490523280) (lf 46734412128261) (lf 3383707) (lf 8265006124671490523280))) (node (node (lf 5167620109) (lf 1351112876781502476) (lf 972895731106496662) (lf 3260747)) (node (lf 1237015) (lf 11437512780695877238806) (lf 1013431976446263456) (lf 105563585773596)) (node (lf 2214846491) (lf 34638576148527) (lf 679987) (lf 2214846491)) (node (lf 2751766563) (lf 40136939708425) (lf 3408153) (lf 2751766563))) (node (node (lf 11879456909) (lf 16040452263) (lf 1008925627905540248) (lf 3490135)) (node (lf 819742003801809042) (lf 12953395353) (lf 61029942616103) (lf 1753174)) (node (lf 18144022470681) (lf 105015911309471) (lf 1802428) (lf 18144022470681)) (node (lf 92370051022980) (lf 22146793548) (lf 3309863) (lf 92370051022980))))) (node (node (node (node (lf 1204357) (lf 56628540153895) (lf 5167947789) (lf 3457321)) (node (lf 3422724115) (lf 4362477615) (lf 1826971) (lf 3318163)) (node (lf 1261025489527685140) (lf 105565197238424) (lf 108203214782563297027211302) (lf 1261025489527685140)) (node (lf 18143888220177) (lf 140200551833759) (lf 115457138711704186634747998) (lf 18143888220177))) (node (node (lf 10000375941) (lf 57727112241189) (lf 1522263958689046546) (lf 3424567)) (node (lf 15944596496389) (lf 3959873587) (lf 69825498701911) (lf 3539303)) (node (lf 1270031589472165906) (lf 4362575931) (lf 128108608430249) (lf 1270031589472165906)) (node (lf 106113677893785) (lf 12953575613) (lf 3260675) (lf 106113677893785))) (node (node (lf 9740205152083120300036) (lf 3959808043) (lf 990910679573217428) (lf 3522881)) (node (lf 86321931657349) (lf 1387141674136125460) (lf 53332689952801) (lf 3359103)) (node (lf 85837127663781805736280084) (lf 12685058205) (lf 1958065) (lf 85837127663781805736280084)) (node (lf 2886000675) (lf 1630279) (lf 3244303) (lf 2886000675))) (node (node (lf 1302673) (lf 4228243499) (lf 119311441764505) (lf 3227987)) (node (lf 47830836387863) (lf 12282290327) (lf 811043) (lf 116560312827956)) (node (lf 86441664369572614550798358) (lf 69823216672815) (lf 15168323762) (lf 86441664369572614550798358)) (node (lf 3557105701) (lf 12101532530700077006856) (lf 3244315) (lf 3557105701)))) (node (node (node (lf 1089541) (lf 10847144912193109418018) (lf 53331750395921) (lf 3440941)) (node (lf 10134659219) (lf 4362477585) (lf 53332555767837) (lf 3490145)) (node (lf 10268893333) (lf 94905178124558541550665770) (lf 1071984270166999238) (lf 10268893333)) (node (lf 53328528777233) (lf 1581121) (lf 115457138711701987074490430) (lf 53328528777233))) (node (node (lf 13221798021) (lf 26940786647049) (lf 1761491) (lf 3359035)) (node (lf 46730922074117) (lf 12282405043) (lf 17114603743) (lf 3285391)) (node (lf 102814874558611) (lf 4094124061) (lf 1957999) (lf 102814874558611)) (node (lf 123705863905425) (lf 869299194305052832) (lf 3391749) (lf 123705863905425))) (node (node (lf 110511187435657) (lf 12483649698) (lf 12618104422856248672326) (lf 3260743)) (node (lf 117110136316053) (lf 12685058197) (lf 12986944728738600452128) (lf 3473791)) (node (lf 103914386186381) (lf 35738356244527) (lf 974931) (lf 103914386186381)) (node (lf 11476967587) (lf 179227241136199) (lf 3490067) (lf 11476967587))) (node (node (lf 1187857) (lf 7449600047) (lf 123709622493385) (lf 3424597)) (node (lf 10256777031044749778962) (lf 12282405017) (lf 7047241797) (lf 126456051843126)) (node (lf 14966595743) (lf 106115691405471) (lf 7986798679) (lf 14966595743)) (node (lf 3557105701) (lf 119310502125705) (lf 3490077) (lf 3557105701)))) (node (node (node (lf 4630585349) (lf 127005875314855) (lf 123709085524113) (lf 3375413)) (node (lf 7748434236364146507923) (lf 12953460905) (lf 1567303803253391388) (lf 3391845)) (node (lf 10805780629) (lf 105016045559963) (lf 1071983720075411622) (lf 10805780629)) (node (lf 53330676293657) (lf 70922862583841) (lf 17114579134) (lf 53330676293657))) (node (node (lf 22541666164741) (lf 89464347790445215167578120) (lf 46734814781461) (lf 3506491)) (node (lf 46732801187861) (lf 12550856883) (lf 17114587351) (lf 3391859)) (node (lf 12550627475) (lf 4094074909) (lf 1648378493627318318) (lf 12550627475)) (node (lf 8264866511433774596240) (lf 46734143692805) (lf 3514795) (lf 8264866511433774596240))) (node (node (lf 1155085) (lf 1351112876781551652) (lf 122610110881991) (lf 3457353)) (node (lf 117110136283269) (lf 11437260579116744491030) (lf 1013431976714764496) (lf 1245208)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 1007667) (lf 8117414157133615939724)) (node (lf 15235080355) (lf 15436792007) (lf 3277079) (lf 15235080355))) (node (node (lf 5435957257) (lf 12819226795) (lf 1008925627905638600) (lf 3359063)) (node (lf 118208171532435) (lf 12953493673) (lf 195719646969892) (lf 1638472)) (node (lf 14966579351) (lf 140200686117039) (lf 8523833403) (lf 14966579351)) (node (lf 3557072901) (lf 8560262138234951729288) (lf 3391779) (lf 3557072901)))) (node (node (node (lf 78582687194285503361908741) (lf 819750800968704162) (lf 1728595) (lf 3506485)) (node (lf 46730922074131) (lf 3691421747) (lf 15101305045) (lf 3539301)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 57731273269289) (lf 7969714099905612644488)) (node (lf 106113677910169) (lf 11806492703664705601568) (lf 3162371) (lf 106113677910169))) (node (node (lf 40133852274697) (lf 11879653543) (lf 1531270608053633044) (lf 3375425)) (node (lf 117108257235091) (lf 12550824083) (lf 1144037465621446814) (lf 3449251)) (node (lf 18143888236557) (lf 12685107381) (lf 140203773452463) (lf 18143888236557)) (node (lf 1335331) (lf 5704818693) (lf 3178761) (lf 1335331))) (node (node (lf 86321394720901) (lf 1433647) (lf 999917878962077846) (lf 3342667)) (node (lf 17044108140563) (lf 11437512784544503480342) (lf 1013430876934635680) (lf 123155772080156)) (node (lf 2080595991) (lf 34638576148511) (lf 13651140118577370775602) (lf 2080595991)) (node (lf 29139809902627) (lf 44535120453641) (lf 3424537) (lf 29139809902627))) (node (node (lf 10805715081) (lf 16040583343) (lf 1827037) (lf 3539287)) (node (lf 963857191877664914) (lf 105565331554472) (lf 57731273252903) (lf 1835104)) (node (lf 35736342749213) (lf 140200551866551) (lf 2089087) (lf 35736342749213)) (node (lf 1368103) (lf 5436448837) (lf 3326247) (lf 1368103))))) (node (node (node (node (lf 1335429) (lf 56628540137507) (lf 12249052440094493409292) (lf 3522857)) (node (lf 1812127763) (lf 35737416622121) (lf 122060556353690) (lf 3375457)) (node (lf 1261021641035644936) (lf 1531963) (lf 131407143526599) (lf 1261021641035644936)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 115457138711704186634747966) (lf 35736342732825))) (node (node (lf 11074117765) (lf 26940786663433) (lf 14430150867) (lf 3473719)) (node (lf 29139004497941) (lf 3691405347) (lf 53332690001951) (lf 3359083)) (node (lf 1270046982769172498) (lf 35738222026781) (lf 15638012073) (lf 1270046982769172498)) (node (lf 123705863938201) (lf 12953575601) (lf 3285391) (lf 123705863938201))) (node (node (lf 110510650499205) (lf 3959775267) (lf 990909030104334484) (lf 3547567)) (node (lf 99516339658901) (lf 1387137825643986964) (lf 70925010329633) (lf 3383707)) (node (lf 85837127663780156267462668) (lf 864795044787683484) (lf 130857454665904) (lf 85837127663780156267462668)) (node (lf 6644097059) (lf 56630687899719) (lf 3260687) (lf 6644097059))) (node (node (lf 1433745) (lf 7449468971) (lf 123709622509769) (lf 3277139)) (node (lf 47832447000599) (lf 855784546461073558) (lf 6913024035) (lf 1474612)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 8523800679) (lf 10805829787)) (node (lf 2751766533) (lf 114912455614661) (lf 3277083) (lf 2751766533)))) (node (node (node (lf 872488965) (lf 127004935774371) (lf 53331750363153) (lf 3457325)) (node (lf 10403094675) (lf 35737416572945) (lf 53332555702301) (lf 3514795)) (node (lf 10805780631) (lf 94905178124558541550665754) (lf 1071984270166999206) (lf 10805780631)) (node (lf 53330676293661) (lf 35738356260897) (lf 115457101795695841518534718) (lf 53330676293661))) (node (node (lf 1122313) (lf 57727649128457) (lf 14430134419) (lf 3391803)) (node (lf 46732801155093) (lf 12550840499) (lf 15101321375) (lf 3342703)) (node (lf 12550643867) (lf 4362575925) (lf 69826438324327) (lf 12550643867)) (node (lf 123708011454617) (lf 1613893) (lf 3424517) (lf 123708011454617))) (node (node (lf 110512261177481) (lf 3288686605) (lf 12618104422856248672278) (lf 3342663)) (node (lf 99516339626117) (lf 846776247694688404) (lf 12987084341976450695200) (lf 3506559)) (node (lf 103914654638229) (lf 35738356244511) (lf 974899) (lf 103914654638229)) (node (lf 15235063971) (lf 127008023060679) (lf 3277077) (lf 15235063971))) (node (node (lf 1140957193) (lf 91277957943850287122169894) (lf 123709622493337) (lf 3473749)) (node (lf 10256777044239291965458) (lf 12953510057) (lf 195720049868868) (lf 1490998)) (node (lf 10671579287) (lf 140200686117051) (lf 7986798647) (lf 10671579287)) (node (lf 2751766533) (lf 8560262142083443769540) (lf 3522845) (lf 2751766533)))) (node (node (node (lf 4630618117) (lf 100617059360931) (lf 14027399313) (lf 3391797)) (node (lf 1220629) (lf 11879653521) (lf 1843421) (lf 3424613)) (node (lf 119307280490633) (lf 855787295844221098) (lf 1908841) (lf 119307280490633)) (node (lf 53330676293649) (lf 70922862469153) (lf 140203706269886) (lf 53330676293649))) (node (node (lf 40133852209157) (lf 10920940888539839889416) (lf 51132995510293) (lf 3522875)) (node (lf 46732801122309) (lf 12282388643) (lf 14967038111) (lf 3424627)) (node (lf 837756402579759250) (lf 106115557187765) (lf 17114718439) (lf 837756402579759250)) (node (lf 8265006124671624773784) (lf 4899512325) (lf 3522821) (lf 8265006124671624773784))) (node (node (lf 1946296333) (lf 1351112876781551628) (lf 999917878962176198) (lf 3195211)) (node (lf 6641530511650192507012) (lf 11437512784544503578662) (lf 1013431976714764448) (lf 100066027552796)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 811091) (lf 8117414155484147122316)) (node (lf 15235113123) (lf 1646665) (lf 3326231) (lf 15235113123))) (node (node (lf 5436219409) (lf 16040452267) (lf 1008925627905638552) (lf 3408215)) (node (lf 118209782145171) (lf 12953493657) (lf 195720049623076) (lf 1736788)) (node (lf 14966841503) (lf 140200686117023) (lf 8255266875) (lf 14966841503)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 3211559) (lf 99517145063587)))) (node (node (node (lf 10000343173) (lf 1035923583082487970) (lf 5839167571) (lf 3522869)) (node (lf 29139004465171) (lf 3959857203) (lf 15101304989) (lf 3359079)) (node (lf 1269787) (lf 855786745484361882) (lf 7047028777) (lf 1269787)) (node (lf 123705863954585) (lf 96718788228421268288176160) (lf 3195139) (lf 123705863954585))) (node (node (lf 40134926016521) (lf 15637749927) (lf 12544200348022960848916) (lf 3408193)) (node (lf 99516339626131) (lf 6863008549520194945170) (lf 1843297) (lf 3187075)) (node (lf 51129505521691) (lf 12685107357) (lf 139654017630382) (lf 51129505521691)) (node (lf 2617548835) (lf 117111478853765) (lf 3227913) (lf 2617548835))) (node (node (lf 9664831620) (lf 3288719403) (lf 999917328870719638) (lf 3457357)) (node (lf 30238247673875) (lf 12282388631) (lf 1859683) (lf 1277980)) (node (lf 4228112411) (lf 69823216705591) (lf 1859795) (lf 4228112411)) (node (lf 2751766563) (lf 44535120437257) (lf 3490073) (lf 2751766563))) (node (node (lf 14027071633) (lf 8781505959783715651750) (lf 1810643) (lf 3178845)) (node (lf 963870386419859607) (lf 105565331554456) (lf 61029808136231) (lf 1884262)) (node (lf 35736342749209) (lf 140200551866543) (lf 70927023824959) (lf 35736342749209)) (node (lf 30239321546787) (lf 6241787981) (lf 3375401) (lf 30239321546787))))) (node (node (node (node (lf 1335443) (lf 56628540203047) (lf 1712209) (lf 3375405)) (node (lf 5570224147) (lf 4362477609) (lf 1810525) (lf 3408225)) (node (lf 1261025489527685128) (lf 67624193450027) (lf 131407143526567) (lf 1261025489527685128)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 115457138711704186634616894) (lf 53328528777241))) (node (node (lf 13221601413) (lf 57727649128487) (lf 1745107) (lf 3506487)) (node (lf 46731190542357) (lf 3691405331) (lf 69825498701855) (lf 3391851)) (node (lf 102815008792731) (lf 4094124085) (lf 7449960491) (lf 102815008792731)) (node (lf 123705863938193) (lf 12953559217) (lf 3326211) (lf 123705863938193))) (node (node (lf 110511187370117) (lf 7181131819) (lf 990910679573102740) (lf 3211591)) (node (lf 117108525703317) (lf 11363464594523139899412) (lf 70925010313249) (lf 3408255)) (node (lf 85837127663781805736230924) (lf 1564735) (lf 1007735) (lf 85837127663781805736230924)) (node (lf 87650737709102135901454371) (lf 179226167279687) (lf 3293455) (lf 87650737709102135901454371))) (node (node (lf 1433759) (lf 4228243495) (lf 123709622509721) (lf 3375445)) (node (lf 47832446984211) (lf 12953510069) (lf 15504007331) (lf 102266795671606)) (node (lf 10805829783) (lf 106115691405495) (lf 8523800663) (lf 10805829783)) (node (lf 335909) (lf 119310502125765) (lf 3391773) (lf 335909)))) (node (node (node (lf 1409359877) (lf 100617059377319) (lf 1513254010118275088) (lf 3522861)) (node (lf 12013707411) (lf 11879702697) (lf 51132995575837) (lf 3539297)) (node (lf 10268893321) (lf 94905178124558541550600218) (lf 1044962122311188646) (lf 10268893321)) (node (lf 35736342700049) (lf 70922862583869) (lf 17114710238) (lf 35736342700049))) (node (node (lf 13745036271621) (lf 10920688686960707141640) (lf 1728659) (lf 3440955)) (node (lf 29139004465157) (lf 12148170915) (lf 140202833862871) (lf 3482023)) (node (lf 10671579283) (lf 35738221977629) (lf 69826438324271) (lf 10671579283)) (node (lf 123708011454609) (lf 5167980613) (lf 3449251) (lf 123708011454609))) (node (node (lf 110512261243017) (lf 4094042149) (lf 12618104419007622332438) (lf 3408201)) (node (lf 117108525670533) (lf 1499191) (lf 12987084341976450596896) (lf 3539327)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 1007715) (lf 8117288054694580748428)) (node (lf 11476983971) (lf 14362935495) (lf 3211543) (lf 11476983971))) (node (node (lf 5435957261) (lf 11879702695) (lf 119311307448473) (lf 3490133)) (node (lf 87421443301523) (lf 12953510041) (lf 195720049868836) (lf 1523770)) (node (lf 12819095707) (lf 106115691372719) (lf 7986667575) (lf 12819095707)) (node (lf 434213) (lf 7969930299079227113608) (lf 3490079) (lf 434213)))) (node (node (node (lf 2483200005) (lf 127005875298467) (lf 15101206673) (lf 3424565)) (node (lf 15944596496403) (lf 12953460881) (lf 1810645) (lf 3457381)) (node (lf 14563877013) (lf 855787295844221082) (lf 7047274569) (lf 14563877013)) (node (lf 88521357631641) (lf 11806208975238779502624) (lf 70927023611969) (lf 88521357631641))) (node (node (lf 40134925950981) (lf 10920940892388331929608) (lf 1531274456545771588) (lf 3277119)) (node (lf 83417800140907063963435012) (lf 12282388627) (lf 17114587295) (lf 3539315)) (node (lf 1286173) (lf 12953559227) (lf 16040911023) (lf 1286173)) (node (lf 8265006124671624741008) (lf 5704884293) (lf 3547567) (lf 8265006124671624741008))) (node (node (lf 1946263557) (lf 1351112876378849292) (lf 999917878962176150) (lf 3244363)) (node (lf 7822122132367603810436) (lf 11437512784544503578646) (lf 1013431976714698912) (lf 102265050841116)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 811059) (lf 8117414157133615890572)) (node (lf 1351717) (lf 44535120453701) (lf 3375385) (lf 1351717))) (node (node (lf 10805715085) (lf 12819226791) (lf 977398781112287384) (lf 3424599)) (node (lf 118209782210711) (lf 12148088985) (lf 1892455) (lf 126458199326806)) (node (lf 1318945) (lf 105015911309487) (lf 1810621) (lf 1318945)) (node (lf 99517145063557) (lf 8560262142083443753096) (lf 3227943) (lf 99517145063557)))) (node (node (node (lf 11074084997) (lf 1035927981531652258) (lf 5704933395) (lf 3359031)) (node (lf 46731190509587) (lf 3557187619) (lf 14832803997) (lf 3424615)) (node (lf 32437673631771) (lf 1548349) (lf 15638257865) (lf 32437673631771)) (node (lf 123708011454623) (lf 11806492703664705503264) (lf 3227907) (lf 123708011454623))) (node (node (lf 40134926082057) (lf 8560081976655523119240) (lf 1531274456545656852) (lf 3440961)) (node (lf 117108525670547) (lf 1482805) (lf 53332690051153) (lf 3219847)) (node (lf 15944730714125) (lf 12953559221) (lf 1958121) (lf 15944730714125)) (node (lf 2885984291) (lf 13423386756) (lf 3162383) (lf 2885984291))) (node (node (lf 10470137988) (lf 4228259887) (lf 123709622509781) (lf 3178833)) (node (lf 47830433718291) (lf 12819292327) (lf 843875) (lf 1376296)) (node (lf 4228112407) (lf 69823216705583) (lf 1859763) (lf 4228112407)) (node (lf 3557072931) (lf 57729259970569) (lf 3522841) (lf 3557072931))) (node (node (lf 7674638256168252833928) (lf 1450033) (lf 1810587) (lf 3195229)) (node (lf 1253401) (lf 100067639099544) (lf 108203214782563847118798886) (lf 2080894)) (node (lf 53328528793625) (lf 140200551866527) (lf 70927023595583) (lf 53328528793625)) (node (lf 56627600613411) (lf 5436448781) (lf 3408169) (lf 56627600613411))))))
set_option maxRecDepth 524288 in
private def p2202838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b042d1462d8d8218b20b1c68d02c5022634680888c231a3433c44058d5e10122f9c6af0d4117c635786528a531b1429441c78d8a071a2adc6b70ab517be35a855a8b971acc2ad45298d4a14a22e3c6a70a51108e33184228b87199421144058cba1012136c61104d9071e2f881c68b7f17cc0e341638bde058a044c5cb011101862e380608b6b16fc03045ad8b86018200dc5b5003516ae2d6801a8b4716ac00d40018b4600022d3c5a700011c7e195871e8e0715bc381472786461c9a395c5190e55203e213880e8f6f0a8c3db427584ea0922424c4df09fd211e20e80e508991f162e985c58b8a0182358c0010f8a173a2cec59d000118d632286348c571b1431546a98aae13ba32ac6c50d61178e050871c8b3f048c000859f0bc50fe61fc85330caa1afc354477f88f6164a264c77f058507460e88562886710cc21b43d789920f5c22548458a56144a421c3cd08b5171635585c490830a6c3ed483f88fe0c5a41ec51f0a6a151241dc3cd08a910ce2aa843309e120e620e8438906f11f423d8454906b0e041c18068905b20b427948338a9a152c412483181b2115a417c5350b1d20b61d683f690570364414c4a108ad166e35e859b000116f635c85bc904f10ac22c48258586208e39e84389043127c2228447084a11e240cc0a51031196e32d83f8903f1c941cd481d815a206240dc24906391fd626f85190fb21fd427748198212205e30a82c2902b0a7419082c290270a741a485de90231184221480f892e1212406c68909a1202e34b84ec90130d2415183970e4a177a403c5510871201607080dd0e39200e0f587888fe70ec43f9477f8ab210e2301c77f0c05177e072856f05ad176e35d85da8b6f16dc2ef45c18b820182400c615021116c62d886028c3f0614053861e8fff1c8411c46018d7618023fec0a70fc91fee11c839f0e431c8430047f9864a1fe232bc65707f11fe60c2839a8fef13d43fac6930bfd1fce26f84ec8fe3130408147ef8326040a3f6c48b0fcd1fae278855508751fa61d887788fcf0ec421f47e5830e1f8e01f81088fc302b421d47df83de1ef232cc323073116961fc85a50cb10d66100835905a9177634685dc8fbb0c9c14e87328e77067439d47db8ada080c16a47d98a32080c11847518aa615343a847d78406146c11a47d5892e1f52339c0ad059118de362867286cb01841b285c50d5618da3eac42708891f4e19f85788fa312bc2c747cf895210ac22a47cd884e1102361c6c30d8a184a14bc41109a50a4614b829100d11f2e20a80688f930a7419082c08f8f137c27747c58d7e16723e1c16f026906e62ae850e836b06d403181b88b17107422645898b16151c2c447c18ae60c2a3dfc54d0aa6161a3dec4f10f771c6c16047b983d61b92335c6bb0cd51ede2b4835d05ad1ed624a85788f67106c22b47b1824e0de418b47af8aaa13ca3d6c3cd08b917ae32a83f88b6716cc2f547ab86421e323d4c37d06fe01a23d3c4af0b251e9606387a3893e109422145d5867a0c5a2d4c5d507f216a432d478186d21e023d0c4a30b0d1e7e0b28793862e0c6c0b487928f3b127c018c33d0af100be01780310dbd1d5612c87550cd51e6e24f876d868215e22d7c41108e2136a017c02f0b5e1db23ccc37306ea01a23b6c7690da5185e39e843a8b5f00bc36980710022003c00682f10eda1bb414d82c50c2e16bc305832d04b11e5e39e82c68f2b0aec15c80088f2709cc03445e78d82179a3c8c3a103631dbc164416b89a6136c0b581b08f1f14d42c8464b8d56192a3c6c349072d1e2e1e684588f130a6c162478786e216423c2c2c50f071c6c278478186d601a234bc6970d5e19b2147c28f00d11dfe2d886188bdb16dc2f6460d8d5e1832349c6c10d251df621384428ef70f041f94779883a10ea3bbc4af08ad1dd62e785e18d7e1782304c6c10c111d5635d860a8cd31d5433447738c321dc62d8869709e51dbe384863c8e5f1cbc2f3476d85ee1b923b5c46f0de91da617c86f08ecf104426d476584b213cc30586958d761a523b1c2f70dbd1d8623486f88ea31d441cc439d8e860e72393c3490e4d1d7e3a686848b73113433985b90bae040a30fc2d70206187c36285d68ebb01841fc85c10d7e19523adc49f0af11d6624d84428eaf1904345c68d0d151d5636086868ea7109422c47518b0a1d0e3a186c28d3f1aec34f46298b6e18a23a7c48b031a13323a6c6c50d851d2e0b6809101f11d2621284568e8f1b24311c6bb0c451d1636486778d7619da3a1c6c50c7518762db861c8e83109422a473f8a82135a30ac6150d82176239ec66f0c351cee0d580688d631ac42ad45bb80c2010c2df86bd0b751ce606882cc8e6f19342e4c0610b52172239ac1ef058103be07780928e6707ac160473183260e6a337c5b30cdd1cbe360863c8e5b105c26b472b8ada137c0f3820309de13fc394c6910d3b1b1434e47278ada0a1c101839705aa1c9631d87238d8a187a0e6c1cd09d11c8635d863e8e3f051c0a180570242047c38ec00100c2167435f85c08b4300042cfc5a10b3d1c6e30c87198d5e1a5a38bc29b0585190e2db86428e2b0dc41bd83448e271b04334471180c601941c2470f812a0b32386c00107f2167c35c86568e1716bc30b47098d821852383c1a7033201a2382c1cb04911c0e07484a506a21c06226855905ad) (ReplayFast.packedGroup 6 0x128c451413382660aec00380030cba09cc18d40cf819e002249cc441088600a40458008926f158422a4935814e1fb2106c4e7041a1432490c28312411cde28b87368a53091c2944933877e1112498c42d01ea1172497c40d099d0ebe1d783b50e19247625189230aa2112a29ec53d0a890246048891c925b15941aa85310b09236e0c6848b11b524ae156833b062d21ae2cb857310aa0a8c4354929890e15e2493c52b0a21249622180c1001109ce139824891b7236c26643918e2620e212ec19507220c2c0df825d0e39248e2cb87a0924317142f2875d024615d4186491f86760cfc377834f0de124760b680fa923702a401a81088eb3117c3ac49198956164a010c021078123be212845f11dd148e29183cd0a2110be195830c811b10bc04684848ecf11ac3b349178876155427645c38cae170c2b88654911f1384447491592121e3c14883730f9514ee29d83730b21244e0fd823e92230eb4279416184be1344266807502c216b2487c5f70b59243602783f492170274161483d83d613d23e5c83d12121f2a3a9c3cd0ea5242629a858f02ea1642483c129090924163ed82030aae13fa481c4070a89240614d82c091ff1d0c39848fd840207f438e48fb895e115422d842d01f205c42c948f991521702227c559089d1d7e2c3875f099923de04b85a091eb06541d048f3814a0614400c80105911aa635482c091b7236c34343d78d160f5c21b48f1856a085c17248ef893622c222cc45908aa05cc04580f891bf237c39848e18c4e188c30886c911c119a6334843691db15c43ae48eb883a112a474c4250881239e0ca839e91cb03942ef855908991f1e0f587c691c7165c398863b0c6e1d34470c44d0aa21e82426c48910991d5e3ab839e91bf1dbc16148dd85361cca46dc7130871236605a871c91af064c1cf48d5883a10e422587130ce9036e28e83b101b5234e05686a491a30a1c45346978d2e10da06dc0ad01b5233e32a8612919b061c08147258fb61c941cf48cb8c7e0e5a3ffc7ff074123261a888c783020e6a462c193103909e613b82790b21230e2a5841d083e14042ce8647078d22fe1d8851d0fce1a5c27a401984e222fa009c0a9002604242ec87090e260b1400c87e0916f07cc16240138022004c45b48c1857604ac18b48a38bbe228c31c48bf839e0922147c295051d1cc62cb8730917b00d438e48bb865e0d4c35248b985360d4c16b40db83d6036c2ab8555116f185c16240db83d6036a45ac54b10a122ce20883f691631104457c44300520efa3a9c0f10ea522b615a82b7001122ae07180df0e3922a615282a70b39229e0f387f4914b09e410d48a38c22189a450c0f5085a1e2a44fc2b1055e002244ec11f02f2050a44dc42f0562158a44cc05d02ad225e270885282b30d340ac839a912b0aa427185ca912709a4130823082b30564186489184c20fe21acc2a306b10d6e15180e106b5223e32b84e30b41223608e815091170a141aa83989113147c27382170a191fae3498713077607b43f5488786ba1612442c52f0b0905fe0bf80e1020d21f6271887c86b70d6c16b48838942161a0c1c03903060422440c41109ad21fe14e86b690fb0774277487b8b42216243cc039031e042243bc1d7046121d61928873831a0e6a2d2c4010b4908de1188011046d21c61a785a290df0b3415583008d030ff41fd843e8cc7196c2d382a90cc5100621c8401087516962d28681092121b605688148d63107420f86b101d921962b984a710c921ae2f786c890d302b442fc32110bd219e06c810290cb0d842c348638ace1be212ac24104a91a661a1857881b713c434d86990c3a19bc16285590fc102260f186730c32183430d828904b2094c02c8057015a0a741228243048e195c32d85a10b92107c09080db0111217e40a834f10bd180e301823890c30d3c40a83210326217e3b7839a90bb078c3c8485986aa0d5c2d647fd814e122c42c87fc90b71a6c27848598bb21c4c3f348578e3213ba42ac573069e1e82429c1e709dd1b6e0c981850db52146053848b0871213e2b987a081af001406b47c78a321f1a426c0a1016a1c32425c3b109e1211e2d384890cb5178e0ca81db03d2178a204c40d08121b123d0c5670f411fc62d6864907911c9e072841d0c26186c31b85dd0cde1c9a39bc4df0a011c9e31c87f108711c3e28e83b10fd505be0b7817509091b16253875c8d8300e40c8810889cb091427281c685130a2435fc05504b11af620f84388d770ec428e84f4819b091418540bd819a02f400446b98c7a1c2439946b7815a0b0a35ac42b08ad1ace2ae84548cb3075c38745a3850e19621d9c0b100ae0ecc01b81e50b451abe121871c87971cdc1e546ab83ce08e2353c56905a91a9614d867905861a863848620863b0acc1bd831c8d1b0a7c15085a08cbb197418b468389c21952331c4e30ca90ae623f866305720c6a33fc561088919e614d82d68ccb0a6c16a46638012197415d831a8cbb04cc004465385461c9a31cc56f108d169e31c85a68bf718e42fd40618d060182000c6ab0001108e35c84228bef1ae42fb45d18d721742324c6b90c9117ae35f85ea8b3b1afc2ce46458d7e19fa2dac6bd0b69006e322801a8c0b1914302460f8c8a183a2f7c6bb0bdd16ae35d85aa8ca31aec32845cb8d82172a2e3c6c10b8d16fe36085be8b47)) (q (ReplayFast.packedGroup 6 0xec437a849711d10b1607882c388561e2a14bc33d10e21bba054c0a9058a1e1437e856d11f5033e23284af052d02a63c286fd0ada1bb416180a90dfe15ac257837101fe0afc2a5854d0eb21e9c37a88350d6e186c337898d0de611942098866817f02fc067449389260cbc19086d685870b143c286fd0ada1bb4161854785da1bc2161c7850dfa15b4376856b08921bdc16186f5015a1bec2a3854d065a1adc41986130c36122c31585dd0246269c1a3837b0dde0c340ad8774934f1bdc3c289a6922b0db419386ee86e30cb437842c3922a0b0c37b86fd0ada1bb41b889a7933215ae37c856b0df9245648a86f7134b14d44cfc4b30b1d26662598592922b0b0c16286f90ade23ee17686ec9043110c1f384448fbf0dec15982e48ee30eb43ea42c38de21bdc07f85490a9a1e1437e856d0ad61bb437c832d09721dc437985170586025405286dd10420eb43ef42c38df61bdc3c286fd0ad61be421886f112760cb42b686ed09721dc41e881930a9a0b0c30d85dd02060364259845c8ee30b142a4854d08c214940268415133e0fdc16183ad0c3207bc3b847858dee0b1429085350f1e24242c7828f09661be42b786ed04260e0428887cb079d0b1636f82c513321e1437b44d988ca13623c2c0ff057e269437c87590f4e1bd41b880db0dda1bcc2b684650dfa0f3447d46eb86e21e3a162c6fb0dd602b44cc82bf0a9615343dc82c48dd71bec4cc86f5134e1e14379803f132a0c7c1a086eb0db91e1637a878513311e1e1e685350a3e1e1a3c2c42508c202a437f82bf0f72245437e8519092e1e124d3c6f901521bfc4cc89a58ade1bb41b8856b133b1e3c37e4995892e15e23e8c5350fa11d66257842508be126c3ac8457134615e426a808b029a0352433c49509a5218627785190dfa14d4255858e888f0ef422348198566158a37bc0a90dfd12e641a85930b2212e429c80688dd7153440c467d8a6a143230ac6150cf90f7e1ef84ee8dd3125c36cc427116118562b686148cfb1bac2b786f68c2b15ac374459b8906115a249c6d906521bba091c0ad0fdd02a630a86df0ad21bb417686f10152159437e85670df2048c4ce86f30a96153419686b7037f1cf44c6412381521bec05685690dda185436f82ed10c21bc437782b3065a219a054c5670df21bd405485650ad226941ea88ee815315a437d86ed0c2a1b7c2a3854d05da1bc42cb8193134e1bbc430834f0642262c05480a5013218ec31e86410c561c24345830b061a1f240df89950b36000433e85e50926048c25383fc934f185436f85690dda0bb437886fb05660cb443380a50dba264c01848678c2a1b7c2b486ed05da1bc40c985650dfa084c2a688df05860d1c30d82e50bba219a4d1c4410052110a430c2ed0de2165c430499f812a02943d186dc9337125c45847e5879a11ec3a04615857e1ee42b3899f086224ec37c899b0de215a42b2854d134a1f944c9849b014a185437d47e58a3a15343c2857908be0c7c1a087330df61b7430d80a51345185630a87e48f0b15242a684410f0a110a4d2c4310df21bcc23089968f0b02541d68784934717743f249a1885625124cfc99b0a96153437886f5015a267c37d81e3058b0b1430d866f10a2254c36e84870ed9267e2b386f90aca1bf406d899d0de51dd604281230eea03b24cec3cd08ca1f3a4cdc38b0442266607f82bf0605265e37e86f90dda24ec37a86f3079a263c3a0847b0ac611042218029115926560c985970a8e153442f834f0642262c04c863b0c8218ac345830d099a000425385e50245185630a82c493271bd44c8c49f0db90ff626683fd099d262e1a7898a931f139c2ae83cd08c21e2c3a0847b127126361d887e093170c841cd48e1894623824c4c5a70c99234e07288d2930f0eb427a465d8cba0c5a4abc9570591243e487820a930b138c0e34105820a18544014983865a1d4435c83989033061c40c498183c60b22439c32f10e525fe02085bd0b591ace359851292fb04ac46082e1012525ee0ca85c892f3080c1694959854625624bbc6930fe525d60f582348d4f0a6c1a986a692e706144044971850e078c1294115822a0074028471b83d61f1c38d87c892df07ac3dd87c692db0cb414d88de92d705dc1cf42db8ede1c5a169c2db0a9a0b4a4b4c00711e2043407d4967821623c2119c26904c208ca4b2c6150205258e2ab854905a9258605686d292bf075c277495d8536177a4adc0a5030a1e424acc35d0d4d255e057868c92ab18541644953815a10e23f5c0ab0fd5254609681528323064401c8106929f04b418b494d8b8a174c07641db83d2076c2d047878a22142c27387870a76086a465c60111951a7e26f85690406146428086a30d3e18a4364894b8f7e1f6a355c51d0d55252638c87c6917315a445c46598ce21a6c21d865909e1251e24580b3083a20924a2c12d0909238e2b388e28eb310943ac408986660222461c5551185238e25188e290d7159c435491d8ace2472380c56f0e0123962b788e4920b15b448248bb8ad222ea49cc55d127123ce19788f289cb0aa427247f38a2e1fca42ac59710a91e7e031879e928700e401988f88ab718a42ad48238166122c41182c69283186438c8704927f0394466481f903e199240bc817020524f631f839e92771bd421286f88e0b137c28b84ee8cbb0da4382831a84e7) (ReplayFast.packedGroup 6 0x1f22025c6e50dbe165c1bc837700d201ac0d0811b00961bcc1e2870f0c6e0cb404140478df20bac37280470b2e1b7c36e8197831a0cbc26440478b2e209c02d84f7056e065c02388ad042a0de4419421580b613dc15b81970b3608520cbc05b01e2046c0cb81a100d2165c36f877505660ddc17281fb02ee165c0f182870ee218fc30085190461085602380f10b2e1b5c4568009042a0b941bb88278eea1b7a3b8c32d0ee11036206898a856f03c41e8882681270adc049405b85e2016a399c41b0aa2220c22e469789be0ec434b84f080b70bac378805b0df5085e46787c880b71b9437f86df00b61ccc36e876b0dea1bcc23182170df11ef637788550e86262a399c32d0b2e1ef2264c48b01660dc431e877086e31c2438984c880b7165c196805b06e21be439986ef0ae60d3c14e88550d9e190c31a898b061a05dc08e876b026e11cc4c98297018e0542399c76b067a0564239437180b60cb42cb87330ec221743778573069e0a741b8485d8ec2128c19685970566213e14f884d868e20ca3c3c60910290a7e1438399053e18ea399c43108e50a7e31e874d0e121efc399405b865a165c02d84630dea1e1c3ba84630dea1bf42cb82b30f620a1c0f18271068e0ddc406898300d218ec31e853100d61d34384873305920a7c15087bf016a21162ce84a70b8109c61598832839f073c1384833825a175240ac32d12e1073e17281cf06291d6619e86e1825a1d62249c18d10ea0e6c24986e0901b0cb43c2c287073109c6172831504e208723b8c2870741062e0c5892e8c9305ec0c485ac83b7076c324474187fa17aa390c357118d1c3e25188ea8c93255c16041e98f9220541cc81e90f09172e1d886930e2607ac2e545e38bc6205212ec25d0731172e27884330e1e1384271884c88670ec4349871308661f9a289c1810999016e175805a873b0c7c2cb891f06761bbc143839d10a9082e251884f0e8a162a02dc2f100b507160e2820a889716141fc888b0e42224a206c76f0f910f5e20e86c70d9a1c4c30883d686e3215436786430c3a18d44c58399102a1f2405080b504b9016e3a086e50df61bc437f86df0df2165c251805b06e21be42cb833d0dde21543678643052d016e37d86ff0e821be425186e50de21b7c2cb805b06e31b740e0846f042e1bca16fc8750e86215210bc4a3031a0cbc2cb828703c60e843c8863b0c7a1904057874d0e121a2c39984cf0f7e1a34206885883831b9437a841d06e1016e08b86e50de21bfc37d85970e821be402d849f02b21bbc2b9829d06420d3c42a86cf0c8618d44c5830d02ee22320acc49f05661ec425d84271289016e37286f10dbe1bfc37d85970e821be437a841d00b61bbc2b9829d0642215436786c70c86187431a85cb1116262c40a82c102b207040ca80a111b1016e23986fb0de21bfc36f832d0df2165c25186f5042e1bd437c84a30b2e0a1c02d80d90b1619ec31b864311ea020a02dc2b302321dc402d849902ad085e196811105660f5420e84f70ee201ac04186370e9a112c1e183c9042e19240048859118225f42c482df0aba2112041c1e3050e184c31d873305920e64041829f016a21ea10bc4e7042e144c295828713060d1c08888f08e83118c37286fb0de21bfc36f86f50f0e045c3a047878b2e0c7c3c387bd8dba063405987a3850e21723c3c597067a1dd637781e30ee91e16050825c8e831b7c3a082b30dde1bfc37886fb0b2e1b943dc87758f921dbc43847718ed21ec4034476984320ddc17247418e821b7a3acc49902a11d0637286f10dfe1bec2cb84630dea0cb414381e30e821bc414384690de6118c37a83b1093210ac3ac811902ad1d66029856309ba1d923a0c6dd031a02cc3c841f7865e0b22049c42d01ea024c241893083eb07d40fb80088b370adc21680f50b36024a203c66b080e203237bc4e70eb11bae00f802b07e1034e06887a28183030406980088a93218c37f43cb8256024a1b8c0b311b50b161e583e08153068408d4079815201e436982c50dfa15b40d442c581521b4c16286eb0dda15bc37c807907160afc3b486df0f720dc43b084630de61bd41d8851d0dee24543c74371857e01e405486d3058a0e2c3b486df0f721bac376856f0df2152437a837100f20b143a0836d0dde02a4369838b0ed21b7c34d861d0fb90dc636f83710f0e1bca3a0c78f0589152616286eb0dda15bc2a486f88dd701e437582c581521b4c03c86ff0ad206a617786ec833706a40cd806880f30b1403c86ed0ade1be42b689a50df9153624c86dc8a93109424b88b1079a12cc3a0407981521b4c1788078898f091438e40798de201e436f832d0dfa15344b7407980f2269416240798de20b1415f86df0f7215242a680790df60cb416086190e32218203cc2bf0dbe1ee437c856b01521b4c2a5854d0a6a1e3c196858f068e0e0441a82c10c321c2c23d84830e3218fc3b886f5128e0dc436e86f303421f2c13f8079072e0e640a784c7012a20923b8c549132a1c5427980c70ee11d6610b850e8def15242a687bc84bb060412e46d7809601a2162c2c50dfe15a437642c581520b1417886d286e315241b8441383f60f0c49342c58dfe159c37c85650dfa1bc436f80a90da60afc2a4854d065a1ee416086190e320b143b084630de61bd41b8c51d10950b1637c8549058a1bcc28e84f1075a))) (q (q (ReplayFast.packedGroup 6 0xd4c1a182410b0e1efc2c4854f0aa215cc2b882d50dde080415686590c860a1c1cf8533078a1ab20f4c3530406146426f805b0d3e1a443f983c70c8e19340f688a90fb618942f984ff0a620f1414381e883db07b411b44738e9a1c8c23944938532158441882d688e70f34421844b81b20f2a1edc6df05f60d4c12081dd0dc90f2e16982d703f6154c3df8585094214ac359438780e613420e4c93708aa0b342ae851f039108ce49b82cc806f1bec37886df008e0e1c231846f006e1b7437686f30df209040c68353094614741e4863b0c7e190439186370e9a18043458703123a1e843df85890316133c1fe82b707b623b40f68232870f0e1c37d43c9850e0cc41cc43878de20e1c36f43c5830225ea1c3c597006e0bec1a986f50dba122c0c683870df2128c20e874f0ebe1a1434785530e4618dc32188db0e060e7c058828d056d0e1e01b86dd05f611a41a983870c7a0efe37986f5091614740f38432870f06342cb8379850e0e7a17dc0470dd900de01b8047093e031c237811905f60d0c0ab87d506ef009c1df42dd930e1f5214bc4e1108d09062cb86f0841726241e441dd85360cb435c880c816f0ec438984330fce10dc0ee81ed083e00042e680b6806f00dc37d41c98a1e142c0e488a4822f0ab408b82cd09ba075c2784117855a158a01bc0370de104461d8869303ce225c21984f10912153c4b181110b0900de36f804704820a5c22484730b2e00dc02382fb0232045c3b586ed05ba0a64156889f0dde002c105885501d21b3c3218629056e0a3447342dd808e0f5407f82a586861bb42cb84f7057e0b3415281f90396049c37788550e86168a093c31b062a049c1c3806509322262152c41d094604dc005802502ae121c16e82e1054a0a9c3df80010d8e173438980b708710b8616a82d703fa039c2ce80010c8e17341e480b711a90b7620e86210c4e2384389861101ce10e438780b70792192c2e642b785aa0b5c07388fc852f011c120803709ee011c17d8119022e1d8437a86f3052e0a7e28e83b10b2e0a1c0f383990c7618f43a686930866225c27884890a9e112a14bc34306461b843774237877613c210bc4a707621a4c2cb84f10866153c2708489098216142f5839f11260a342e04037806e1bf2088c20107f100de3788037008e0bec36f811105320ab411b86ed0dde1f6c3a388548223011c01b86df089211cc17d81110482165c1ea84a3022e03fc3b586ed0a32137c101805b0bfa18ec34883430e42222c1cd82cd032a075c2d6823509e216f41dd80408223011c12085970946045c376805b0d22137c28c831f12be0b3202dc7230e9a252a01bc6fd006e00f63b086f2806f011c17d8111022e0f5423983d1007a1bc402382fb0dbe0d0c2cb8037055a08dc02d863b0f0900de3768353042e00da11bc353069e1b9a01ec2370de100de28d85970dea1bb41d884df09e21a4434d87230d3a1d3430287db120a1f5c15282a70f7e14c401b803d108908de36f83d507a208dc15683230ddd08de023823704830d4c3764237808e146c18f80ff0dea1bb41d884df046e1a440f384f0846f080c26f85970e461a743a687db12f2241439982a70f7e14c425380eb0b9e174c32c88a90b8a18141468236842f075c166405b85321c8c3a687db00b5085621683ca83d3080c1cf87250c7e0a6430088770599016e2b082ad08ba016c3734047808e1bfa0edc1ef0591073e19e8197893215e2023c2f1008d02a629280a882b30324004410b853a085a078c39b0c7618f43a687090f7e0b02054c41507e9016e2b98882808f1bec02386f08097057c226404785d6011c37e86df00b6012c05486dd086203c437c893b0ea6266a078c4a30b2e1b94197818d0ee218f4384810b0c120cbc14381e3053e1afc42c40a98862016c09b80a9039e1bba054c05b0f4a02a2025c6df0dca011c37e859701e21b740258095018602e40048967068e0cb40f181b1101903c637a86e50b2e065a025c6df0dca165c3ba86df0dca165c02d82b300961be4251832d109d012e19e82b30f6203c4025876900d206843ac4047808e1bea085c1db0542242a041c3fd0eb9011e378804705d6016c2cb86df0dea05643778573069e020c08580c70dba124c31d874d10aa161c37c893b1051020e175805b0dde0d3c37a8597039e04dc249863b0e9a215437c80f10105073e37a85970dba1e9437c88550d9e190c4384159808e1bd417586e50dbe165c0ac80c70dba063419786e5012a1e8a0acc1cf01e205620e7c0470dea016c0418159808e1bd417586e50dbe165c05486dd031a1dc431e86930f8e1b92054c33d02b1020e212845708f6110a025c2b7009609c2023c6f1008e042c04a82eb00b6165c36f86e5039e1bbc2b9834f0106217c05486f90ce21b3c2c384a109821ecc21c41cf85d61b9436f8597008e02540e786dd031a0cbc3d141cf8566165c04a832d03c60b24385863f109a2032023c0470de1070615981ce81530c8414e86430c3a18d40f4839a80970de41bb80690dae02a2023c59705d6011c251841d0096036416e82e1089a19ec33a86370cee190c34286c90e9e215436f86e50dba1bbc14b831504821e1a025c0470946165c17584310096070436e404b808e0bac02d86df0dca020c37782b3009620ca041c5970642215436786430c3a262c44587210bc6) (ReplayFast.packedGroup 6 0xec414242c589460a9e37c84a105410a962a883b1086d09962cb81930473133425186f909421cc419182a10ddd064636f81650326165c0c8868f0c860de2115c51d086506460b28193054a18ec31e863f0c561d3434985db0c020a9c0c88487091206e436080ab013608aa0dcc5970372128425186f908560a8424286ef023a15cc191830f0b0a091c13286c48373133c2c3840f0ae21d04330419182ca0a9431d874d0c7e180415381930b2e09742688191051a0b14161419182ca0a9431f85970326133425186f90942134412e863b0e9a176c30082a70de60b141618039032208e411780d90a2a14640fd86fd079a06e43d642c587f60a12161c40f0cc2197c2f585b50ae22212153c03f050e1aaa152c1650b2e064c1bc42a18932268214fc2710dc9059601b86d282af0094375815502ae10540b281b684cf099c27f4271818a1bc2120c7af131908de019810884670ec427941f3850e078c0d8839683bf20fc2bc41c9893225420d0c3b7087d062e306863082c3087c11f40c5806e1b4c37d86f5018a122c19681ef0df6165c0c988690dde1b7405682c90e1618fc398834706a609c4376410f8ae21c8c3a682d50b0a14b410440eb87761f82062c0370da61bec37a8597015a064c19683710c7a176434387210e620e843f784cd06a6058425185d101da0a8406240a18f06240201bc6ff0df61bc408780370dc9020e45788e8806f0cb404182fb06a6165c05080eb0df2128c0d080e903160634439881f0c76190431b874d0d16248c48e8589099e15c401b418b88621b744c980c70ef903ae1a9859701fe112421287a50dba063440f859706a621cc31d872311721904345863d0e12240438b81bd002e025404e859d0886173c243825d01d5020e05082fb08c60cb437c846f0de6062c2cb8353034203a4251808283170bec2cb83530142118c19686f90342039c251829b0dba031c0c581c90ddd062e0f7823701e1020e0c68873103e18ec320874d0d16248c2c4818b0ae209a404141c990aa08cc36781f30c86187431a81c881431bd437880a1021f0bdc00f40a18dca0bec1a98241003e028437c81a101ce03a4251835303be1c8c31b874d021e1a9c387858909fa0a5e29086fc81430bec07f80a0816b02d41dd8617052d09762538512839315cc190898b04ba1f2208bc0b507760a5c39e843e814311241a98241065a07bc48086130c361c2c391874d0cde18fc45c83990736232414f828b0506028420f81170802072214fc39911920a2c14187c501d5031605080c4852f02d445b42858cd61a543d78436846f05dc3ac42338f921b0c42a422b886a223c27941df865a184c31d871712020e6405a81df05160a0c38e410f89460d4c39186370e9a043c353870f0b1213f437e41f9831a0cc41cd41c9898223b42c3401f8df6007c378403784d213f40f4401f8392007c01b81f90dc9085e2cb82de83f3032c0f6c4970ef907a629983f90d5a102c2e441dd8f160f3422541c98dbe165c17d835303b906864708678821f1c8c31b874d021d049e20e841f01d5045e05086bc82231d7c26685510cd1043e332870f08261622062c41f1049007e00f86f080b7080c42440478406256200fc6df003e063412082fb06a61bd402384a3018a016c3ab4047803e00dc17d80ff008e09041a983c880b70a142458353031a1d3c3af86850d0e15442b8874d00b61c4c2c48437076e0fe2062c4a30e9d011e320868b04821bd43a784a70942063424584d10df218f431d8353050e0cc402386fd08e60efa023c63d0e2618ec39183530fb625e42ac82a70ea210dc075852d07f616a2015c2db0735007e36e86df0dea00ac1ed82bf05f60d4c12080ff0df2128c20e801f0d9e1b3431486110e02039c0238299055a227c16a86ef001607f44358297021d011e1a98047003e1b3c31486cd0c221c0c36585f30d8e1a4c3028643018a0d0c07f82cd03ae044437e811704820a94143896a822f1a4c35d411186a6146426f87db120a14c43ec81ed051a23e200fc047018a0d0c1a98241006e215437782ad059a044408b88e101b2046c00f81f90396049a08bc34310aa1bbc1208353055a044425187bf008e031407f87db0dfa08dc1524111834204b43c9410f8d9e18a43ed83d705c100ae01586de816f0654145839e8057011c17d86f507b60d0c062803701fe00ac250810f09ee02dc37983cd039102de15f8353048214741d881110c4218943918623016e16c42f8863b0d92130425f8217073e08ac1f1411187621474250844906a6090424982cd03ae0a7c08883230d8e1bbc349811682230ec428e84a706a60a1c088863d0bfe193c1cf8231032a130c10082c4821f129c25086f506a61bf4101851909be07a431086250d2617cc28083c3021e13ba0f4c4df0a32080c22487db12f20a9c06c80eb08b6173c1e188a90a021ca40f6410f83ae08ca015c3530dea0d0c22480c5048207a437e83c50de60f341e386230d92161c2b986ef055a0b0c166810f0a3e1dec01583f2878f0f341a986f504820b0c06c810f050e0b5c1e582d30aae0a9c36786c70c861a4c1cf8181032a23f400581ed0a2a1dea1e2c3530686090428e83b1078a188431186930d92161c08b85730ddd0f161d8851d06a60d0c12082370d9e1b1c3218693022e168c37741178856045a11bc3b10a3a)) (q (ReplayFast.packedGroup 6 0x1bd41968773024d010608786f5003e1b9403c857b07161b4c01b81eb065a049c30986190e1616c4306863f02721bcc2388411050e12542d784d304b205dc0d2873b09520e5c3b886dd04b61be42be828900ae107442c8353008104ee29b873b092a136a09cc01f0dca1b4c03c857b071600dc37a81eb065a049c30c87190d75043e00f86e500f215ec1c586d3006e13dc26f813902761bb4196813d021e013c29288b3075a07bc3b98900821f007c37286f509ee137c196810e827b01e41c58037065a1bd4238810f8de6043c1d881ef014104ee36982f102731b4c00f86e500f215ec1c580370dea1b7c0f5832d024e252430c410b8ae6042a093c7c905921bbc04a80b30dba06943ac40b18ede2402030c377029d007e1c582bf00c21bd436980cb05ee007c0f6409f89be156c3ed401f8af6118c2368549003d0186030856905bd018617080110dca1b4c05b87b5063e0d0c19d86dd0dde07943b182eb013d00be15187c1061a090c1228121023e00bc1cb8649027617dc2d0816503e209643068624805f0a8c3e08245048618ec31f872302ca17d42fc859d00c202c402b81f1077600bc2d5409f8dda0a8c14386fd027218bc319862b0c4619ac2d9863b0f6e25641ac839702f6062432485d1024e17bc270813d0242027c0a282a6827b049c47e80b1077610ea09cc1e705460a1c3e0830d048609141238121023e0bec2aa82b70312192409c813d02761d742d083b90eaa10f215bc1e7050e0e5c31d863d0e46179c3048959051223f415b875c85f70a8c186811f02421f0412281e7050e0044187839703120bea187c2a30da618ec31e87230caa1edc20d841d024e036437c85cf08ce1e2c2ce83b30de5079636980110ec60bac37687b506761bbc15183430dba0c7c05b82870fb6194c31086250c5a16c43e0830d0486091409086490b4207943ec42fb8f820c341218245048e048409d85c10b3a1d741dc876484d30a8c391862b0e9a25643e0858504d2149c0b285330bf61ab2170c35305bf1b9436982eb0dd90b6e10982e4858b056c042894c85871b9413986de83ab07542744165854615cc0b28958856f015c24780b1028d095619d82ad0312015412a8095059a075c14442558282047412a831a854f05ec3ae401b8146006a152c5170d2d0a7e23087e480b715b402d428d8ade0ada13ec51d0b95006e1da801a83e70cb40f9410b80f2042a139c32d0f4509c6197895a84cb01e43524217869e085a02dc51900b509862b3870e84bb15bc469424f864a25ca125c1eb0fe9072619e81c8846f0acc3d840a9809a02a2117c0790cf1085603c8664838b03dc0344145891e01640a240418bee16f434680410caa07141174209830a029c081412d8ae21544096417d8e7a1fa2021c17d0085070e14d86b6837b0ec428e803f050e079c3fb86aa8373210435088dc831f1274018417f87da008601083f482cb0c2c0e182088037015c0f880350036216a088c24b04f9043e28b86fc816f15cc04dc6ef00e70cec3da406f89be1464429401180221bea021c18f0b8100462bd838b086209c4372823702ca044402181d7002215ec1c5823702ca00dc16682ad053221bc1748597113e1bb4377800b0ae602dc0bf824f064618ec391862b05ae0b5418681bd01ba167a008c073012a010c11b816500de165c0c986df0dba02f40dd82e90dda085437c824f0c7618fc04d874d0bb61224081810901ba00442ce85a10bea195c2b885870b0a1284297810f05420a8c377409b8326165c04d407382ca08dc039406f82ca08dc0378111868601cc36e406f808608dc0b2838b0af600dc0eb822110de025403784890916121c2cb81110326093c31d863f0c8218ac3a685db0d161f8c0dc86dc849f165c127406f8b2e0444037824f8e62093c46b41658af60e2c0b2423786a608dc36f823985d21bb211bc1e7008715ec1c584310085085625182730c7206463a287be82ff0d6c3a38864815702ac11b40f5885a03d422b404380861bea096c5a5100d02de24580a7069e064c2cb809b0ff1010e14f804302ca0d0c36e891f00e7122c039409b816e01be320868b0326165c04d806e8223064c360828d0bb624f205bc63f0c82176c34583870211026e2cb84a704ba1d7c3438713100d01be268863b0c7a18fc3a687130bb6042421f868100dd010e021834f068e0a7c04d848b0dde1b74096892a81370594021834f06a60d1c14f86ed0dde0ba436f8287125604740c98597013601d419883a10e5e050a04dc92b014e01d609686dc8087010c36e848b02ca01ce05381930b2e0cc40fc863b0c7a18fc320874d0bce1c4c2ed868b028e10fc084825d09a2100c02a806f87ba0b0a021c92902ca165c0c980430d9e1b34321868b0471010e0b285970326064414f82a500de1a3c34386430b6e1c4c398839f016e0c8c14186ef00860b141db81108087165c0c980430ebe248c1534043844215442b888ed0872195c05585bd00860ba40bf86ec80df165c0c9825d099a134425084a304ca18f431f86090e26176c37c806f08160ffc34080ab01360a8437785730646161412c825704c2131a037c59703260b0c039807500de0424083809501b20854377832304b10856156821503ea0b32152c1650b2e064c16d868f0d0e190c389873106461bbc15282c50ebd0b6e0b282650c7e) (q (ReplayFast.packedGroup 6 0x4ec33986dd0c26186c385849d0e9a19bc31f812d0736161c0bb84a1110106960f786e481d700bc1ea801f068e0d3c1ab83550dde0acc07588330db903ae0c280ad03de09cc339827111e6186c145866f01d616ea0c4c6f5005e007c07f838b055606240d286dd06861ed400884750aca1bf428f83cd0dee024e24c80bd0126055e166815700110696017801f030a029c1cd863b0c7a18fc38985db0212040c0d286fb116a00420d2c7130e9a029c2bd8465016e1ed437c85490b0a0cec20e877901be1bbc20083bb0cc6225429788ab0072064617486de83131bd400f80ff068e0d3c48f86ef0f6a24ac37d801108ea120c2a580358b0200d405388da82cb0a7c37e41598af616142c485650ace152425086fd127620ea066c3cd0a3e05fa058c0e509460642003c33d01aa001c15d84e90ac50266092814080c31044054816a805f01844ca802e806b0a8436e402f805e1b9437a832d0069018600f802f0dca01e4379838b063e02c4377834f0ae60a7403086fb0326165c398863b0c7e18ac3a685db061a1f04432891b013209141a281370b3d026604c80850205018606688ef00c102c60ac802f0dca007c19e86dd014a0614066831f00c21bcc0f782c90c36186438585dd0e3218fc47786fb01621cc408186ed068e036415982db0e0a1bf20acc02f0dca007c19e86dd014a061418f86f30dbe04e601f81e4819b00bc37286f5063e00d6379801f015a07bc1d882c90c3618643378719048100be0178497019a15e2017c139005e1bd401a801082730184379801f0dbe00fc01786fb0b2e064c28e813903820c8c19883470dde1b744958483054103b64a680ed0486173c18582a90b3903361a186dd06761bbc48f831f003e1bcc01786fb0b2e064c0fc80bf0c7618fc36f865105d21bb42b485730e9a165c2c285870e4609a44ac87b70a2e24b427e852d040a037412d402f8f6a0184477801f0de6247c19d86ef06861b740c280bf0dbe15cc18f80610dea0ec4053802f05060a2c0ac8487087e199c338862b0bda1c7c15480cc806b15a411c402f814e0ec40c280bf0ae60e5c31d863d0c7e18ac38985db087608240848559006a0c344bb830b023e00bc12286b082b31bd41d8833b0dde15cc1a186dd123e0c7c21584a9090a047417486ed05460c3431786330cd61a542d9843b0282155412884f2817f00fc1194081869e06c2030c6f9003e020437280610df6064c2cb87bd0df2018437d84a30b2e007c0c980810dca02fc078c32d03de03c205fc6f306a61bb41a3801f01fe1be404086e500c21bec0c98597065a07bc0b281590db901863da801f0de61be404086e5034a1bbc0de86f5093615cc1a781890de61be437286ef037a1bd414e8321079e0e2c1a281ef0f92184c391862b0bbe0c34376811d037e1bf429082130dee144428780bf0a6e1574222870700c106fe0f789410f9106f620e81bf10d9069604086e50df2069437a87b5003e1bcc18f833d0dba07bc0c280a511e60b2430d86190bba1c6408180e50dda0acc213856309ba0f7c27941a5803e1bcc20e898d065a19c430e81ef0ce502060c486f90af6152404086fb0946165c00f82e90dda0d4c072819191c2177c0c888e481030624379801f0df201cc377834f0ae61ed418f83430dba061417486ed0546039440485df05060a2c31186270c5e17743e0830d020e040c122811f010222f20a2c0d1028a054409581f483131bcc00f86df007e14740c486fb0326165c0d286e5065a04e20d2c01f03121bec0c986f30dbe00fc0d286ef069e08ca0d2c6df03121bec00f81930de606f42cb80ff08f2147401f81a503830a1c0f387fa834b007c37c80ff068e0d4c49586ed0122069447880c103d9069636f801f03260e740e041898de6007c36f803f054e1bbc1a787b503121b9414381a483130c7c01f83430dba06140c442a78de61b7c00f803f00e61b943dc88f3031e1b720dec6df0de6007c0de86f484b710241d783e084670c8c0c441e583c620020d8c8ff10a906960f5851d0c0606760f587c883130a1c46586aa82f7029440041658946029440082c9006a186c30c85dd0d161c6408183fd099e037c44783dd09e50566159833d0baa0c54048801905c9053e22e874b0909051615681448273079c09c414586721ce2093c0e50e4618dc09340b186a602c4398413d814a0992015c185014a0cbc015413b830a02940d8839a82730a1c3ff4127889e177a089c9a31249043e1a980e511c502ee0fd87230429010605d8158803f043c3698041003e1b9403c857b071600dc24d846d03da044c3b340c98192111a087c01f0dca010403c857b07161b4c01b846d09361b62020c01f0dca01e42bd838b0da600dc08786fd00821b7c290812708e2104409d8545051e12540ce85ae824f007c37281ef0da6007c37280790af60e2c01b86f5021e010436f82f10dda0d4c19686fd0a42049c30987230e9a08540fd8139027a13742a7850d0a5614dc2c6873b0942125426a413d803e1b9436980790af60e2c01b86f5065a049c30c871904661bca09cc01f0dca01e437a86d30af60e2c01b810f00821b7c17886ed06a60cb409386130e4608540fd861b0cde1d3437983b10dfa148423386f9079e107428884370a5614dc243873b0272153c2c684a10e7d04e600f86e50da601e42bd838b006e) (ReplayFast.packedGroup 6 0x61405385b8818b1e3c30a409b8daa0d2404d40bd81ca1bb205bc343032d01ce03986f881630d0c3bf8578813307640ff84e48127122c0a14081855a077a039c3471331018600685ba805f02b40e180e512c9007e147801e805b09fc143802d00fd00ae15482450f81007e026807e802302cc0fb40018022125c000400785aa0b5c10382051009000600386ed0ad20d4c00f8011086200bc01586fb0b2e02c437c893b08c2110c04a800112da1b92000c011005e007c00386ed0ad20d4c01586fb0b2e02c437c846111d210c41d680d30dba07e431d863d0e461d3434980610dfa137c27680010ae601cc4ac4001805e004421880070dda007c1a9856900561bec2cb80b10df2118406986dd03f218ec391874d00c21bf426f863d0d26179c198893b022606ec4748443012a0eb40c984f309da07c404080dd01c2169c00085a10bca04940a18141091a094432d85c30a5a1d42040c56905ae0b4c2a9807389f20562015c02b0f6901862b486f912760772015c0070dda0d4c0088431003e018437280730936264c37d8597005501ce00386ed00c21b9414d831f06a6007c0088431005e01cc37d810f11be1be449d8095102101ce03086e5000e1bb4008802f003e11ac03986dd014a22ec07286f90822042a030c0070dda0cec3778573063e15a41a9801f002210c401780610df6165c08787310df224ec31d84610e461d343db882b0b0d0186008802f08d60b2c0f6400780c21bec2cb801f03260044218800713261b7404980810dca07bc20686ef0566109c4a2894f09420d1c0784081800e1b7403080930df600442188993005e007c2bd80990dde0c8c04086f908c2034a04cc0d1046e109c0f6894508c212ea049c6fb0b2e007c0c98343067a1b9437781ef081901ce017801108d607b40a68766800f001c4ca8010800f018403986e50df6165c00f8185014a217c377832f002200bc1ea80ff03de0b243c8813b0c360a2c14183570d1616d432f80930132125c00340998946133c1fe840e800f0acc21886f9127602dc22189a3131e001a049c597003e0614052832f0f220a2c141813b06ae17042f082c90c3616cc2ee827310be004401783d508c223cc08186f90b76037c02b809880e71bec00f8185026e004419880730126265205bc4311276158a049c6fb0b2e0b3c0088431005e0f5400f891f06760e6c377863b0ae602043a686f91276265c2b28587094203d422b80f7026a203a039c3310b2e007c0c28011005e0f542bd84610df2152425182170dde0ba436f828703ce0e8431d863d0c821d342f386090d16095426783fd081e19842f5857104a6149c2c14061802200bc24d846b03da1ed404a831f084e11044d183ad115a0b2c37281a50592186438c84f3006b13742b1402d809a1b7a008c6f5005e007c01686ed06a615a40088411006a1b7424e80530dca0cb412e86f908ca03aa029c3430f6900d6376801f01fe0e2c17e801f005e15a4008841106a61ed419d86ef054600d403988a302d500d6232861f01ca1be2016c6f5005e007c2bd838b00a600d403086e500f20314056832d097a10440d286730c26186c385874d0cde18fc01686dd093a136c2698177094207cc1cb86df04fe14942a2852b025a1632016c01f0dea01843728079071615ec062832d005e10440d286730c321c6430d85dd015a00d4029818503221be406686fd005a040406c84a90d6900b626f802d03e6024c36f406180a61bd4017801f01fe15ec1c582ab00c21b741a187b5002215942a486fd0a3e22841e686f7093202f40ab406180a61bd4017801f030a029c05b86fb0022165c245854b00c2101c21c40b7805e1bd402980350f6a104403080b702d71be4085c57701d712a42694073882212842bb84d280c315ec2b28549019a1bf201ac6f5003e00d437281a500c20cb43394061803e00bc37a8053068e0d3c37780350dca01e41c5857b018a02b420882b310661b74030857f00e5024e292882c80e7186c33785dd0c2618dc0d286f50dca02b403c80ff071623cc104802d01b201cc37c877911d60eb41e183ee80e703341728303047a083c11d853c80c3104415980ff071604dc0c282c3092a134c03084db02d612a424184ad07a625a4032881a806b0d3c37783470dea007c2bd891f00e624ac3da84830df600442a580350a91014e37a802f07aa007c2bd80930b2e1bec23286f90a92107407580b70dca0694056832d0ce6184c30d86190e1618dc2ee866f0c1a18fc4a987e10802121c1dd81910dba06240bb83951102128422680df00a61bbc447810a80a7096402981c8831320040c481028323107400f86730c3619bc3f083bb015a1c2c31f85dd005e0f540c288f3041206261cb80e300e207cc14185ba816f02dc3da831f06760d0c37786dd0322007c0538185083a0a1c1cb863b0c7a18fc38988950bb6100410488790156037c4558663111e090c29785c681d71bd401780930b2e1bec23286f9083a15ec2a48411003e03fc1c5838f072615fc03986e5034a02b433988010c26186c01686370cde23ac3f083c3075a0fc4292830280e70d3c377859700e61bea049c6f5005e007c07f838b01d60c7c19686e505561ed400884750aca1bf428f83cd0dee0cc404986dc81d71bd4017801f0af60e2c0c486e500f2031405684bd08ca1be420e80eb034a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b42ec405385a21cda017c00d0dea265436e802d097a1bb41c580ff067600c437786f900a60f54072856f030a093c1a482a305060b5c31385dd127e041c051802f094a047c0b14053892e109c03b4031892e033a016c1850662003437a86ed0af60e2c37d80c50062126c07586f9084e12ac242811d005a1bbc19d86e50536029440b402d8ade0614198824f06920a8c16b86210e46179c316863b06120e6c122824d0b32050436880a311ed009610285a0802b005436f800d0dea0ba437281290df6064c0f7832d093e03fc02986ef0f92186438587190c7e109c012828f00e60d1c1c08835010a00b41cb4085884e01dc29287cb009a105437e83d309be24441f8407788f222c2016c197133e12cc29a8541101e1bf40a581490e0a00b437940738b22164c3c785390a8214fc25986fd07a601a426f870509e61bcc1d680f080a700343ce86f4802b04dc006838b01fe1b7c37a899300e601dc18f832d06461b9437780d1055a014c04d879f002a06da03bc6ed00ee1b9403086e5001a1bd409b89930dda0e2c30987230f3a044c37788130df101de006813713261a62039c00d0dea04dc4c986ed07161d6c3ce869902160c7c37786e50df20d244ae862100db1c24030c1ef1201017e0f7870480a70ce40a2404389be2442018c6f501b2039437c893b08be1dda00ac12b0029009625b8906802b055403b8150801b003406680bd001b003402140138762202a006c00d059e00c403986fb0916029c0c28013002a1e3c29a890907020dec41a858f0dde01ac250802504fe0a3c1cb86df0c7618f431f862b0bce1c4c2ed8093113a201c10480ab010a20e407640258a6a122c3e586f3126a1ff433586df0d12148448184ca802b00c403986fb0916029c0c28013002a1be40128397072218f2012c0150df21bf401880730df6122c053818510720a1c141828b0ce219b42db85ed0e32082408481470fe6038c0304015801a0b3c01880730df6122c05381850026112425c806b004a0e5c31d863d0c7e18ac2f3871306e2176c0498147100e10fc3728209023a056c042801501da1bbc1bd892a804b00c409b8073001a12e422486fd059e1bec245838b01fe06d4053818504fe12cc2c7852b0a8214fc143828309be1b7c02986710d4610fc4288935075a152c379804d005a0fc402f83c3004a244c281400d806203744d286ed006201cc37d848b014e061400986fd0ada03ec1cb863b0c7a18fc39185e70e26176c0a38109001a01b4003855910a103ee018807301ba1bf407d842b0b1e14e429585930dda15b437d848b014e0614009838b02021bbc1c2817108ba0f0c141828b09be048c31086250bce17cc38f82050a05048e151856d014e0b54003820503e20eec38f82850bd1040613f803100e6037407d842b0b1e14e42c9838b026e033c07f81b50f520dfc2bb85410a7e04cc14380f90dbe117422b83d107d600b402f8005004a058207dc03109660372067c579133e10ac2598539090a164c18987c3025e0e12039c0fb097a00c40538137018a12ac41780cf07a61bf437c843101fe1254255891900e6163c41a853f0a8201ec38a84d308ee0fc41d687790cda0ba438c806f0dbd033e08087a707061254067410186f62462067c42b0fa212bc067848507a224c409a40dd814e004c37680dd0df203942b7861f04120a8c2ec86ef0e260cec494883881d71e9c257858f04f61f4408080f5070a03ac0b883d108561172080c4af0f4e12542158485062615e207dc4bd0062004c07f86ed018a03ec06e86f9067603942b786ef0546187a07dc7d1092a033c1e880fa80631b7424c812d020200c4377812510da184c30d866f015a1774385863f0c560a7400986fb0df2064c4628123083a0e5c03880df01c610044904125825a040401886ef10da186c385863f0bba15e409280130df612e40c98123133e10ac259839701b214d42a0848508ba0f440a4814b005904b636e81250253127448c88350956069c396412789120682092c1010dba126415f801307160374089c031133e10ac25984850a72164c094838482171e9c257810b02d2163c13d8384821f0a6c14e86e681bb037437c410b895e1cfc2c74101816e1b9207dc42b0966053a05bc0b70db903de2b7812681eb05a41c240f1809a0fc2075c411095e136206ec6e504ba1bb2039c88108ee1352029c0a70b6e042405381850b6e17b41048143028e01b416240138026010e00086fe805f01c414385ba802700bc009838d0326061402980ad00e610741a386dd0df6164c25880dd0dde0d2c436829d0086186c41286450cde100424840dd889203fc19e88c101f60372017c0130326061436e86fb0dda0d240c786ee8027014c196805300e600bc0568079083a0d1c3768593094216e406c80df01ba1bbc436829d0c26186c30c80130c6e19bc38c88eb08020a7403c83470f1e1bf426f86550aea0c1c38681e1130a13ec27740dd8fbe0064241831c81a7073c36e40cd86621b72062c7b50df502f618f819680a701cc02986e4816311ec2bc409b859a07d41804053868e014c04d80d9083a11243c780b10b2615ac36e84a10199026e15582e505d21e3c2c98279043a074c240856280a702f41a38449018a014c05b86db083a0d1c2c984a10b72029c36e4053868e1124062841d0b26014c250809b019b) (ReplayFast.packedGroup 6 0xfc082409f83c603a2023c1e70ae6146426f8203008e0d7415186210c4a027c3f585f3118609142df40ed8e32214a074c18701d9005e0748016817702ec3094071853625ba007c519001d016e389869308721554429400f8406016c0f586a30c3a18a43028803001e01c207bc1f9041d035e0ed813d046d00be1b5825a804303dc010802f0dca1bfc00087d30de1026e0ed8232805f153401086e501ee1bfc00086f1067e265401786ef065615cc1ae82a3090e14743798569044e088c101820103ee11f423d809b048e035c144825900b2033c1fc86c50c5a1b1c2c640d78dea15cc15185690c0e182c39187b701b205ac37c841d0caa13ac142409b8f82062c129402f826e008437280f70dfe00043788335055a2654099847f107e069c32e8369059a0bd406b82488043147437980f70dfe000437882270446145410181fb053600bc37c81cf0292157c0a0812f0a5609d40b086f50042056c24384990dba06dc19980b30c26186c315874d0b66026c3778337034d026e2b4835d0ae6033c04d858d098a051a0adc0010de215e418f8341066e23740ad86dc82c305042ae84610382059449c402f81ee1bfc14d80010de2089c111802f0dea0aac4ca86dd063e0cdc0db815b8dde184c30c835d0c5618340ad402f81ee1bfc00086f104061474379829b045207f420e8161016a061408386dd0346128c0f0867b0c3a00bc40186ef012a1d620f0c56904c20954105418583b606b40f081f70411058621886d3049a0394082415b819e0962083c333128d03de10182290a2a07ec28e86f3025204bc1e181490df2061436985910b1e056c1a3816103b203940c980f7020d0616101851d0de607ec28a8129025e06140a0855d051a1bd4137849710410a36101851d0de607ec28a8129025e052437c856f0786061426e82230b22163c0ad83470942076423d88eb0cf619d432186290d2613cc1dd828d02c30584378428d844e0a341538396851b08040ca818104ce22a41464085810a02944aa42b5853a0ca44a3404b894a012a159c2a306ba1f02106c49703b607e4106426b814a06ea133c181032a17020ccc26b04cd058e0cc816285571bd43ad83410de109ee13d86ec833f16ec1b18006802f0d4416b400f801e005c11a41898312067c10841138556158c24b8995022600141658932854f0c7c2bc42a1892e1f32043c08701ca108a067c05700aa0a8c067429f932a1bd200fc415003d0a2e0b6848484ff186c30c866f0e32245a13dc6df04f61b4c2a380bd800202f213dc2f10dbd09e60ec81f7042109ce25986fe82bf0a740af427189be145c425426f80821bd2134c429001103d62c78593106a1ea413d80f484bf0a2c14185ac84bb074c0ed820884b704c418c42558842039c226402382a2008c0a94251848e090c3ae41a788fe0c6a0b1c1a700d105860b18160849f15042ca424182421c320d7c1e50419067e0cf81af00d108fe026823e8043076c09e81e5029200841204237835e067c11b424d92c21bd206ac13701a909060a481e507d9020e2128082847b07743cc423b841e01f410642398a82163a11bc069052205142a2423383c206b4104421f8656033a003c56d000d027e2b6809e8063159c018401f80c6007a04dc569013501861968060819311bc064421d897a11d20d9c4bd0365086625e8478842f12f420c4213897a12ea108c4d70df5083e26a86fa841b134c37d420989b61bea0d5c1ab0df506be0d786fa8333066437d419f833e1bea0fcc4a90df507de24a86fa835b06b437d41f388be1bea0f8c4670df5079623286fa83c311c437d41dd882e1bea0edc4110df5076625586fa834f069c37d41d588da1bea0e9c46b0df5073e0a4812c836f0ccc39a40a191ba18642d886130e4607ac26f81cf0a3206dc05041cf89be07ac28d83b1014107360a4845882c30a440b041078bae041a0e4c1290b1d070e14b812e838311840ab40cf8056033a0dfc141056a158a07cc0f902cf05c40b383aa837b1e0418b41bb8666076a0dbc3bb00e106d613f87d883630d1c06c822e82bf0ca416340cb819603ea038c203053601e416c884102be1f644ba825f00e225fa0d2c4250ac50686137821a819f0cac0674197866626020c8c0a51199063e19d857881e3149420a80f0831314e41b98594830b19f437e417b841a1bf20bbc6f70df905ae3d686fc82d3148c37e41638a761bf20b0c7cb0df9056e48486fc82b3222437e41578f161bf20aac2190df9053610886fc8297142437e4149879a1bf20a2c5370df9050e28286fc8283139c37e413d8a3e1bf209dc4f7043d04be28886fc825b143c37e412b8a161bf2094c5350df9049628386fc824713dc0e6411389ee13a2085c4f707a504061b382b3062903b619980ec81f71094231844281db00fc0bd40eb81c205e408140dd830e05ea01bc079085611543e784b3006d009e01383c081a301e414e85730ca9033e2b9830d0f82047c09086ae819b039409e40c5865a076a05ec0150dfd02ae19380a3853a25ba04dc573110d0216052893e80ef114c1e740738f060b1a036c4150a8900c62518450805f0a740f78327058100b64b28716802b00b400a86df001a1bd41c582e9132a1c541a285930f1e109c241881903aa0c72016c0150dba0cc4376800d0dea0e2c016802f0dca029401886f9127e)) (q (ReplayFast.packedGroup 6 0x742001c0290af211ec23e89950056008c176814d00061174017806901520be410e402f803215e42a6802f00460bcc08a40038526000c022816700d1011603182f901f9000e149883708d2000a014c57908f611f44ca802b027a008c09781450a8615040bf802905da0be410e816b000703e400180f307820412014c02b132a04f4097854102fe04b40a081450af211ec23e854d090e008c01482ef0da608740c3893102d6002406c81c5008a0b9c1f8805f075a040c2ec8713087e1bd2014c02b132a04f4097854102fe15e423f812d0abe05040a282490636150c23d847d0a9a008c03d8009005201a407782f501f2117410e40ef81de05c422e81158dea1be437782b50dc903be1d5819b05fd00a63758063008a071c1f883ab0052066c16682fe80f7000c1e083f101de018c03d81c7075503be001806900a2045407740e58dbe1bbc07286ec80eb1b7c37786ed01ca1b92015c0750056027e372833f132900ae03a802300f21bcc4ca831f066e072437781ef053a027c01f827b036e0d742b986130c3218ac3a6860d056610bc067802b048e090c08e8121023e09641d7880f0942163444881e9091a101204fc0750de6058c37689950392008c13d809f05de1b4a0b1c995066e1bbc14e81ef03920c7c0db835d0ae6184c30c862b0e3210bc015816302420ebc27a40758de601d40c186df04f6026e37a83b101360be4126409b83de026c3c4419183de02cc3f683330f2d060e03a86e501b70bcc36f40758de600fc03a86f502a2036c05386e505ea1b4a0a8c1c9027715342bc40db80461bd424581e7117d01d606d80950dea09341d880b3034620f40e4854d0d36054430e80750fba1bba06dc6f50762036c13f86d3100606a202dc7d3090e016a036c13d00d90246048880f02e606fa091c129038502ee28a8183068e1bb436f804d0de6048c28b81bb08f609cc0c783cf0dca070c05d806082471bcc28b8128809b0644147819700d2060c05581290396048c11f813b000a075c37281ef0099075e19d82b9031d048e0eb8123009a226c0fa404d89be013420a86ed0dca0bf403086190e3213cc1d680f107ee11a408541cb803209240e5823e81f7031c07d41d983d61eec41e41d593221df20e6c425039a07b20e9c1ff048104de09b8344836704dc0d94135826e04d20a8c1510db9030e06186dc8347068c36e41cf867a1b720e4c3410db902e605c86dc838f15ec1c441bf8af6084a0ddc58f0dfd06be2c986fe835b164437f41ab8b2a1bfa0d2c4b70dfd065e1be86fe83230dfc37f418b86ea1bfa0c4c3730dfd06161b686fe825304a437f418386f61bfa0bec4610e91010e1958042819f0cac06740a1801a02820b0c48b02c104e6151813882cb15d429440178ade005a055c29502c900561c5818902fa003437a879d0dde000437f8193002a0a1c19680ab072e18f4384819c8157000437f8015068e02ac4ce417d8326000437f8015050e0cb436e81330e1618fc1cb834700021bfc00a81330c321c643e3899c82f315542ab831f068207bc41186dc82c3029c0c3814682a70cb4480413986920b52012c0250b5902b605280ad031504ce052819681ef079c2718245055221f40e3822704a503d601383f08107051413b812e8043008404140e5864e020a040c6e5066a0202071c74d0ae614a4071875d0d8a0612071c28104860d7c13640df84d61b9206bc161034903364ca83410dba0cfc37283370dde0c7c21386190e32183430d85dd03c610c40df856309ba0a2427983ad0faa025413786d3030e20040c8822d01c6010a041c8dd0d422562021c25904a60164128403f8a3a1bca011c04301ea1bfc01186d3007e1bd40fb81890fa61b9406686ef064e21fc30d866f0c2615cc12681db01be035c26f80d1083a020c37c40df8c6e0a7403c82090422079425086f9083a162c06f8401016a04cc33140cd83ee062419b8578808707dc0c487d300461b9401f824d03de1bd402186f30dba0ec40dd809b84fe186c30c866f0e32073c279408383f206ba02fc0a7014a1b8a02ec7f111d5010e0fb876d0311008e0fb81890eda008c0f881f70312026c3e9803f0085008e0fb8189013606b43e9803f01ee082410781dd0906008c021c6dd0dca1be437980430de9008e1a0815300460172021c0b302fa070201fc18903ee00fc04d81d50dd100fe0418189132a0cdc18f879b0dba07dc3e980f50dfe1b4c37286ef0df207bc052815f0c321c6401f86f303a60974150804301ad00fe05281ef02be186438c85b10c36177402f80cd0dbe00fc09c818301ca1474355823502f221f4140890e819b088413d835d0199020e0fb81f3041a020a0c4c0f503fa1bfa0c2c3610b19058e27084ee82270c7c1a081850e2d03d60ec81f701ea062411e824e81eb044c0ec81f7041e08ec07a411383b208e42c986f10402044c00686d3035609e2089c20100ca072413c816302261bd44ca8313101d044e38886f5132a074c2138113068908060fb80f5042107f600086f083c30d0c36e41cf8aaa13ac21d403788d2052401b41c1816606ea063c0c70db903de0fb80f6834f0cb4199818b85561b720c2c0a50db90596292806c82b710940e041338aea1a0a082c0f100d1025e06f8097020503a6321860f072e0a2412c8253069a0d2c2e08059048e17aa072c0a501ca) (ReplayFast.packedGroup 6 0x4e408f812105060092008c525009a09cc0d74009816e1bc437280150da61b940f786f1001a0884011827b00c2184c30c87230e32006410a81fb001210c424b80c701f61f543be83ad0ed613cc1e784df02450026378822104f601843098723003208bc06c82150c321c6431b81ef0dea00241ea8011040e081400b86f9007a09cc35a401780c2184c391822f0e1618fc14d832d083a005c07380b50b42167412f8267072d00661a480d30ddd004629286f500f204a400f8037037602ac37c84a102ea01a447583c301050026110827b0de609c414b8129003e05ec0dd8347001205d41178215051e03640fd80290246085c03e80770092046a004c0c301720022006c6df0022008c3788015001a064c37286f5016e006428c899506761bbc19881e7050e0b2c01582dc80331bc40c98015001a1bd437280b7132a0cec377833103ce0a1c010801f068e02fc1cb86f30c7a18fc06b86090bb61be412c825300ae01641238245004d004636986f1004600640c6801103ce0074175899506761bbc19882870dda0a8c3c6863b0c7a1c8c304849701961be414480170085007636986f100320cc4011818d00221bd424582eb003900ae074869a803b079c14386ed11a204a400f81bb068e0e5c31d863d0c6e08ac379813d04e604a40dd84a1003e05d437686f9003a15bc475818f0786020c1c2401d825211ec0dd4019816e0046378801d00461b9400886f50da6265409b8305132a079c2bb8427003211bc06481ed05421e5404a83ad006a1dcc062401980f20cc4011818d03ce0a1c374803f08c6006437c863f0c160e5c40a8289068e098c00f824b00de25bc1b286910ab218dc02540118662063414380110166122c30d870b0b6618fc0498147072e015c02a8059068e007c0ae80110c321c642d886130d3a01e419881e7050e137c28c80a1033208c444b81d306c9007637881e70dca1b4c0158431018e0074377819d0c321c6416e81d50ed600fa015c6e50dea008c378832d00f2079c143854d0af2073c377829d033a1c6c30986190e1618dc306863f04a6090c015812907aa06b40dd8347094209cc1cb86f9032a060402e402b8de600fc1d881d8805304a414b8544802307ac0084027812e1c32010c021001a125c37a402181fe008415782b10012003437a80c10cfe0ef42b089a3055a15e400081e1004e1584011821904e605bc09a880e804f06bc01182730431008600a86e4803f04a40d6401d892e073c2bc40198e161a543544005831606240344003800a000c09480b10375002e37783270dc900160018129074606b2001c00500060cfc0e48337005604f4005829100da15140348019003a00c409781fb029a01d200ec023003a05340b48114803b04f40118115029204bc0fd8074803305540ac836f0221002e0148003067e072419b8023003205cc0b6800b101e10ac08a4019803a109c2158018803b0014014800303920cdc18f802b027a007400c801f00420f0c4108095004e008c04f86ef0dbe1b4c0f7829d01ba00cc017403187ca0fa4150402788de0a841f283a70a89007e17c801e80430014015813d025e07ec00e801900060cfc0e483370046027c37c86df03de039409584dd0abe0bbc36980df0c32033442b401d896a05aa00cc003067e072419b8115004500162a08004801705cc14540058052000c19f81c9063e00ac09e802300320014010802708c2002c00e8031013e1be40f786d3010a1bb2018c17704d222b40488563024a0e8c172401d877a0fc400e87d4801700ac00c8023027a000c0e4833f00520014010802708c20cdc18f83c302860f9c21387d50ac6025414c808f01aa002c369809f005f061c0f782c91002184c30c86ef0df21b7c01c862b0c6e183438c821f006203dc1af88aa804f07b41508427077a0354046808b011e056c0df806302de01441fa82ff02960b92010c0050032000c19b831f005611bc15083ad05de027c08786ef0dbe1bb401081d8800b00640018029067e072419b802b027a001400f846f1219007e01582ed003e11840e6401f8442000c0e4831f0046027c37c827b0da607bc042400585da050c21382f91042158c04780d5000a0af200cc003067e072419b802b00460114015802f00060514014813d004605fc00f82f90031007e07883a9004e007a017c003067e150c0a2852b0052072419b802b027a008c017806b00be019419f81c9066e0c7c01186f50dde1b9436f86d301be02cc0bc829d00f202240c386130c361c2440e82250cde049c071406580c6066c36b80f500fd017e011802b00060cdc0e4833f008900be017804582920452017c17f003211a408a401980d2087421584b50032053a014c57700070114015800302922654011802f0056000c0a483c3132a008c37a87d305ea1b4c243854d014e1be42b38028808b00ac0018045027a1f4c156847f08fa20fc0de8563074a10540a18544808b00ac0018149132a008c02282990af2153437a86f9020e1b92022c04500c604c40de40458056000c14881df0f0201b40a1857908fa158a017c579022a1532014c4a311a900660e2816a8007265401585790a9a11fc23e847b00520064001802f008a040402f82e302d5017e01182e7022901160158995027a008c10d81a100ca019c04183ab063206cc17a8119021a055c08a402f8282))) (q (q (ReplayFast.packedGroup 4 0xa6c0db80dd00e600b4309803b07b21c8c34e8053000d003e0118009001600140e482ed0dca2654379809b0dd9001637281ef0da609ec0028431132a069c0e48113010a184c37c872304e605f40d881ae800b0a6c36981ef00f2137c12686f50f12184c30d87270e4619bc37c812704e606ec0d7852b068e061400282d505ae1bbc035820701c205943ae400b80120bd4009800f0012008c37286f300160ccc00a86f5132a0cdc05186ee802b07bc24581910ab20a92005c1c903461b940f7899505de1bd4376827d001617fc0da83aa8027004c36f400f80120bd40048013001e1b9419986df00e206a2007c00900260f5436f86e5034603fc0e482ef0dda003c295800b075606ac0d2829080171b941a38185001606e2009c2f90011004626f80131269003612b813f06210026378800d0012088405e86d28013002417b800c80131b9400a86d30012003401186e503de088400b86f504f6054c30c8719132a04dc00882970252007c0bd80bb00820b72008c1ef044209ec0a986190e32004438286f28023137c027846f0a4a0044085891107e5005e3728221002e09ec14d8191020e1bcc01b86f8802f088413d86e50166122c0f78079066206340a9829b0c26186c3858191020e1c8c2d9863f0de61be4049814700ae015400886ef0f56) (ReplayFast.packedGroup 3 0xccc13d835d001e1b4c0528113030e0994309861b0c5603442d982b3019e091c0a3848d010e195a007c00500021bc417c86de80131b94003800500021bc400180090382002e30c871900dd002601186e5000e001400086f10006005424580b3066607bc36f827b05361e24309861b0e4617742d982f90da603ac0b0811701ba01540cf4007800a00040a886f0800b00140018008800b002400282e7000e1f4c376847b0e5614ac0dd40078dbe00241798005800a1b9400580070a32137c369813301da1862003c1510011001636f800b00120e2c0118005001e1b9419981ef00f2137c37986d304f6145c00d80ad030e)) (q (ReplayFast.packedGroup 2 0x176414082d5021203ac4a1400b8002036c3784009800e001400082f50de1001e00486e5000e001400086f1053e000c19b86ef001e07bc005815f013a02bc14e80050ae60ccc0f787c70d221a6c31580990c1e00342d082890486087c1b085ac801f1b9400280010de2002414f83370dde000c26f8023000e) (q (ReplayFast.packedGroup 1 0x1400086f1000e0cfc001829f0276061c00585190022003417386ec801b000c28c82bf067e04ec05380050aca080c02386ef01020d1c02d88a70c42) (ReplayFast.packedGroup 0 0x1180090da6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2202838 : (runProg 6 (evenMask 217) (s2202838,get4 s2202838 0) p2202838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h92 h118 h120 h122 h123 h124 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u22 := (R (R (R Z4014 u60 60) u86 86) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u126 (R u121 (R u109 Z3137 109) 121) 126)
  have good : Claims4 f s2202838 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z922,(R u37 Z1910 37),Z3510⟩,⟨(R u1 Z392 1),(R u22 Z1183 22),(R u109 (R u101 Z2313 101) 109),Z3746⟩,⟨(R Z567 u28 28),(R (R u92 Z1445 92) u124 124),Z2618,(R Z567 u28 28)⟩,⟨Z768,Z1597,Z3230,Z768⟩⟩,⟨⟨(R u65 Z65 65),Z970,(R u57 Z2080 57),Z3574⟩,⟨Z450,(R u57 Z1245 57),Z2382,Z3789⟩,⟨Z605,Z1501,(R u120 Z2680 120),Z605⟩,⟨Z795,(R Z1632 u28 28),Z3322,Z795⟩⟩,⟨⟨(R Z163 u3 3),Z1023,(R Z2164 u122 122),Z3618⟩,⟨Z476,(R (R Z1310 u28 28) u58 58),Z2439,Z3875⟩,⟨Z673,(R u126 Z1542 126),(R u120 (R u118 Z2888 118) 120),Z673⟩,⟨(R u1 Z821 1),(R (R (R Z1763 u97 97) u102 102) u114 114),Z3384,(R u1 Z821 1)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1139 7),Z2251,Z3690⟩,⟨Z499,(R u92 Z1373 92),(R u57 (R u50 Z2493 50) 57),Z4018⟩,⟨(R u7 Z725 7),Z1569,(R u121 Z2944 121),(R u7 Z725 7)⟩,⟨(R u50 Z873 50),(R Z1839 u44 44),Z3443,(R u50 Z873 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z940 u3 3),Z2022,Z3528⟩,⟨Z410,(R u22 Z1194 22),Z2340,Z3760⟩,⟨(R (R Z572 u28 28) u44 44),Z1468,Z2639,(R (R Z572 u28 28) u44 44)⟩,⟨Z772,Z1605,Z3235,Z772⟩⟩,⟨⟨(R u65 Z70 65),Z980,(R u121 Z2100 121),Z3579⟩,⟨Z454,(R u57 Z1253 57),(R u109 Z2409 109),Z3820⟩,⟨(R u109 Z629 109),Z1506,(R Z2722 u54 54),(R u109 Z629 109)⟩,⟨Z801,(R u92 Z1644 92),Z3328,Z801⟩⟩,⟨⟨Z184,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2170,Z3645⟩,⟨Z481,(R (R Z1314 u28 28) u58 58),(R Z2456 u44 44),Z3883⟩,⟨Z681,Z1554,(R u57 Z2920 57),Z681⟩,⟨(R u65 Z840 65),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3390,(R u65 Z840 65)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1148 7),Z2258,Z3708⟩,⟨Z512,(R u92 Z1422 92),(R (R (R Z2537 u97 97) u114 114) u117 117),Z4042⟩,⟨(R u71 Z739 71),Z1581,(R u57 Z3012 57),(R u71 Z739 71)⟩,⟨Z878,Z1849,Z3454,Z878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z950,(R u120 Z2054 120),Z3538⟩,⟨(R u65 Z424 65),(R u120 Z1217 120),(R (R Z2353 u45 45) u62 62),Z3775⟩,⟨(R u92 Z582 92),Z1472,(R Z2645 u123 123),(R u92 Z582 92)⟩,⟨Z776,Z1614,(R (R (R Z3259 u123 123) u125 125) u128 128),Z776⟩⟩,⟨⟨Z153,(R Z992 u28 28),Z2117,Z3594⟩,⟨Z458,(R u121 Z1271 121),Z2418,Z3833⟩,⟨(R u109 Z641 109),(R u22 Z1514 22),Z2824,(R u109 Z641 109)⟩,⟨Z805,(R u50 Z1726 50),Z3335,Z805⟩⟩,⟨⟨(R Z188 u67 67),(R u22 Z1088 22),(R Z2195 u44 44),Z3654⟩,⟨Z485,Z1358,(R Z2461 u44 44),Z3889⟩,⟨Z701,Z1559,(R u57 Z2924 57),Z701⟩,⟨(R u65 Z851 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3425,(R u65 Z851 65)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1167 71),Z2267,Z3715⟩,⟨Z529,(R u92 Z1428 92),(R (R u50 Z2565 50) u58 58),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u71 Z748 71),Z1586,(R u57 Z3116 57),(R u71 Z748 71)⟩,⟨(R u50 (R u22 Z883 22) 50),Z1867,Z3477,(R u50 (R u22 Z883 22) 50)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z961,(R (R Z2059 u102 102) u103 103),Z3568⟩,⟨Z443,Z1235,(R u126 (R u109 Z2365 109) 126),Z3782⟩,⟨(R u92 Z591 92),(R Z1497 u125 125),(R u50 Z2651 50),(R u92 Z591 92)⟩,⟨Z788,(R Z1628 u28 28),(R (R (R Z3285 u56 56) u60 60) u62 62),Z788⟩⟩,⟨⟨Z158,(R Z996 u28 28),(R (R Z2140 u44 44) u58 58),Z3613⟩,⟨Z467,(R u121 Z1279 121),Z2427,Z3854⟩,⟨Z653,Z1532,(R u120 Z2841 120),Z653⟩,⟨Z810,Z1730,Z3341,Z810⟩⟩,⟨⟨(R u22 Z267 22),(R (R u22 Z1102 22) u54 54),(R Z2220 u123 123),Z3666⟩,⟨Z493,(R Z1365 u28 28),(R Z2486 u128 128),Z3965⟩,⟨(R u7 Z707 7),Z1564,(R u57 Z2928 57),(R u7 Z707 7)⟩,⟨(R u22 Z865 22),Z1822,Z3433,(R u22 Z865 22)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z1174 71),(R Z2274 u124 124),Z3722⟩,⟨(R Z540 u67 67),(R u92 Z1437 92),Z2601,(R (R Z4144 u60 60) u124 124)⟩,⟨Z759,Z1591,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z759⟩,⟨(R (R Z913 u86 86) u114 114),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3505,(R (R Z913 u86 86) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z926,(R u37 Z1912 37),Z3512⟩,⟨(R u1 Z395 1),(R u22 Z1184 22),(R u109 (R u101 Z2317 101) 109),Z3756⟩,⟨(R (R Z569 u28 28) u44 44),(R (R u92 Z1446 92) u124 124),Z2620,(R (R Z569 u28 28) u44 44)⟩,⟨Z769,Z1598,Z3232,Z769⟩⟩,⟨⟨(R u65 Z66 65),Z974,(R (R Z2086 u33 33) u45 45),Z3575⟩,⟨Z451,(R u57 Z1248 57),Z2388,Z3792⟩,⟨(R (R Z621 u5 5) u45 45),(R u22 Z1502 22),Z2683,(R (R Z621 u5 5) u45 45)⟩,⟨Z796,(R u92 Z1633 92),Z3323,Z796⟩⟩,⟨⟨(R Z164 u3 3),(R u22 Z1025 22),(R Z2166 u122 122),Z3619⟩,⟨Z477,(R (R Z1311 u28 28) u58 58),Z2444,Z3880⟩,⟨Z675,(R u126 Z1545 126),(R u120 (R u118 Z2889 118) 120),Z675⟩,⟨(R u1 Z823 1),Z1765,Z3385,(R u1 Z823 1)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1143 7),Z2253,Z3701⟩,⟨Z500,(R u92 Z1375 92),(R u57 (R u50 Z2497 50) 57),Z4025⟩,⟨Z728,Z1571,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z728⟩,⟨(R u22 Z875 22),(R Z1844 u44 44),Z3445,(R u22 Z875 22)⟩⟩⟩,⟨⟨⟨Z35,(R Z943 u3 3),Z2026,Z3530⟩,⟨(R u65 Z415 65),(R u22 Z1196 22),Z2342,Z3762⟩,⟨(R u92 Z575 92),Z1469,(R Z2641 u123 123),(R u92 Z575 92)⟩,⟨Z773,Z1606,Z3236,Z773⟩⟩,⟨⟨(R u65 Z71 65),Z982,(R u121 (R u109 Z2102 109) 121),Z3589⟩,⟨Z455,(R u121 Z1265 121),(R u109 Z2411 109),Z3823⟩,⟨Z631,(R u22 Z1508 22),Z2806,Z631⟩,⟨Z802,(R Z1656 u128 128),Z3330,Z802⟩⟩,⟨⟨Z185,(R (R (R Z1074 u69 69) u86 86) u117 117),(R Z2191 u44 44),Z3647⟩,⟨Z482,(R u92 Z1326 92),(R Z2457 u44 44),Z3884⟩,⟨Z686,Z1555,(R u57 Z2921 57),Z686⟩,⟨(R u65 Z843 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3408,(R u65 Z843 65)⟩⟩,⟨⟨Z334,(R u7 Z1149 7),Z2260,Z3710⟩,⟨(R Z515 u3 3),(R u92 Z1423 92),(R u50 Z2544 50),Z4045⟩,⟨(R u71 Z740 71),Z1582,(R u57 Z3013 57),(R u71 Z740 71)⟩,⟨(R u50 Z879 50),Z1853,Z3456,(R u50 Z879 50)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z952,Z2055,Z3563⟩,⟨Z436,(R u120 Z1226 120),(R (R Z2354 u45 45) u62 62),Z3776⟩,⟨(R u92 Z584 92),Z1476,(R Z2646 u123 123),(R u92 Z584 92)⟩,⟨Z777,Z1616,(R (R (R Z3260 u123 123) u125 125) u128 128),Z777⟩⟩,⟨⟨Z155,Z993,Z2126,Z3595⟩,⟨Z459,(R u121 Z1274 121),(R u109 Z2420 109),Z3835⟩,⟨(R u109 Z644 109),(R u22 Z1517 22),(R (R Z2829 u39 39) u56 56),(R u109 Z644 109)⟩,⟨Z806,Z1727,Z3337,Z806⟩⟩,⟨⟨Z247,(R (R u22 Z1098 22) u54 54),Z2201,Z3656⟩,⟨Z486,(R Z1362 u28 28),(R Z2482 u128 128),(R (R Z3957 u60 60) u124 124)⟩,⟨Z702,Z1560,(R u57 Z2925 57),Z702⟩,⟨(R u65 Z853 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3427,(R u65 Z853 65)⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1169 71),(R Z2270 u124 124),Z3716⟩,⟨Z532,(R u92 Z1431 92),(R (R (R u50 Z2566 50) u54 54) u58 58),(R (R Z4111 u60 60) u124 124)⟩,⟨(R u71 Z749 71),Z1588,(R u57 Z3118 57),(R u71 Z749 71)⟩,⟨(R u50 Z884 50),Z1868,Z3479,(R u50 Z884 50)⟩⟩⟩,⟨⟨⟨Z61,(R Z964 u67 67),Z2064,Z3569⟩,⟨Z444,(R u57 Z1239 57),(R u126 Z2367 126),Z3783⟩,⟨Z594,(R Z1498 u125 125),Z2657,Z594⟩,⟨Z790,(R Z1629 u28 28),Z3317,Z790⟩⟩,⟨⟨Z159,(R u92 Z1001 92),(R (R Z2141 u44 44) u58 58),Z3614⟩,⟨Z470,(R u121 Z1280 121),(R Z2433 u103 103),Z3861⟩,⟨Z654,(R u126 Z1533 126),Z2850,Z654⟩,⟨Z811,(R u50 Z1732 50),Z3351,Z811⟩⟩,⟨⟨Z284,Z1129,(R Z2221 u123 123),Z3670⟩,⟨Z494,(R Z1366 u28 28),(R Z2487 u128 128),Z3973⟩,⟨(R u7 Z716 7),Z1565,(R (R u57 Z2929 57) u58 58),(R u7 Z716 7)⟩,⟨Z866,Z1825,Z3434,Z866⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1175 71),(R u109 (R u101 Z2304 101) 109),Z3724⟩,⟨(R Z541 u67 67),(R (R u92 Z1442 92) u124 124),Z2604,(R (R Z4150 u60 60) u124 124)⟩,⟨Z761,Z1592,Z3211,Z761⟩,⟨Z917,(R u37 Z1906 37),Z3506,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z932,(R Z1931 u54 54),Z3515⟩,⟨(R u1 Z398 1),Z1187,(R (R u109 Z2325 109) u125 125),Z3758⟩,⟨(R (R Z570 u28 28) u44 44),Z1447,Z2632,(R (R Z570 u28 28) u44 44)⟩,⟨Z770,Z1600,Z3233,Z770⟩⟩,⟨⟨(R u65 Z67 65),Z976,(R u121 Z2093 121),Z3577⟩,⟨Z452,(R u57 Z1250 57),Z2389,Z3801⟩,⟨(R (R Z625 u5 5) u45 45),Z1503,(R u120 Z2692 120),(R (R Z625 u5 5) u45 45)⟩,⟨Z797,(R u92 Z1637 92),Z3324,Z797⟩⟩,⟨⟨Z180,(R u22 Z1028 22),(R Z2168 u122 122),Z3620⟩,⟨Z478,(R (R Z1312 u28 28) u58 58),Z2445,Z3881⟩,⟨Z677,(R Z1547 u86 86),(R (R u120 Z2910 120) u128 128),Z677⟩,⟨(R u1 Z827 1),Z1773,Z3386,(R u1 Z827 1)⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1145 7),Z2254,Z3703⟩,⟨Z503,(R Z1393 u123 123),(R u57 Z2503 57),(R (R Z4031 u60 60) u124 124)⟩,⟨(R u71 Z733 71),Z1579,(R u57 Z3010 57),(R u71 Z733 71)⟩,⟨(R u22 Z876 22),Z1845,Z3446,(R u22 Z876 22)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z947,Z2029,Z3531⟩,⟨(R u65 Z418 65),Z1199,Z2344,Z3763⟩,⟨(R u92 Z578 92),Z1470,(R Z2642 u123 123),(R u92 Z578 92)⟩,⟨Z774,Z1609,Z3237,Z774⟩⟩,⟨⟨Z141,Z989,(R u121 Z2106 121),Z3591⟩,⟨Z456,(R u121 Z1268 121),(R u109 Z2412 109),Z3825⟩,⟨(R u109 Z635 109),(R u22 Z1511 22),Z2817,(R u109 Z635 109)⟩,⟨Z803,Z1712,Z3332,Z803⟩⟩,⟨⟨Z186,(R u22 Z1079 22),(R Z2193 u44 44),Z3651⟩,⟨Z483,(R Z1339 u122 122),(R Z2458 u44 44),Z3885⟩,⟨Z690,Z1556,(R u57 Z2922 57),Z690⟩,⟨(R u65 Z847 65),Z1799,Z3417,(R u65 Z847 65)⟩⟩,⟨⟨(R u7 Z335 7),Z1151,Z2262,Z3712⟩,⟨(R Z519 u3 3),(R u92 Z1425 92),(R (R (R u50 Z2562 50) u54 54) u58 58),(R (R Z4047 u60 60) u124 124)⟩,⟨(R u71 Z742 71),Z1583,(R u57 Z3014 57),(R u71 Z742 71)⟩,⟨(R u50 Z880 50),Z1865,Z3458,(R u50 Z880 50)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z954,(R u120 Z2056 120),Z3564⟩,⟨Z440,(R u120 Z1227 120),(R u126 (R u109 Z2358 109) 126),Z3778⟩,⟨Z587,(R Z1495 u125 125),Z2647,Z587⟩,⟨Z778,Z1626,(R (R Z3262 u123 123) u128 128),Z778⟩⟩,⟨⟨Z156,(R Z994 u28 28),Z2135,Z3596⟩,⟨Z460,(R u121 Z1276 121),(R u109 Z2421 109),Z3837⟩,⟨(R Z646 u69 69),Z1527,(R u120 Z2837 120),(R Z646 u69 69)⟩,⟨Z807,(R u50 Z1728 50),Z3338,Z807⟩⟩,⟨⟨(R u22 Z261 22),(R (R u22 Z1100 22) u54 54),(R Z2217 u123 123),Z3663⟩,⟨Z487,(R Z1363 u28 28),(R Z2484 u128 128),Z3963⟩,⟨Z703,Z1562,(R u57 Z2926 57),Z703⟩,⟨(R u65 Z856 65),Z1818,Z3430,(R u65 Z856 65)⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1171 71),(R Z2272 u124 124),Z3718⟩,⟨Z535,(R u92 Z1432 92),(R (R (R u50 Z2567 50) u54 54) u58 58),(R (R Z4137 u60 60) u124 124)⟩,⟨(R u71 Z751 71),Z1589,(R u57 Z3123 57),(R u71 Z751 71)⟩,⟨Z892,Z1869,Z3500,Z892⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z966 u67 67),(R u57 Z2067 57),Z3570⟩,⟨Z446,(R u57 Z1242 57),(R u126 Z2371 126),Z3784⟩,⟨Z599,(R Z1499 u125 125),(R u50 Z2663 50),Z599⟩,⟨Z791,Z1630,Z3319,Z791⟩⟩,⟨⟨Z160,(R u92 Z1005 92),(R Z2142 u58 58),Z3615⟩,⟨Z472,Z1282,Z2435,Z3866⟩,⟨Z656,(R u126 Z1536 126),(R (R Z2858 u103 103) u117 117),Z656⟩,⟨(R u1 Z814 1),Z1753,Z3353,(R u1 Z814 1)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u7 Z1132 7),(R Z2222 u123 123),Z3675⟩,⟨Z496,(R u92 Z1370 92),Z2488,(R (R Z3977 u60 60) u124 124)⟩,⟨(R u7 Z719 7),Z1566,(R u121 Z2942 121),(R u7 Z719 7)⟩,⟨(R u50 Z868 50),Z1831,Z3437,(R u50 Z868 50)⟩⟩,⟨⟨(R u71 Z369 71),Z1177,(R u109 (R u101 Z2307 101) 109),Z3742⟩,⟨(R Z544 u67 67),(R (R u92 Z1443 92) u124 124),Z2613,(R (R Z4159 u60 60) u124 124)⟩,⟨Z764,Z1594,Z3215,Z764⟩,⟨Z919,(R u37 Z1907 37),Z3508,Z919⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z935,Z2011,Z3527⟩,⟨(R u1 Z402 1),(R u22 Z1193 22),Z2329,Z3759⟩,⟨(R (R Z571 u28 28) u44 44),Z1462,Z2633,(R (R Z571 u28 28) u44 44)⟩,⟨Z771,Z1604,Z3234,Z771⟩⟩,⟨⟨(R u65 Z68 65),Z977,(R u121 (R u109 Z2096 109) 121),Z3578⟩,⟨Z453,(R u57 Z1251 57),Z2392,Z3803⟩,⟨Z628,(R u22 Z1505 22),(R u37 Z2716 37),Z628⟩,⟨Z799,(R u92 Z1643 92),Z3327,Z799⟩⟩,⟨⟨Z182,(R u22 Z1032 22),(R Z2169 u122 122),Z3644⟩,⟨Z479,(R Z1313 u58 58),Z2451,Z3882⟩,⟨Z678,Z1553,(R u57 Z2919 57),Z678⟩,⟨Z833,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3388,Z833⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1146 7),Z2256,Z3707⟩,⟨Z509,(R u92 Z1421 92),(R u121 Z2529 121),Z4034⟩,⟨(R u71 Z736 71),Z1580,(R u57 Z3011 57),(R u71 Z736 71)⟩,⟨(R u50 (R u22 Z877 22) 50),Z1846,Z3452,(R u50 (R u22 Z877 22) 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z948,(R (R Z2034 u39 39) u56 56),Z3534⟩,⟨(R u65 Z421 65),(R u120 Z1215 120),Z2347,Z3764⟩,⟨(R u92 Z580 92),Z1471,(R Z2644 u123 123),(R u92 Z580 92)⟩,⟨Z775,Z1610,(R (R (R Z3258 u123 123) u125 125) u128 128),Z775⟩⟩,⟨⟨Z152,(R Z991 u28 28),(R u121 (R u109 Z2109 109) 121),Z3593⟩,⟨Z457,(R u121 Z1270 121),Z2414,Z3830⟩,⟨(R u109 Z638 109),Z1512,Z2821,(R u109 Z638 109)⟩,⟨Z804,(R u50 Z1724 50),Z3333,Z804⟩⟩,⟨⟨Z187,(R u22 Z1087 22),(R Z2194 u44 44),Z3653⟩,⟨Z484,Z1341,(R Z2460 u44 44),Z3886⟩,⟨Z700,Z1557,(R u57 Z2923 57),Z700⟩,⟨(R u65 Z849 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3424,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z1161 71),Z2264,Z3713⟩,⟨Z520,(R u92 Z1426 92),(R (R (R u50 Z2563 50) u54 54) u58 58),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u71 Z745 71),Z1584,(R u57 Z3015 57),(R u71 Z745 71)⟩,⟨(R u50 (R u22 Z882 22) 50),Z1866,Z3465,(R u50 (R u22 Z882 22) 50)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z958,(R u120 Z2057 120),Z3566⟩,⟨Z441,(R u120 Z1228 120),(R u126 (R u109 Z2361 109) 126),Z3780⟩,⟨(R u92 Z588 92),(R Z1496 u125 125),(R u50 Z2650 50),(R u92 Z588 92)⟩,⟨Z785,(R Z1627 u28 28),Z3274,Z785⟩⟩,⟨⟨Z157,(R Z995 u28 28),(R (R Z2138 u44 44) u58 58),Z3610⟩,⟨Z461,(R u121 Z1277 121),(R u109 Z2424 109),Z3841⟩,⟨Z652,(R u126 Z1530 126),(R u120 Z2839 120),Z652⟩,⟨Z809,(R u50 Z1729 50),Z3339,Z809⟩⟩,⟨⟨(R u22 Z264 22),(R (R u22 Z1101 22) u54 54),(R Z2219 u123 123),Z3665⟩,⟨Z488,(R Z1364 u28 28),(R Z2485 u128 128),Z3964⟩,⟨Z704,Z1563,(R u57 Z2927 57),Z704⟩,⟨Z864,Z1819,Z3432,Z864⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1172 71),(R Z2273 u124 124),Z3719⟩,⟨Z538,(R u92 Z1434 92),Z2594,Z4142⟩,⟨Z758,Z1590,(R u126 (R u118 Z3204 118) 126),Z758⟩,⟨Z904,Z1870,Z3501,Z904⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z969 u67 67),(R u57 Z2074 57),Z3572⟩,⟨Z447,(R u57 Z1244 57),(R u126 Z2374 126),Z3787⟩,⟨Z602,Z1500,(R u120 Z2679 120),Z602⟩,⟨Z794,(R Z1631 u28 28),Z3321,Z794⟩⟩,⟨⟨Z161,Z1019,(R (R Z2143 u44 44) u58 58),Z3616⟩,⟨Z473,Z1288,Z2437,Z3868⟩,⟨Z657,(R u126 Z1539 126),(R u120 (R u118 Z2886 118) 120),Z657⟩,⟨(R u1 Z817 1),(R (R (R Z1761 u97 97) u102 102) u114 114),Z3382,(R u1 Z817 1)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R u7 Z1137 7),Z2250,Z3689⟩,⟨Z497,(R u92 Z1372 92),(R u57 (R u50 Z2490 50) 57),(R (R Z3996 u60 60) u124 124)⟩,⟨(R u7 Z722 7),Z1568,(R u121 Z2943 121),(R u7 Z722 7)⟩,⟨(R u22 Z869 22),Z1834,Z3439,(R u22 Z869 22)⟩⟩,⟨⟨Z386,Z1182,(R u109 (R u101 Z2311 101) 109),Z3743⟩,⟨Z546,(R (R u92 Z1444 92) u124 124),Z2616,(R (R Z4166 u60 60) u124 124)⟩,⟨Z765,Z1595,Z3221,Z765⟩,⟨Z921,(R u37 Z1909 37),Z3509,Z921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2202838 ok2202838)
