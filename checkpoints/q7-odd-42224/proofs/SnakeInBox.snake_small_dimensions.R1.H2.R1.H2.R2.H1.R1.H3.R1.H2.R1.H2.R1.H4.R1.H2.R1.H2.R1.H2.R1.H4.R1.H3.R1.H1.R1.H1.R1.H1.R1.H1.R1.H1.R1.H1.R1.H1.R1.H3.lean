import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 14362542166) (lf 141841429446662) (lf 141841429446662)) (lf 11879702699) (lf 14295916691) (lf 16712130743)) (node (node (lf 14027071633) (lf 16644964464) (lf 14027071633) (lf 14027071633)) (lf 1396149973036711974) (lf 69825498701911) (lf 3293443)) (node (lf 1318945) (lf 69823216705567) (lf 128108608659657) (lf 3522875)) (node (lf 100617059377319) (lf 8486430125394151096454) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 882795696314450053) (lf 102266795671606) (lf 882795696314450053) (lf 882795696314450053)) (lf 62125695688745) (lf 14967038103) (lf 8523833435)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 1585320401323032608) (lf 3293455)) (node (lf 1335331) (lf 140200551866551) (lf 132506789159081) (lf 3457353)) (node (lf 92919941079177) (lf 1794253) (lf 110621361578709332567638062) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 16107044931) (lf 110512261111941) (lf 110512261111941)) (lf 97318524526761) (lf 1794139) (lf 208915598884956)) (node (lf 120407194820755) (lf 11585104751532957909018) (lf 1876069) (lf 3227943)) (node (lf 3020202019) (lf 106115691421873) (lf 16040943787) (lf 3473751)) (node (lf 129204227498147) (lf 15906513101) (lf 13577312605488510795824) (lf 3506559))) (node (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 6510321755) (lf 14093884496544365527102)) (node (lf 4228112411) (lf 138551150198956) (lf 1892455) (lf 3375413)) (node (lf 1026915284316102818) (lf 1728707) (lf 68726792429613) (lf 3391845)) (node (lf 6936768500368374268044) (lf 62128917192777) (lf 679987) (lf 16107044871)))) (node (node (node (node (lf 1597573) (lf 16107372656) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 14832804051) (lf 16577781975)) (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (lf 11437260579116744491030) (lf 140202833862875) (lf 3482023)) (node (lf 4362346513) (lf 96114251522628260181950494) (lf 132506789404841) (lf 3408193)) (node (lf 127005875364007) (lf 44535120453641) (lf 8855504637150434525356) (lf 3342703))) (node (node (node (lf 581639) (lf 14228602938) (lf 581639) (lf 581639)) (lf 62125695672361) (lf 16711950551) (lf 17114833147)) (node (lf 7895918115861830975622) (lf 101717107875993) (lf 6913040483) (lf 3227927)) (node (lf 11208532131) (lf 140200551833759) (lf 9150634525732254580904) (lf 3195211)) (node (lf 6789194545579406164104) (lf 1925339) (lf 132507192090799) (lf 3375485))) (node (node (node (lf 7379382255801213173892) (lf 17047249022) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 139105067049149)) (node (lf 270363) (lf 7010609527555859234970) (lf 1603340847750594596) (lf 3424553)) (node (lf 55528357437477) (lf 7121298999747529801888) (lf 68727060930667) (lf 3440987)) (node (lf 1053937981860438178) (lf 15906611405) (lf 132507192074417) (lf 11275395112))) (node (node (node (lf 1187857) (lf 15436775526) (lf 1187857) (lf 1187857)) (lf 483379) (lf 8389402717) (lf 1148555360443547838)) (node (lf 86441664369572614550798358) (lf 35738356244527) (lf 1612349146650951718) (lf 3506485)) (node (lf 30239321546787) (lf 1459208065542299714) (lf 110016824868412175078228012) (lf 3539301)) (node (lf 8707709974640019669132) (lf 123709085556881) (lf 2023635) (lf 17046757502)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 120960574963908) (lf 16712016057)) (node (lf 945853788618670227) (lf 105015642841239) (lf 8265145767599913156766) (lf 3211529)) (node (lf 106113677910169) (lf 140200686117051) (lf 136905372803301) (lf 3522881)) (node (lf 8486322024707295297670) (lf 1477224663142137864) (lf 62129856929895) (lf 3457393))) (node (node (node (lf 1630343) (lf 16644571200) (lf 1630343) (lf 1630343)) (lf 35737416572945) (lf 16711852233) (lf 17114816747)) (node (lf 10268893321) (lf 136902151184553) (lf 6913024035) (lf 3522845)) (node (lf 11476983971) (lf 1581121) (lf 7449976939) (lf 3342667)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 140203773452463) (lf 3473789))) (node (node (node (lf 1207006484530069517) (lf 16644636744) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 106114751766673) (lf 14967070931) (lf 139104999932092)) (node (lf 761889) (lf 9224218816401005428890) (lf 130307497681061) (lf 3391789)) (node (lf 95119098552483) (lf 869299194036617376) (lf 68726792478765) (lf 3375457)) (node (lf 11068532859376786292772) (lf 1712335) (lf 1085498367919390896) (lf 13422878792))) (node (node (node (lf 82209907429036952849055752) (lf 17047388286) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550856883) (lf 139103053717709) (lf 3162371)) (node (lf 14966595743) (lf 35738356211743) (lf 9076870068535266394310) (lf 3424567)) (node (lf 56628540153895) (lf 125908377247941) (lf 139104127639781) (lf 3457383)) (node (lf 7449485359) (lf 132506252353681) (lf 2056371) (lf 12483493946)))) (node (node (node (node (lf 13221568645) (lf 16644374568) (lf 13221568645) (lf 13221568645)) (lf 26941189365801) (lf 1540282755446358038) (lf 8389615723)) (node (lf 1252047977422446598) (lf 9076653869361651925158) (lf 12986944728738600452128) (lf 3162383)) (node (lf 123708011454617) (lf 140200686117039) (lf 136904835899561) (lf 3342661)) (node (lf 1333091880732508196) (lf 876621) (lf 69826572574767) (lf 3359091))) (node (node (node (lf 1188989885118226438) (lf 1736899) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 91880723694654925561987088) (lf 16711950489) (lf 16846119099)) (node (lf 3959676955) (lf 1116994424628641944) (lf 15772475619) (lf 3457315)) (node (lf 1351717) (lf 1441187619047604256) (lf 15906726115) (lf 3277139)) (node (lf 58827831877675) (lf 7315628109) (lf 1974385) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 15302516836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 16846119067) (lf 1720444884832075870)) (node (lf 2214846491) (lf 139100906021037) (lf 1062977070778040484) (lf 3522863)) (node (lf 125905692598437) (lf 680003) (lf 68727060930637) (lf 3490145)) (node (lf 103915460059301) (lf 1712209) (lf 1007699) (lf 14362001415))) (node (node (node (lf 10805715081) (lf 16644833376) (lf 10805715081) (lf 10805715081)) (lf 12550824083) (lf 1826911) (lf 3227907)) (node (lf 12819095703) (lf 34638576148527) (lf 9076870068535266164902) (lf 3359035)) (node (lf 88859811084653856798556166) (lf 7822338331541218279556) (lf 132507057823949) (lf 3539307)) (node (lf 4228243495) (lf 6107619411) (lf 1126035161941164210) (lf 13423018056))))) (node (node (node (node (node (lf 1106053) (lf 15033630816) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 14698602707) (lf 17114783975)) (node (node (lf 14027202705) (lf 138554572243056) (lf 14027202705) (lf 14027202705)) (lf 1396149973036711958) (lf 53332690001951) (lf 3326211)) (node (lf 4362346527) (lf 69823216672815) (lf 128108608659625) (lf 3277119)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 139104127590573) (lf 3244399))) (node (node (node (lf 73735) (lf 109963377180726) (lf 73735) (lf 73735)) (lf 62126769446959) (lf 9076798001593970114710) (lf 8523833403)) (node (lf 118209782145171) (lf 106115288719529) (lf 15101321425) (lf 3326223)) (node (lf 2617548835) (lf 140200551866543) (lf 136904835670185) (lf 3490121)) (node (lf 128104447402149) (lf 1925325) (lf 110621361574202983892762670) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 16107724912) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783085) (lf 6241869851) (lf 1711436586065690716)) (node (lf 120409073868947) (lf 11585104751532957843482) (lf 59930162520101) (lf 3309863)) (node (lf 55528357404707) (lf 106115691421857) (lf 9224444023324234498218) (lf 3490135)) (node (lf 129205167038635) (lf 14832738501) (lf 1657386792661942320) (lf 3539327))) (node (node (node (lf 1433735) (lf 14363033686) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 8389369947) (lf 140204578824415)) (node (lf 4228112407) (lf 138551351550124) (lf 1612349146651181126) (lf 3391797)) (node (lf 1026915284114751620) (lf 1859779) (lf 59930162339885) (lf 3424613)) (node (lf 8707709976289488486564) (lf 53331750363153) (lf 1666398938913718322) (lf 16107233392)))) (node (node (node (node (lf 1204359) (lf 2031768) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 14295916741) (lf 16577781943)) (node (lf 14161207443) (lf 105015777091751) (lf 140202699612375) (lf 3514795)) (node (lf 6509830161) (lf 106115691405495) (lf 136904835915977) (lf 3440961)) (node (lf 6715398561535624495238) (lf 1477224663142154308) (lf 9298240007368015970476) (lf 3375473))) (node (node (node (lf 1122439) (lf 125356808634426) (lf 1122439) (lf 1122439)) (lf 35737416605713) (lf 16711868569) (lf 16980599019)) (node (lf 7896026205551422750854) (lf 136901614297257) (lf 7181475939) (lf 3277079)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 9150666052579047833768) (lf 3244363)) (node (lf 8560118009301034123428) (lf 1053962173398220994) (lf 140203907735783) (lf 3391869))) (node (node (node (lf 3020038157) (lf 14228717640) (lf 3020038157) (lf 3020038157)) (lf 106114751766697) (lf 14967087323) (lf 139104127525053)) (node (lf 6241394715) (lf 9224227824150620029098) (lf 1603336999258325028) (lf 3457321)) (node (lf 6778331173) (lf 869299194305118384) (lf 62129722712109) (lf 3490139)) (node (lf 1053944579064430763) (lf 663631) (lf 1085498367919587536) (lf 12214255623))) (node (node (node (lf 3288473613) (lf 16107864176) (lf 3288473613) (lf 3288473613)) (lf 417827) (lf 8389369933) (lf 1148555359906676926)) (node (lf 10805829787) (lf 35738356244511) (lf 13208364209366475784230) (lf 3522869)) (node (lf 56627600613411) (lf 1459221259950268482) (lf 132507057873125) (lf 3359079)) (node (lf 8707709976289488437388) (lf 132505178579089) (lf 2023603) (lf 11275534376)))) (node (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 1761367) (lf 136905708339384)) (node (lf 1237015) (lf 100617327796375) (lf 9371954918370892693662) (lf 3227913)) (node (lf 123705863954585) (lf 106115691372719) (lf 132506789388489) (lf 3547567)) (node (lf 1384489) (lf 15638012103) (lf 69826572574827) (lf 3482023))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 14295834777) (lf 17114816731)) (node (lf 10805780617) (lf 136902151184537) (lf 15504023779) (lf 3522847)) (node (lf 12013854883) (lf 1441187619047604256) (lf 7449960491) (lf 3440973)) (node (lf 8560118009301034107016) (lf 7315529805) (lf 8855513644349823500462) (lf 3506557))) (node (node (node (lf 95117487743109) (lf 138551887888456) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607917) (lf 16846151899) (lf 1139548160517701820)) (node (lf 761869) (lf 9224227823600260169882) (lf 130307766132933) (lf 3440941)) (node (lf 125905424130211) (lf 869298094524989600) (lf 68727060930661) (lf 3408225)) (node (lf 11068532857727317475340) (lf 1695943) (lf 1085498367650955440) (lf 1695879))) (node (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (lf 12282388643) (lf 1008927827197329612) (lf 3187075)) (node (lf 10671579287) (lf 69823350956087) (lf 9076870068535266394278) (lf 3473719)) (node (lf 56628540137507) (lf 117111747289221) (lf 130307900350637) (lf 3506535)) (node (lf 3154468903) (lf 8855446076609906966728) (lf 1859795) (lf 12886147136)))) (node (node (node (node (lf 11074117765) (lf 102266124582956) (lf 11074117765) (lf 11074117765)) (lf 35737416622125) (lf 1540278906820018198) (lf 8389615707)) (node (lf 87421443301523) (lf 9076653869361651925142) (lf 1585320401457348640) (lf 3211535)) (node (lf 1008894837821472912) (lf 140200686117023) (lf 128108474212521) (lf 3375433)) (node (lf 1333088032240467976) (lf 876635) (lf 69826438324327) (lf 3391859))) (node (node (node (lf 1188989886728839174) (lf 14362894422) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 91882494649641645491191848) (lf 16711753881) (lf 2072701)) (node (lf 6107389979) (lf 1531963) (lf 15504007331) (lf 3522851)) (node (lf 24741763391523) (lf 1441187619047604256) (lf 15906726059) (lf 3359063)) (node (lf 10994736874783114616866) (lf 100344827939109294114897932) (lf 1657386792662171728) (lf 3408255))) (node (node (node (lf 1187975) (lf 16107823216) (lf 1187975) (lf 1187975)) (lf 132503030800529) (lf 9224371956933029675162) (lf 1720444884832075838)) (node (lf 2214846487) (lf 139101174472877) (lf 1044961022799544484) (lf 3178801)) (node (lf 125905424130181) (lf 811075) (lf 68727060930605) (lf 3514795)) (node (lf 130304812916909) (lf 53331750395977) (lf 1007667) (lf 14362402902))) (node (node (node (lf 11879456905) (lf 131956697071716) (lf 11879456905) (lf 11879456905)) (lf 837769598262853778) (lf 53332690034775) (lf 3252619)) (node (lf 14966579351) (lf 34638576148511) (lf 9076870067985174806694) (lf 3391803)) (node (lf 88859811120685952352403462) (lf 8412634141899923931268) (lf 132507057823917) (lf 3178861)) (node (lf 7449468967) (lf 1522266157846519874) (lf 17114800375) (lf 1245263))))) (node (node (node (node (node (lf 1204357) (lf 15302066276) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 14698569875) (lf 17114783959)) (node (node (lf 7674638256168252833928) (lf 16913465468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146124410372118) (lf 69825498701855) (lf 3350935)) (node (lf 6509830175) (lf 69823216672799) (lf 136905372803303) (lf 3350935)) (node (lf 127005875314855) (lf 1646665) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 188423) (lf 14228570166) (lf 188423) (lf 188423)) (lf 35737416605737) (lf 16711868629) (lf 8255266875)) (node (lf 118209782210711) (lf 106115288719513) (lf 15101305041) (lf 3490065)) (node (lf 6644080675) (lf 140200551866527) (lf 9150666052579048063176) (lf 3539273)) (node (lf 97318121824393) (lf 1794243) (lf 132507192090855) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 2031683) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 8255168603) (lf 208915598770268)) (node (lf 119857371898002) (lf 11585104749883086422042) (lf 59930162274341) (lf 3375401)) (node (lf 6778298403) (lf 106115691389105) (lf 1941613) (lf 3539287)) (node (lf 129205167055019) (lf 15906480325) (lf 1657386792527724592) (lf 1245191))) (node (node (node (lf 1433759) (lf 15034122336) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 68725987057741) (lf 1148555360443678942)) (node (lf 6375596055) (lf 1564735) (lf 1612349146651181094) (lf 3424565)) (node (lf 1026915284316102788) (lf 1613893) (lf 68726792233005) (lf 3457381)) (node (lf 8707655931444491223180) (lf 62128917192721) (lf 2056439) (lf 2031623)))) (node (node (node (node (lf 1335431) (lf 16912679036) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 121510330785989) (lf 16577650871)) (node (lf 12013756563) (lf 101717107859607) (lf 140202699612319) (lf 3547567)) (node (lf 6510092321) (lf 106115691405487) (lf 136904835915945) (lf 3473729)) (node (lf 8486285992611741450374) (lf 1477220814650114056) (lf 9298226494919463764140) (lf 3408241))) (node (node (node (lf 1237127) (lf 16644522042) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 16711950549) (lf 16980599003)) (node (lf 88520954929289) (lf 136901614297241) (lf 6778806307) (lf 3195163)) (node (lf 12013838499) (lf 9371810785588751483038) (lf 9150666052578913616040) (lf 3260747)) (node (lf 8560081976655523119240) (lf 1679437) (lf 140203907735727) (lf 3416479))) (node (node (node (lf 5167521805) (lf 125357748158536) (lf 5167521805) (lf 5167521805)) (lf 97318390276241) (lf 16846135515) (lf 139105000063196)) (node (lf 221197) (lf 9224227824150620029082) (lf 1603340847750348836) (lf 3522857)) (node (lf 6778363941) (lf 869299194305118368) (lf 68726792478821) (lf 3244383)) (node (lf 1053944579064422562) (lf 778319) (lf 1085498367919587504) (lf 1597575))) (node (node (node (lf 3288473609) (lf 2031828) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 139103053766869) (lf 1148553160883421374)) (node (lf 10805829783) (lf 69823350956091) (lf 128108608643239) (lf 3359031)) (node (lf 30239724216359) (lf 125908377215173) (lf 139104396091627) (lf 3408231)) (node (lf 3288719399) (lf 132506252353737) (lf 2056419) (lf 11543969836)))) (node (node (node (node (lf 873787397950718084) (lf 13892911144) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715651750) (lf 52232641372183) (lf 2056315)) (node (lf 47832447049751) (lf 105015642742935) (lf 1843297) (lf 3293449)) (node (lf 106113677861009) (lf 106115691372703) (lf 132506789388457) (lf 3178821)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 69826572574823) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 16711852185) (lf 17114816699)) (node (lf 828750302635278472) (lf 136901614182553) (lf 15772459235) (lf 3359011)) (node (lf 12013887651) (lf 175926223028272) (lf 109412288176133265261609002) (lf 3457357)) (node (lf 32438747504683) (lf 7315497029) (lf 9372026984762365821102) (lf 3539325))) (node (node (node (lf 112159850864772) (lf 1736783) (lf 112159850864772) (lf 112159850864772)) (lf 132503030833297) (lf 14967070875) (lf 139104060407996)) (node (lf 1279072873855795212) (lf 106115557187757) (lf 130307497435301) (lf 3457325)) (node (lf 125905692565667) (lf 565315) (lf 62129722662989) (lf 3440993)) (node (lf 11068532859376786243596) (lf 1827023) (lf 1085497268139327664) (lf 1736711))) (node (node (node (lf 11879456909) (lf 16644751446) (lf 11879456909) (lf 11879456909)) (lf 12282388627) (lf 1135030266232520916) (lf 3195139)) (node (lf 12819095707) (lf 69823350956079) (lf 8781695141208057757862) (lf 3506487)) (node (lf 56628540203047) (lf 125908377182341) (lf 139104127639725) (lf 3539303)) (node (lf 4228243499) (lf 8265082710607389065360) (lf 1859763) (lf 1245251)))) (node (node (node (node (lf 13221601413) (lf 14228488236) (lf 13221601413) (lf 13221601413)) (lf 62125695688749) (lf 1540282755446259734) (lf 8389615675)) (node (lf 100615582834835) (lf 9076626847213796245654) (lf 12986944728738600452128) (lf 3244303)) (node (lf 1008911880453079192) (lf 105015911309487) (lf 136905372803273) (lf 3408201)) (node (lf 1333091880732508168) (lf 12175328519692063703106) (lf 69826438291503) (lf 3424627))) (node (node (node (lf 92918464454789) (lf 15301640259) (lf 92918464454789) (lf 92918464454789)) (lf 91882494582086001678942224) (lf 1117015867253227720) (lf 1711436586065690716)) (node (lf 1270064576834289691) (lf 11584834533905444192282) (lf 15772442787) (lf 3178789)) (node (lf 2751766563) (lf 175926222913568) (lf 16040943843) (lf 3408215)) (node (lf 102816082665643) (lf 14027432133) (lf 1657386792662171696) (lf 3441023))) (node (node (node (lf 1302673) (lf 2031695) (lf 1302673) (lf 1302673)) (lf 132504104607889) (lf 1810525) (lf 1720444884831944766)) (node (lf 4228128799) (lf 105565801365676) (lf 1062975421309026468) (lf 3211569)) (node (lf 125905692565637) (lf 1614019) (lf 62129722466349) (lf 3539297)) (node (lf 130304812884133) (lf 62128917192781) (lf 811091) (lf 15301640199))) (node (node (node (lf 14026940553) (lf 16644866148) (lf 14026940553) (lf 14026940553)) (lf 20669939748) (lf 69825498701915) (lf 3260675)) (node (lf 14966841503) (lf 69823216705591) (lf 132506789404901) (lf 3440955)) (node (lf 100616656707747) (lf 56630687899719) (lf 139104396091597) (lf 3244397)) (node (lf 7449600047) (lf 14430150867) (lf 16712130791) (lf 1695896))))) (node (node (node (node (node (lf 1335429) (lf 15436284006) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 8043744303020015894674) (lf 17114783927)) (node (node (lf 10403111059) (lf 17047683198) (lf 10403111059) (lf 10403111059)) (lf 1396149973036613654) (lf 105785658223678075989245982) (lf 3449251)) (node (lf 53330676293663) (lf 96114251527134608856825886) (lf 132506789404873) (lf 3375425)) (node (lf 127005875298467) (lf 44535120453701) (lf 139104127393965) (lf 3309935))) (node (node (node (lf 319495) (lf 16644489270) (lf 319495) (lf 319495)) (lf 26941055115281) (lf 14430150809) (lf 8255135803)) (node (lf 6715326495144419672198) (lf 136902151184567) (lf 1859683) (lf 3211543)) (node (lf 87650737709102135901454371) (lf 140200551833775) (lf 8855486620552901755048) (lf 3162443)) (node (lf 128104447385737) (lf 1925315) (lf 140203907735787) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 2031811) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 6376087579) (lf 139105067180253)) (node (lf 119859250970779) (lf 105016045559979) (lf 1603340847750594628) (lf 3408169)) (node (lf 3020234789) (lf 106115557171377) (lf 62129722712165) (lf 3359067)) (node (lf 837765199746654370) (lf 13758931085) (lf 132507192107241) (lf 1245319))) (node (node (node (lf 927837191354318982) (lf 15302557796) (lf 927837191354318982) (lf 927837191354318982)) (lf 450611) (lf 6510321741) (lf 1148555360443678910)) (node (lf 6375858207) (lf 35738356244535) (lf 1612345298024710182) (lf 3473717)) (node (lf 1368103) (lf 55530505183301) (lf 110016382146554406048989228) (lf 3506533)) (node (lf 8707709976289488486540) (lf 132505178579145) (lf 2023651) (lf 2031751)))) (node (node (node (node (lf 1335443) (lf 17046896766) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 14832804037) (lf 16712130793)) (node (lf 14161240211) (lf 105015642841255) (lf 140202699579551) (lf 3178761)) (node (lf 53330676293649) (lf 106115691405471) (lf 128108608430249) (lf 3506497)) (node (lf 8486322021408760414342) (lf 1477224663142154248) (lf 1957999) (lf 3441009))) (node (node (node (lf 1368199) (lf 14228652096) (lf 1368199) (lf 1368199)) (lf 62125695672337) (lf 15101239449) (lf 16980598971)) (node (lf 10805780631) (lf 106115288604825) (lf 7181492323) (lf 3490077)) (node (lf 15235063971) (lf 9371806279240076607646) (lf 1925227) (lf 3293515)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 140203773485287) (lf 3441021))) (node (node (node (lf 5167751181) (lf 131954818023496) (lf 5167751181) (lf 5167751181)) (lf 132503030833321) (lf 14832853147) (lf 139105000063164)) (node (lf 761883) (lf 9224227824150619963546) (lf 130307766132963) (lf 3309867)) (node (lf 10773348923201055662114) (lf 869299194305052832) (lf 59930565189677) (lf 3318163)) (node (lf 1417261) (lf 909391) (lf 8892402629997261095088) (lf 13422362631))) (node (node (node (lf 5436219409) (lf 16913170556) (lf 5436219409) (lf 5436219409)) (lf 3959840803) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 12819112095) (lf 35738356211759) (lf 131407277777063) (lf 3408183)) (node (lf 56628003282983) (lf 125907571875973) (lf 132507057873069) (lf 3424615)) (node (lf 4228259887) (lf 132505178546321) (lf 2056403) (lf 12215058486)))) (node (node (node (node (lf 11074084997) (lf 14228455464) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 1540282755446358086) (lf 8523849851)) (node (lf 1252030385236402182) (lf 7010591510958326464662) (lf 1585320401457348688) (lf 3326221)) (node (lf 123705863905425) (lf 140200686117047) (lf 136904835899593) (lf 3227973)) (node (lf 26940786663433) (lf 745549) (lf 62129856897071) (lf 3539313))) (node (node (node (lf 1188972292932182022) (lf 1736771) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 62126769446929) (lf 16711950537) (lf 16846250171)) (node (lf 1269787) (lf 864792845495894168) (lf 15369789603) (lf 3391779)) (node (lf 8338730055520019054755) (lf 175926223028256) (lf 16040960235) (lf 3195219)) (node (lf 32438613270563) (lf 5167947789) (lf 9372022478413690945710) (lf 3359103))) (node (node (node (lf 112161729912964) (lf 1736911) (lf 112161729912964) (lf 112161729912964)) (lf 106114751733905) (lf 14698569883) (lf 2089087)) (node (lf 1302559) (lf 139101174472891) (lf 1062977070778040516) (lf 3522861)) (node (lf 95119098552453) (lf 581699) (lf 62129722662957) (lf 3473761)) (node (lf 103915728511147) (lf 1958095) (lf 1007715) (lf 1736839))) (node (node (node (lf 14026940557) (lf 138552827412566) (lf 14026940557) (lf 14026940557)) (lf 12550824099) (lf 1135030266232471756) (lf 3219847)) (node (lf 14966579355) (lf 69823350956063) (lf 9076843046387410583718) (lf 3522871)) (node (lf 88858040197222780681601030) (lf 8412670172896167502018) (lf 139104396091621) (lf 3441003)) (node (lf 7449468971) (lf 1728595) (lf 1728691) (lf 1597592)))) (node (node (node (node (lf 13221798021) (lf 16644407340) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 14967038151) (lf 8523833451)) (node (lf 100615985504407) (lf 9076653869361651826838) (lf 1585320401457250336) (lf 3260687)) (node (lf 1008911880453030032) (lf 105015911309471) (lf 136905372803241) (lf 3424585)) (node (lf 1333091880732491784) (lf 1679555) (lf 110620845065368920025317422) (lf 3506547))) (node (node (node (lf 92919001325701) (lf 15302418532) (lf 92919001325701) (lf 92919001325701)) (lf 91882494649641645491191824) (lf 1117015867253129368) (lf 208915598884972)) (node (lf 102815008776339) (lf 11585104751532957909034) (lf 8634112179769926238370) (lf 3211559)) (node (lf 55528088969251) (lf 106115691421881) (lf 16846282987) (lf 3424599)) (node (lf 102815948431523) (lf 14832771277) (lf 13577312605488510795824) (lf 3473791))) (node (node (node (lf 1433745) (lf 2031823) (lf 1433745) (lf 1433745)) (lf 7084346957107568115856) (lf 68725987057755) (lf 1720444884026638398)) (node (lf 6375612447) (lf 138551351550138) (lf 1062977070777794724) (lf 3309873)) (node (lf 774711505958748292) (lf 1630403) (lf 68726792429645) (lf 3375461)) (node (lf 130304812884109) (lf 53331750395921) (lf 811059) (lf 15301927012))) (node (node (node (lf 11879587985) (lf 16644882534) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 53332690034719) (lf 3285391)) (node (lf 8191210140627843104918) (lf 69823216705583) (lf 136904835916005) (lf 3473723)) (node (lf 127004935774371) (lf 7896134315035445444742) (lf 139104396091565) (lf 3309933)) (node (lf 91277957943850287122169894) (lf 14698586323) (lf 16712130775) (lf 1736856))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59c4fe4a1183720afa4a9c29b0532027c4a944478c2e111a507c3150626019a506c2e5135d282e4f0868704f9282613388dc9257095c4954a078c0e19ac33483d70be214fc14c81850b652676193832900cd19b602180848cd719b42f2866a88ef0f842e2447588ee0e8423a404180822672372c4b313f1111e37284470c8128162a081c8940706fc09b4a0187f211ec20b471586d21c544ffc7a50ce2000238bc7a10e2d27f6172828093f7024c20d46938f421a4a4fcc6030b5613c24fbc57d0c9924ce151893293eb092c1a549f3829a158434388da93e318744f7c4690c811cc6398839c93db22fc19b49eb8296067a4e1c4a9134a270c26447618f5a1d824f4c2670509279e236845a93cb0f8c1c749e38bca0a624f0c5db0bbe190c4efc7650991277625784b1113d1b2e0b3829c8d631ac436549db8bca22f24ecc63f13af23d42e2490582fa241249bc37d09cd2266128824300cd08e611c889900b11d9649b876493ab154c31f49d18c522744407469b8d3601624e9c4a909c52746314895b90e210d444348b18c522184315884910e222c44ad85ef06e210424e7c41106ca0e32344c6890d95273610081ca9397061414c49c98bca184a33dc67b033d1b263d186c8938f13f426c467b8cf61b224e2c3e109411cae395839c9387249436349c18b0e26ea4dfc22d067926f6050829a93770b6c32a49b98a061362056c0ad03511cb61b884dc8cff0e7433f872c936f05b417c828086df0dbc26d46878dca1b9c34386890f5e1d944dac6430bae13224c6c4b30a0626324d9c99302b606bc26c84db078a00641bc49b181420a724d7c171050126a6116855b135126b602f8251065e0d424d5c503035526a630e82e70c7e233419a47ab804a009c14247618ec21eac4d3c4c90bae18fa4d2c1710331268e0b8819a823f047c32783c312b526862888612932f11b44cb473b8f721cea0b2c27106160b320b0c161000e05924cfc11504ae0abc1a8430980b20c24381c69f0f0a1c0a4cec15b035d266e078899980fe019a4cbc3ff08212656259836d0a02136a4c9c15b06ea136a4c8c5a5097213c24c7c09f00cd26360a984d88f6f1edc3dc86e0848f091c033498b8ad612d426b49898bda199a4c3c3170ccd25063148940930b097412480668e4f01fc10380668ce719cc393839c930712a42644897912e0a024c0c23712ff0f942e2497d8706143c1bf497b8c2e18fa223c7a30f5d047e32a86510ada15f4223411d823a017408f49798c460afa4bbc5db0cb925d62eb85db099622ee45d827c92e7084410381b092e3176c32046af837a1aba4b7c20f036125b61b684d692d716542dd49698bda194a4b3c72907391abe18e82ca8d171a2c35749658c0e0a6a4b1c323064a019a444c15103510c3e317863511110c36186830e92c3120432e495f86420a6a4aec181063a0a5a4adc62b088f18b41d54443888e110c24e495991e21ea24abc3190636019a485c1b1025206ca3b5c90b0ed52556185829a92a70604033491d923a0cf24a8c4b309ad253e2c184d8929b15dc26c494b8a8a117432649498c0e0ca414d4947878a0f0c3264945830a06ba4a1c6290c9925062d58666927f18d4169493d8c2e158431f493b8c3a190249cc5e5059924de3c987b0926b0c5c3038666861f0c3c0334933830224be4978313126317ac14f420582fa09cc14b40ef840a03bc033492f86260a5a496c245030206c2358c6890dcd1a3634686b08dab1e4c36a492b848a019a494c4cd124f1e34492c7ad0ec1248e0d981b10252058a490c57f0c9d1ab63d386ac8da31eb4368491f8b06193a48ec6e30e1120e641c8014923710ec48cc43310d9245e3eb885700cd245620080908ec71e8c3b149138cb224464788750921f133c2fc490d81ee0312485c7b90f15242617e865c920f01641ce869b0f4e1ca2482c299053a03e405449038be6102c26d49018bf6184a47fc5fd09fe184a47ec8cd067923ee38787598eb61d6247cc49b11ef1eac3d6875291eb232c3c648f391e21e2a472c8e50f6d1dbe3d1876e8def1a3437b48f18f721eda477c4b30a0613ca053c0f3010e029a476c10d067523ae3de86f18f461bc2474c7bd0e7f1e8c39f48e782e21392472c7b90e0d09562bd825503d601dc2ea46eb8d1a1baa471c5450c7d1e662f186410f321ee43d448a3862e228a470c7990bc51a8e12c811106a11a1602c86850d452326464885091bf11a424d48dd828e09f246dc14d04f92366098819091470abc18d825900ce010c45148d78a2215ec26c48d584b6010c0d848d384ce0a02468c14b04f9233e45087ae919b1c24465c7ad0f5523263fc88c7886a212a462c4050bf1230e3af88c18f721daa45fc7070ddb1ee437648bd8a3e184a33dc7a30e1519e6000867b0cf122ee37388b98f261d9245bc26904f922d6133827c9167100c21147118d1a1c42458c46d08e20eaa457c093050522b618b832105b922ae08683369153017402f832a914f0abc08a88a5808602d2451c1b1036604a40c848a18d0e1b9244fc39d0e621a0e00086850d05227630e863e8dc71eb4371489b80b208f444cc6990f4a1b6a44bc17502e619de02c869b0ceb19dc33a8000912b14240c281b0874f0e9c00a48938bbe0a02448c1750b2e1392447c3dd08ce1282446c46108f6126a445c22d0669) (ReplayFast.packedGroup 6 0x29d62fe84f709e229ce108818a94e3156c11489d894df1cdc37a49139226125a536c2fb05f21a0206cc2eb01b20cda535c1fb03e2066206cc0d9058126de13689b694d317742734a678b4e18c43324a658e5612b433c4a63843e0bd419a4a618c1612ec0c384f294bf04f433a4a5d84da26ba36fc2fd0cb508fe36f823e8eff159c1ce877e92cb0c5c4b2413f895a04fa52dc13b02d2066252cc23306691dde42b87768fd318b431587fd00121fa252bc5770c991d1e42c87468d97024c365485b8afe161c00a48598aee160400ac85b0026002400880148e8f21ec42c857d002600243a34a5585ca199a529c30506061a6a09fc13f09911fa63fe862b0c5a1fa2528c10b0941293e1b083630bf10f2e1e583cd093d293610f82e90669292e06e80df0cb928f61ac835b11c125a63118485147920564b484dc8e73205439c4a498f7e1ccc2714a478e5e1ef2522c5550e551ce6004801300221ce251cc2db1471290e07d80a89483165432c4a3f8a8e12ac2644a3d8602197251dc85f0caa19442b6857d0c5a1f8a3bbc0090eed28e61a9834d062a226251bc601054e184a51ac7330dcd28ce17a82f70d0128c6492871c93cf188c176896093bb052426449db8a6e16ca4bec9270b79022e04585f892cf188c4b0495d896613fc26c493f8c46212249cc4f109ee08442da48e98cb2236647484169147081c2d948498b2a196a423c171108712a4273483f87b2171207ac0f501fa116a41dc2db0afe19523f1c0090fc520e623e8485120d1a960db84b10d49089e113804b03a91d1e00887468e4b1b343924835806a19da299c5331023000436781ba8fef141430947e9802600443a7477780261dda3f1c01300221d2a3efc1b50ced1f6e11485c48faf08b42e243c589fe12cc26d84d9078a0de23e9c05d04c11f4630185af09e11f36079808701551f261118549120d06fe18582d5054a1f1c1a482431132027c0df47c784960abc1a441bf84e20a5c14d85e50c160b2c0df818c8f731b8c37747ad896a17e23d3c271064224fa3d2c27904ee0e923d1c26b0cf11e8601e80848f3f17ac49c479d88fa1204398867f07f61a0c25688e08f3709e448a40bf84f2100404d80bf01211e4e05a842701551e462fb84108f0b099c14144f589ea179c27c477780221dda3bcc319114500563f180148e9f1f1c3a7474b8fce1d2a3bbc7d710711d263ed87488e8f1f7c3a347438fd21d0a39cc7c90e711c163e887048ee318b44be43d387a625721d5c7d307550d7e018835e8eb700bc46c438387a60e0a1bfc3d306fd0e061e9838087571f341d5401380260eaa004c0090755004600883aa802b210c00a474f8fee00523a5c84700291d2641d80148e8f20fc00a47439092005239cc81100291c1641a8014874b0e9400a435f86be00521b0c36100290e7e1cf801486bb0d7400a436386c6005234bc7050d2d0e763a7839c80b31d3c02c40018e9e000234ac74f0d2919f63c2867c8d831e8436046a98f421aa235ac7a70d691c4e3d389668d331e9434c41ff8e2607fa093c713024d03a638980e88d9b1c4c36646d78e261b5a397c7a30e5d1c7e3d1871e8db31eb436c469d8f5a1a7237dc7ad0df51ade3ad86b680e31d6c03847378eb61d0a391c75b0e451ace3c986b28d431e4c35047358f261e42399c7930ee11c863c987208d731ee435c46a58f721a922f1c79f0bc51cbe3ce85e28db31e6c2f145358eee14d235dc7790a6911263a484488d731d1c22446b78e9611221fdc73907f51ad639b83fa87771ccc1dd46b38e6a0eea1cec72f073907fe36c81fe824f1aec09346a58d6a049a350c6b9024d1a7635b812681d31acc07440718d4a01c202cc6a100b11a6634c80588d031a7402c40018d02000233ec67d00011c0e119870292a70aa44a949b3801226ca4d6c05d13591ca61e7872893370d6c4ee411f86ba047a351c2af0d4525f61ff89e692bb0d7c4be46af84e21aba496c27112b91c9e151892c82f7009c0bd4177804e05da04bc025012d05e6013817887f70d641fd45a1879e16822cfc3cf0b3d168e1e785a2890f0f34243436b86aa0daa1b4c35506d100e601180388077008c01d4037804600da04cc02501310fd615889da87af0f5c39343d587aa266a1bcc35d06f10126015804887a30f441fa43f387a20fca054c02d015102ae01680aa91b3082446c418d805e06322d9c3d70b65062e017818a832300bc0c8440786c2101a1bbc35d06ed0dee1ae837a8b6b0f5c2da44bf86c612fa248c3d50921124e1ea849287070d7c1c1437f86be0dfa2dbc3d70b6d063e017818e87030d7c1c04a05841a2812053c02d014d28be25484e4945b0c5c1a8469f8d3e0162515c03d035128a637d87ad0f751c0638987008df31ee437c40ef80fe03ba35ec4b7026d19c62ef84c8829f00040a786710f4a1af2470c7b911c1289e0df82ca880b026c20280908383070409b4729873a167c39487a70f0128962f88668889b11342258668940f281c33481810be20a62511c2710c6e070c1654a218fd6052c4024a1f877e0f242e84a1d826617e21c3c497070e105a50dc57b1313056426f432f80be01741974703844208d4183c3070e06016234fc7850d3d0b3e2d5898913f10b2616785f10591286613389ae942f0b54188834e942b141c2d585d29427169c2b785d093fb)) (q (ReplayFast.packedGroup 6 0x297e52f827c93db27b44694b95886a203a54dc8cf0c891d0e430801300221d0a079c2d301e62a6a5c9c37d15971cec4608acb08352e462f384d8971f09d43a54b8d830a182c5504b8b861609c414c4a2b82ae28aa1c9c3930845010628d8040902b0dd426e8815096a11b423880089543140c55047278ae2193a024c727030209140248017035525ae2ab8b87124e25aa5c4c30b0c5e2e221bfc03106fd012602f80490e4d0c761388181063a0a625c4c2d704e20594043829a970f05342ab898293eb0b6c4fa4b858b2a23a25c1c4bb02fe13ca482c00f12092e061f1810f09412dfe1f1849e926f12a449b4b7d86ce227a5bdc48112c2176420b4b79853a03e414c4b778b9a174c1e0808107a12dd646184e296e718d41908666828709b42548173036e050c273869d8d3a1db22f1c7370bc514d62c881b90a692d761d18b5c96e3163c55a4b6f84ea02a23b5c76b0b752db6401842d0ffd2dae23c849c91ef11a408688f696d300b4017829c91ef1284131c8f70c8901ee0d5807b04c52d9e0c0832705312d5e2a98a7f16ad2d960d58017036114f629e85f8920b09cc4824b6382ae06ca5a4ca690835021e0438b4896c3056c0d94b5f85fa259a5aec3a908e523d62a988f492f7154c4bd8b56805700ac01781b096b70c2c1a54b59863216b43334b578aa6260a5aaca530d36121432e4b5388621ffa5a8c5950f5223045174b4f8a462d3602381b2969701140d94b4981e602a25a3c4b90b4a13ea5a2c27306bd01ee0d5807b035d2d0e2408aab821a257630b88f988d223e249cc4b302b6054c1af84f6926310943ff408f84e217f425984ff09ee24e427881870c6e14dc2a085f912ba135c169808f003e0d8214bc931052d23a61be84811556175c2ee88e89333217c2b885810fc503ae07589989683217c2be856d0fc509ee009801100120eac13d8a4e967f0c5c1a54b3d8c32153431f4b3b88c211f424d4b3982ce06a259bc3e1092d29962558a6489cb1654272429f855e095c1228a0f00ce027c14f4b31829a282a58ac9df12792bce3018b3088c7118c58a497184fa176c13589710cf218fc231846b15e52cd6230847d092d2cce23d8386931f182c4c74b318b620c64333494585522512597c1ef0942126c03780e70d011b0636086809283180c4a04b2d828a19d2595c27d0bbe132a594c1450cf12c9e27e895083d707ac0f0856f03992c96259857b02b21362591c3170c0e0d341a58a2507ad1b9627e86e4905b2a94416482b8b56180c33280fd0ccd1f2653484168db7093c2e6423d85de0bc434286990db61f2422f846515e21cc411e86190aa218fa3e4c6990db6190432286190c361f2448385650479206e40d8561105525ee3b2897a9643147c48047c98ab21f2233bc16d02d219da58fc73b083927e63a287410dee1ccc14285df09cd13e62fd8505041f16ac16789f909f212ec107818a963b1974488849a963717bc3344a31898e28c41c54b078c3628045838640963309f40b38139035527be30b89ee962f117c58ac61b0c812c4e23285590c892c46320863f0772117c3954b0f85ca04041a44b0d866a0cf454c82ef021e241a585c231021e0cf2584c0fb01552c1e465873c960b120c23d8906960711a44eb4b018452275a57fc601055622f257ec67104f92bee2a98ac4930f0c5c4c285c9130e19ac2f880fb12912be633586330921289607680f114492bde30082ab15eb146430949d793ae1912579c54d0e552bbe2cb85c28a9315245774af184461f244838aef8c3218fa576c5990b26241a47cc8f90c812bae375827c95d323dc3204ae78aa62762572c65912b325644bd4ae386fa0e3a354c6a9012d2b860a5819895bf052c2664add8902120c1844a25944a0a6a553caa708392b6e1f0849e91e7197c4798ab295b31bd437887370f7a2b0a560cac109ad2b4e30f8ad295af0e2c27188c10e3529162a38a4495ab1d64086849e95a7188448348ed8e2223b2568c4b90bf12b3e3108658959b105c565c5dd09c52b2646084e2958f144426b83bd0baa172c10385b6958b052c4c14ac3883217644b04ac1803e0de2556c4a915592afe1be84e2957b17f4286861295771dac2e14ab9917e1e1255bc8fb06752ad623c866495670f842e1491d821a2472558c26711a12abe316846d0ca11dae3b584e2955b1cf43a089250e421ccc265838d032a139a555c4e30ee61dbc39b87bd082e176453e4aa5954a20a23dcc14b02e2099c14087b904f92aa647086e094df0df4537411f8aee193c08f85ed09ad2a9e39b87728eaf1c843ab4aa5886a1fc2551c15502ba0e9a550c4b309ed19ee33d833c953f274452b4a9d88221354329494d8a2a253254dc0c505a52a661788107820e0cda54bc7350e192a5610782110ccd072610481c8944f09dc51341c982620722123c25b048d25561388954952705c44d784e915231ccc3794a8f811202aa4c7c2a5141e0a6414d8189131d2a361fc889e951709cc13a835c951305241148557138529be54485df0bba26bc5378416951305c427387750ee61bdc39b89af0bc2105a47ec8fd0c892a1e32c8a8591e616ea47ac97b11ea16f2541c37d071a0e3c1b283d909ae172c253858f09c52a0646e81470dce1a244d14a7f91721ec431f4a7d8902196253dc63f11ea16ea53cc63f119e09f253bc8cf1275) (q (ReplayFast.packedGroup 6 0x23c44f3882d04e2217c14c809305ca2b0a44ac2a9030a182c28484f70bea0a745bc80b1112931be4368c3f85522af2600cc41180210d4417843510e210d443282ad0c161fdc21a88170876218c425886b090204341198c3e8e532eb439486589803310443c8831110e206443a848118e20434436895d086622144288c01103e0b646374c7190f2221c6208875090220c440c810d10da10cc428895d1802288c637c82d18db0bb445588e513cd300624087e5108a21746354a2394461c3c3ac849b15b611746004a23903e221419b833d05ca08cc5118c07180131ae0868225067a1c1c384870f11e21b8c3ac88dd093e25dc3d183e3146531062158c3895a318ac5684c278976310200bc017003e0e52020c5f5030a01046134c6988e23122633c2db123d3126004801318913196318863300251b0601386c098770f641c54b458552061461d8aa1168a0a72631c2a9030a0a5a50ac3ef142931861a88985091f123c335429f830a0a7a62fc3c107a531762ae804f03a9316e0c2829f0361316608a8111015e019c0c4829698af2e3c3a58187053105761ba815d09b9315608a811100cd314e159890098a310ac3ff4a7f8aa629fa36dc5090db5313e2bc856b07a531360ad81530e95253e0ac894e989716142b983d2989300443a74c4785de088c19a47878f2e1c445fc40018b4600043c34c458c52199a44ac247112928ae2d88c34911328ac12688890e95020e04185cc988718cc60e4c41830e13da4a9cb69133a254a3d6c7ad183930fe56d88fb91f60cf261ec233156530ee01f82a9030a0a5c14e8c2d01de02d2020c503008130e6213886c986f10d44314c3589f600c42794c338b5e12e427d4c318aea0f4a591c629164530be2b884dc985b17d40c284f716ca2d12615c6310f5930a628184b3132617e4613c185168a2a82612c18100cd308e3198c21983a136a5a2c27516891d26004801100261d2260fc00902bd30761ba837107560044009835c983711c42c0894298330dc42c284de982f19441e4846d07a5257e138895e934f269c13e4b8f84e62e3a591cb231269304e0168c12982b0c5c334842105360a5c1398a950319304e017829698230b943344c0b88ba302a607c4b302b2136a459c48b11653036094818a981715144a142cf8b5613ca097c40f09be135c09785f5096a00441d58009149d0a2e16785ab051613d2495c45d09391ff63fe892a81d71ff407548158ffa205214fc7fd053d09ee3fe827a930f1ff44c3411f8ffa047a4c7c7fd131d091e3fe824694731ff451c40098ffa0022008c7fd002122663fe889880271ff400941bf8ffa06fa507c7fd141d03be3fe80ee933b1ff44ce49638ffa258a4abc7fd12ad254e3fe8952930b1ff44c2430d8ffa0c323bcc7fd0ef1019e3fe8066981312cc2bd896c935724e44d5401980320dea603c46d08e20f4a602c07d010606c2229c4530bf1111e223827c8adf12e431b856e980718ac31683d28763126c1d8849e9803221440f88810c5e15fc3294bed85da0cda42fc27105391ff63fe885e95b3120456c433b97da0cea5ffc2d90c9d2ff616c865097f70d945cc410f821e08dc19e4a5187ca29425fcc10d06792fde1be841697eb232c4f84bf38e562fc65be88578f4609f22acc55908d6191231fc55b0c7d1b06360817a826304c40c547fd90ae1ff25f7c0cf0c852fb654b85c290af10d442b4beb813a0a724dec60d13792fa617388aa97bb2f743bf4be7919627ba5dbc26d176d2f960a3819897c718bc16b864e961f12044b08b0f09352f860a5819a97bf0c5c3354bdd8e6205143414bdb8e26086c115869a97b312a4134814d17af22ec2644bd5829a260a5e9c225028e07425e8c2ab03552f3e3758a08979b1bac5584bcb93be18fa5e4c269178f052c45d8ac4978b099c5e1cb871783053445d497d8aae25f45c34bbf884a10c41bf49a78dce228445c87af134d27fe01c89ff0d1d280e0bf8a0291eb165447a472d82aa16143964bbd8c2e25825ddc55309992ee6215843b06fd0f2632783c90ca1279601a89e4976f0bf41404bb58cea1afc0bd4bb38be22d625d8c3750f210f062e983c10b992ebe2b68654975b19740fe8658975701643c34ba9856209641a94ba78ad613620f0c1bd03c12e962b6864e9747157c232864496fb04f433c4af38c0613d427885ed097624d4579818a96cf0a9414d4b3385ca0b9c33486351059280e13b84bb02a2280a2b7c1c30ade16942a14b2f93a22b1e236864c879b28f41e649878c0e261a512c579158d1e763038a24879b0f343ce4af1846e2bc2592c3f916650f2e1e58b2e9503099c5404b0586aa2df256ec3cd15b92bb61e78aec951b0f345824677804e19da41cc3cd107126ce27e8b248e2b0d5438a420f8c06083a1acc3591519010602089b29273140c49c4905801a2412024c2a300912bbe1108aee944b0ca451242cf8c060b3a352c26f0d4928ae1268a2a969f181c5b34b2785562af24e3c2b5169d218625989c690b715dc59348598aea216a3f1c57110b11f4625c87d087a7217c3f1403180620f4a1c1c03107050e0601883808e8721840048742974304c40c64b9d8bf62e744384b9f84660662392c9a30e4a0e3a5cec5fb17292e6e2ba864e97330df45cbc3e1071529a60cc86c70dc609f24fcc28513f21bcc20d873314d1) (ReplayFast.packedGroup 6 0xa640b38ae10d8e1b24371870b0d5931ce216880305e6109421888010ff212045374c71970a200262dc425086231664008b850ff1315e25484cb0eca1902622c029004e139a60ac0090026293a5a2c0db1496176c141494f8a06253a4d8c1850c160aa42f685f1136230d2532c60b14c9254e3058b448a6b152c29a48978c0e254a143c287112d2e7e3038c14960f117c5834b6996d22e7a532c2a318b5231617e88c486b70d6c5324c3f8c16315a614c60b185130ce1528c58968b140c5a245358c4a14d2083c00d020d254e1548952853f182c14f4c2d8bd630b24e1c14b13852cb616c8b2c985f18a432840418bd60102607c503181d302627e8c088e5b12dc3964c278bf631124afc60712bd30963018c32878f182c613401d878e0072098c2090261253e259894e805b00b4052806697cf08dc084c10906792f6e30582988c1b18344d845398afe2fb225fc539097d23ae38886eb066a0cdc11b822311d528961d18a2497af0d541ad84c6969714841238b4b00cd2f4622780c693bb12a44ee49cb8c16272a5cfcb79048e06a25c8c58f0b9d0de652b837910b52cb62ba81c303c52c7e286818517a1215e25a84d88cbb161c32946218c4211f432e4097812e215c4434ab795322f6c5864857886a215a4adca99012a120c58f8706927b05c45cf4677806a19da17ac7110dd60cf45f882f490af21c404bc857086a025a475c1030fad025e04b887890af025c43247ab896a30ba30fc8db119e24f204bc61f086a20c430f8435012e099c179861f084e10cc3d5885d108a30dc42883b185e60ec23ebc69b0d022cb442b4097812e209a30fc95b10da20bc1798855106e1f54215843b10c6212c1d8c48111d6025408688ab13da1c1c38788f10eb2258432f8b7f0c3e07ec1d841798aae0f843eb4123824605e24f3c22d156e27123dbc8b70f6e279a4bec59512f92dee0ac8b9083c309040f04b3b8f821efc59bc7370e661f2258ec2790bf11f261be87c895b3120459b4aab86ca15142664aa788da3072475cad90f0923163118bb711d619723ecc2791189001e1bf80068f571eac3ec4a2f82e228ba535c171176d298e0b88936939f08cc55b8ada823f144408f4287804a009c143495b812e209200ec01d06f51fde2fe87f6800f17f427f80068f57009456c87aa878b13dc278812914e5001e2598a7509ee001c09483c4928b29ac546432d8a3e0cb242fc1850c16140c49c8944865b091c0d8402f805a00bc03080631826217c1964705970a1c124a6c26912b524b62ed85d717ad247e25a854281a3034456d48e5926e0df455347878f0e30f244acb8510c51ef616c862f123d106607184188e7f27bc3da87110dd61ab65f88a6318020cdc61f833c87630ec444689068d532f9c3dd469f84d60ed438a42f7829622da17ac2310d01025e04b8c71012e221a102c12309cd041e0a881a9048209340334097812e10d44328097086a239444a88690c020aa40834177970a21aa083c435087610ac61b884b170a22f443540e9830206a204bc09710f102f633a86bf02ed025e418889510ba21143f2887f10da246c2138851186e025c049837d0902107439f87bd0179025e4368427186e120404b8aab1109025e4368427186e225443f891b10a21f94422885d11ca09fc04b80e91059025e086848106fa188c17689e704d22c743e187c10f7e119c23087110e021cdc3ac873306720b0420e841716fe02e42ee809681d30434240837d04e2041c3e087bf0e461cdc3ac87331402105c5bf849b0762177422e837d108a2174154819311d2166c0744097812e1a9c35587130d3e166c0f684ea820f0aa44968271170a2204240837d0fce1f94422885d032609fc05e810705ca0bdc17a8205052e0a6c0b385e7012e1aac34f806916fe019c3a880bf11821d2c421887d02b62532083c10d09020df4422885d0cba2dec2eb861f0c421d0439d87210e661d445bf849b07621174074c6730d1e139c0b3829d0bd200dc4e740bd821a12041be841d0e8a1cec3a88b3b16fe126c1d880bd05ee309205ec65d0cbe187c2ce8907019e03a2026c10d09020df402687c30f821c4439b8759066e041c20e8b7f0d510136086848106fa31cc20e8a01082e2dec2ec82f705ea29f404b859b0d4e1aac35687130d3e02f4233804d07620354346875c98e7043424087450e761c443a88337020e2cec5bf83b1184b0bd44838ad30b3629f25a1cc13184a0a5a472c8e510622aa621a882e91cb239443c843510c9256e55488b691cb23944ad8c73085610d461b8b4310dd31ce4368885084e2d0c43a48e591ca256a638c43510e123964728bff9032288e21a881691cb225448d810d144610ac21a8c3710d221543ea883710962e144358c71103a15fc4728bed8c5e2ffa511c10d1236217442287e510da21442138875090231c451188e5905a279c4728bec98e312046354a238c76207c16c8a22986f30dc43a4ba184e20b2c14c8a3384122e82354c6a9146523e608688f898df196c32f8617090221da5bfc10b16fd30fe1188a329803040c0848680820f0bdc08343c3844a2fe21bcc3c306f12b0e236847108122b442fc83ab0012004c008836286f3216c2bb8379003e218244ac60b180206141548c3f0fce21e4418888718de109c219887506fe214424088951102043456d87510e76)))) (q (q (ReplayFast.packedGroup 6 0x1ee443443f584ce0acc21d884b0856218c1bb88690bfa184a1bbc37d108d058621588630c02205c159884b07ea1fdc21c886910ca0df424083770b1e058441d82db04a61aa4224c11506a50586434859b10ca1204254881702961f5441b8855103a058432a82d71052188c13487790c9a18b43158777075a112413781b702d61a8437f4449913e0d6423080bb0e5e11223bcc545178d195632a865086ef12a45ba89fb0a8a188c5f1882882c313040b08865109621a41be88170faa21542c7859b0d52016c08a825d06a60d4450f864b0c920ddc2e8847300fa01dc22080b50042024c148809d149e32340908b0515591aa6354877904920c4c2e8864b06951de648b809f062a31ec5b346a9877e0f421fac86f0856218c1fa843910c9163621a886a88b71204197c6f3166e1bd2015c32f086a00aa1fac6a9177900ae159886b0876096428f8439109600ac21589a71772218c1fa83c10ba617341e8854500be30140218167121606cc09c81dd08b6219c2c684eb10d217f44c844eb926e230c4c1445b91fe2bdc0c843f588722194215858f08b60acc28f825900560fd42fd8b590b5631543bc835088b721bc43886a918dd0cbe159843b157a10d422d886b109621a413f8b21117a096428f843910e217fc015886510c612041be89a705ae20a4311832f04da163c33087c30f821efc37587370e66105c2ee8b1909d50cbe1e08b770ba60d4419783d093f7292433049a786960d4c62a821316ed248616d892081330a1414080e3013114f6318853d0ccd04262a484630ab2241c57881088bef100c13e43b782c204a461a41958ac607541db84cc8247065409145df934e24b42ef8bca87ef17dc1fb89fb0539326601a823503391b7e31186de992f0df44fc420b8416150a64ac5ab16e504be2fd8511025d102e259840b0bf12d7620f837e886f10c421b8b5c95532aa43f9483586fa05c4133827d0dc21b9c37688c10d1226bc27389a3060a0c0c258883496eb12a45ba8ac491af12dc46b48cf919e236a58ac6371629324e2ad86448c7b18642a6863c99230fbc2e94c8f839604da646c4810839322e634865097fb18bc5fe4bdb84e22f6a60ac607182929a60a3826702e229a2634c46d18d132264988800958716445614c8788c60cd419b810315e1321613488da931314644c44c7d858e082c0e3465b85fe0afc0fb865a859f180c1674ad387420ea42c4465f8c5e194232cc22918f907be32c865f03de2b4a083c17d020d28ae0c18a2a94bb0b9c52e4c43882230ac62185f890371904322861d103531e607680a897571d94266412d825204b414c40e581ca1e1204bc11718aa025a1e7c3cf175616823d3c6070c6a31e43d3485985b22fb4328846d10b12b363a287751599215e2b98856990717c43374c5b88d22712618c55310cd308e2c38c30982f2e6c60b48cd85ce27c446688aa90f7307462d412f983618a432b857710f62cbc0974ba582a606aa588cba5182d2ae62f68c2286af0d5c1aa8b971065186e395861b16212a5e0a688b490f718a452b48218ac22f523f1cab9066d1d1e3038181064e0a8201ec03d02ae0082211ca97066903be1be8ac880f303bc03c81b08727108c1c983808807099c1348820814f100c24580a6872b1f8c3a3856d10f501160228394990312343344a918a3a2402423c9af1522211a60ac3210531251e4a3858112a115062a0820d0b650eae1d58c1498ff171c3264c158022305263ec149033104ee09d816b0d492dbe02f82ab169e2dbc5a14c7b852e09cc0c64c4b9896207a486c455121931e65028666839315040e44c7786b6132a137c26f036e25e2560cac109b131d633c87a3028209f2639c17d0e9531b630b89d492ef188c05c848512ee0b02635c5110bfa216c4c8840f183a18b452b46558c5618b432a857d0eed159613c835e88b7209457f886a814f108c053845a8aa315942a887308f6f05343db4c5b8af2135a5d3c5fd09fe12cc27883c514ea136426d890304ee2e9a5f9c6390bf12e9e29b85f9162b18e460e4ac3895e138a1c7c4810f9100a60148023071d273e112867a91e7127c3ab838e8f6f158458a473f896a2e9a356c1670dda234a1e3c23102110ec62138874856f00bc40586570662025c21782b685e712cc27e886109ae0f1c176c01f06b90ade017886c811f08940a381990d8a1b1c46086e309ce177c13e40878dc62fca017c3310cae00bc026c439012d00be01787eb0ffe1fec3fa87c5085a1094218880310021fe402683b10fdd013621688030c020aac45e880918b62af4403402f83261ffc198842d084a10c440188010ff2021c01782b70e7e2034636827f09021fec3fa87c50fe209c4317804d100e2b0c32882d918d61fb2017c7ff010e1ab439f802f1019021e30085fd0fde31cc403402f83261094218837f005e021c4d08808810f10b440184251002120421887f906fe08cc62d88f3100e163c25984ff09e100be32b833105ca0bb417987f10fde09c43178601005e0a6414d808705a628cc3fb808e8d5b1ffc21887f9084a2004216880303261fec3fa87c514421edc35688090fee201c639804c8e7f1ffc21688030ff61fd43e2873e8d5b064c51087ff084a20042168803100a1edc3f8848108621fe462d88070bfa1ab408689ce8d5b08cc3fd87f50f8a0b9417987ef04e2) (q (ReplayFast.packedGroup 6 0x2d325f5c27517d507a60e1857303d12e2e3058b8a8a37063414c436f8a360dba101c203181930d608a898e808f143c0238a38986709c460a42cf89fa12cc1674b1b896617e21c9cb1b072528ee08884848dff16ac332430b8a1230cc37f41658fce320403340eb854618bc16b8a3b061605941a6824501d526ae10b835090f318ac25c85a50a85200e3058185179a10044d5416184de058219bc4bb0c1609cc2fc42eb900621e2081c2eb02060cda619c25912c6010c15781b1052a229a618c2d715592f964b1835094930c5c5244bdb854a28b25e5c57112852ee61148be496c3027c14b49cb8552272a432c09f00cd200e401886489f32ee427c493d828e2824358893c96930ac455e4803886a200a579c2b115e90dde37582f517e2300217fc62305fe16741bb49778e7623045a447c7869a080c076807f00cd19b657986550222226212bc2570cd914ae219852a8c130ff430485f8861b2a2c336830d0f8d000e00189769697000c5b046af80061aba57cc00315f12bce0018af2955b000c5564a498006292204bc003012d0bb600182ec8cab000c32a4079800601e2591c00316950bce00182f2865b000c1964aa380062c8a14fc003053d2a2e0018c5494cb000c6304a4b80062f2a51cc00314c9254e00189528ffb000c3fe40eb800603aa4c3c003130d283e0018a8a933b000c551498f8006263a123c003048d26160018a388f4b000c3d24899800622621aec00306b90d8e0018362874b000c1d243a780060e9a1b0c00306c10e7e001839e837f000c0df49638006283a4abc0031339245e00189628fcf000c4ab43d780060f5a242c00313090f5600183d4861b000c18640678006019a031c4b309fe136a030c17f09e9016e618886a808b1214525849a801b14841f78044801716b418c866a8007002c001800d0e9e1f9c031806100b610d448b48a3845229a2270c4e1114515062708540900f2f6c4034c2d992a201a515ca2b100d0ede1db8806908f211c403440b8816201a37fc6ff100d0fd61fa8806859f0b3c40349db89c2276a1c9c4e10725251e4a38806974f2e9c4034c2998d6201a4c8c991100d0bce179880697072e0c40349b19362201a25fc4e1097d272e4e58806971b2e34403494f929e201a58fcb1f100d0de61bc8806974313845d0485f90be201a1e2c3c5100d001e00388068fef1fdc4034ad195a2201a14fc29f100d23be4778806808301044034c25985a201a50aca15100d1b6e36d88069827318c4034b9f89c22e7a607cc3f100d30266128806979b30a44034bcb9866201a145c28b100d2ece607880694cb2994403495392a6201a5d2cc35100d28ce2708a32935726ac4034b9b9812201a2b7c56f100d280e501880695432a844034b47968e201a49cc939100d2c9e5938806936726cc403420f841e201a4a8c951100d2186430880692832504403485b90b6201a55ecabd100d20ae415880689f313e44034a2589c22892372c6e5100d29d653a8806931f263c4034a6194c2201a3e8c7d1100d26364c68806932b265440341898312201a0c1c183100d05fe0bf8806830f061c40344ef89de201a2d8c5b1100d16be2d788068b4b169440344bb8976201a0c2c185100d149e270852689ff13fc40346038c06201a304c609100d17f62fe88068a13142440345038a06201a286c50d100d143e28788068a531384294460b8c16201a285c50b100d140628088068a0f141c403475b89c21d6a0c6c4e1031916ce27085b2832313840c844fb89f6201a27ac4f5100d13ce279880689ef13dc40344f189e2201a2d5c5ab100d13b62768806897312e440344b38966201a1c1c4e1070516de27085b6831f13840c7452589c214921c0c4e1070113f627e88068a0b1414403452b89c214aa47fc8ff100d298e5318bcd0ee92dde15888bc96df004c0e64b61855e0b5c32a834d04ae0c32343c5610d0d021e23185490ab2021a5adc6350cce19a45ad8a0505960b2413c890c96b7003c13b890d05992cde0a685610bbd19c637589250ce118fe30e863e956b181c31483170cd111d624a84748d5f0b6c31781bf0d5e3152338c8db029a155c33843e58b1e2ad424b423587ca08d42e249b58f661d9c4da4b1985b62e6a588c06516dd2bb615a8af491f723ec4e241ef87c22cd456c848108ce127c5bf810515da07bc2e14b01821a316a57ccc55015e24ca57bc23317f12bce1a9834d04a20c32560c55b16011a1e4f0868711b92ab61578654949f027c05a4a49854609645168607133e31545d9889694770b5c5ad49fb8a2228da4dcc03f16c121fe0be8ba4900f201c43f45138a2625b2484c6231211269e302866692ef0d4c1a683150ff92366180897690d32e743344807900e10d443448c3924a232c4da4847896626e23efcaa910611de6134862311c11bfe2848c2d13951aa62348c928d4328ec588862b180d19561a9834b022a0c321bbc9fb0cc2177446c41618c460b044bc80b90fbd00ae159802b0b1a10d440b843b1096058443388ff0a22268451b8869087224042f38b9d0bfe20944328a2510c605c42408ac1167615dc5de886e82c30acc0b08871173a0ddc18b842b182610e451b8987145a044462a8b590b5a2be21fac5050b562bca1bbc43b1096205c41282670856218c1bf837709f221a20b0c8170876058441283f50a0a) (ReplayFast.packedGroup 6 0x2f922f4c29101690fde1da83b30715044e08b811300cd01062f482a9008205f41be83f686c310041b04789839e0b72342caab0c99086e115821b0d01092612482af0a12060c0d54637855e09641a44245848a2a2a1b7c15b06dd11be2958a5688530b5c3ff880917c6197c2b68c6887db06e40da8906846300d411889ea8547177c2a686e3119609f43d1861a84c70a8c0c28b8a80f711a413188de8083182c0c28bcd0c6e140c401804116f21004103824718c224e403d428588de193208dca9916161a0410f82ef0669036641280d910de274451785310235036643880d90a9a20a431a811b829620940b8826710e21f545178ab10f72163c37086e705ca07f44d386ed0d1216844318285134a2f843c4809500da1a1206cc37710d621c4436861d04d212a40a587d5106e046c4178bc9116e15142af854d129a1b8445086f911821c2c3d78953042e08c410f83ed1276036422f890687db1f541f6884b0852218c49b816b06b10fb628e83ec92a712a40a588b70dce1a2430e894d179215342af87d5033205ac1ac8c5110c5217e4a9809d10bd2a1626b83bd0b9524fe2ca8a85127d2ebe4d38490975302ec44f4b1186fe13c2532c51104a925ce5888a56823311cc5d7402b981e00aa04bc05f07a100ae3fb811b10e216e43ff802b05ca25cc40b8097104a099c17e88290cda20740a38a6506960d4416b8119088e21ba532c7ff0b7200ac08d8871012e209417e88290cda20744b98817042e29a204bc7ff12e616e401582e50c02025c2428249013e2d9c50fc29704e6063204bc7ff12e6205c4fd8867029610ac43186010876212c2dc802b05ca046c43883510202046404b8a8b0902257443780af16ce0a5c2f88167042213ac2a285d10c9a287c1e849738b7200ac172843b04b2147c4cf86a306a210e403380b312e60f041e885d282371ffc08d8c52935b0b944cf411b981e1444433851f102e046c40e81490a3a212c28285b9135a1ffc545802b05ca0d442e4898714ca309c412886310de05c42b084ea96b3261c51649ad8bf626b4032800b16b218cc628849082371444433851f102e14142fd89ad04a6308402f806500162d645d4811b0c6610ac2484c2197522a2c3ff4ba990d20d4441282e50f7126b6436898b88721ffa223c469088d23be12582b10ba60f041e88081135a0b545d446378c1623ba2cfc7830b3d15be25985a50e7e262c2b586370a8615bc0af812b05d9307e39f8c208dff180c37f4b9386d22bae38b872a939305bc54648b18cf21a02003c43b0856001a295c5e5116214ac58882b713922bcc41746cb86fa17942f888c117261b2c27449c99622272457584fe939314ac58888b1056e20bc4e48c0f85661ffa3fdc7f90f8a1fd43f788351001186e3fd861a97bb1fec5ee40878ff6021a0b0c7fb02c107be3fd81ee906b1fec41a46c18ff61b02522c7fb148904263fd810898031fec64345518ff6154244fc7fb113d2ede3fd8c7691d71fec47546778ff619da3ebc7fb0fad226e3fd889a956f1fec55b42f58ff60bd21adc7fb06b52d6e3fd8c0084731fec11c4b058ff62c124b8c7fb12e12d563fd8b5495e31fec5784b0d8ff62c3211ec7fb04790d663fd8358860f1fec1834a6d8ff629b2529c7fb14a5241e3fd89068eff1fec3bf439d8ff60e72339c7fb0ce519fe3fd867e8e271fec38947318ff61cc2342c7fb0d091a6e3fd869a80b31fec02c46998ff61a62395c7fb0e551a063fd86808e071fec381499b8ff6266a184c7fb06110a1e3fd8286962314ac4364129825206320afc005001e057a477c18511dd1f4e5b3809d181d191e5db87f08b0301943e9452b8a5618ac3168c1d0bde17b42c0864709ad160628c8b108a5718ac3168c1d0b0214ac5884b458dc223c45af452b8a3214ac27f4b118c5618b460e85ef180e1042323c64708212bae29587ff10da22c42888517085621ac4258863170a10e2295c8b10c5a18ac60e85810a56144428b843510121fe42128c71085914ae29586a10c5618b460e85ef0c921042295c80b0c5618b460e852b0b0318b431585ed09ae136c2c0858308b3004c60f445388a2114a22bc45708b217e2556c48b100125b62cb821d0b85140628084b312d90fb61f685d4946b13fc3094687828e1a1a4dac5531369196e311865a81bb03745a240bd804e02f243dc3a110f50a2e097828a815b0abc056430b855e0c2a50dc31116b51e9e19087a6864f0c9c5884869854e28b212bc11504ad125632b886880070a8c001409780be025a249c515143510f624a843c8237125408d4473892a11ca21fc495087d0f4624a83d087e712541f9411d892a0472248c49509210bae24a8492822f045c175411382260baa08cc11905d5128e25182ea894b129417543e987d20baa1f8c3f105d50fb61f682ea89131224175446f88de0baa21cc43905d510a621482ea90bb0b5c12c8aac90ab0564423442f885e0baa3fdc85d0ff610d442a4a2f956228d4517442d885a0baa358c6b117712a7e15b880e939f0f6c23284a08e87051c4e7428b953e1444238846d081e262c3a1420f8516083a336c2d50cd92936575877486ef154c0a585de810f021c3848a4d02060ddc3da8108810f232c0434c61849a090403340ad95160604056893282cb18cc0b24c5b8552315604e895e987f010c44b4b4d8a42))) (q (ReplayFast.packedGroup 6 0x13aa018c275189a21f45c7803f04e60bb40018831055224ec01882e5051e0a4403f80b510a201d4287807880632e3c01f800310620aa40188c1300ea02d2018c0031062155c11682b7110e0fa4209829310da10cc3c8885106fe117401883e11812275c603888481d300f440f8819000620c401082b7110e181c154889700ba010c074809d05360b9408b887d05ba090411682b7110e043419c870911961aa44368885080224543148bd11539045e00780050982058a074c819000620c401e881f0042313443e80311276272c17280031062011c03fc22d02f223b43cb4075822e0c7c0234031808e0c7c49d4021807a2064010803080832e3c0018831056e221c1548c5518e63052018c00310620adc4438b8f0552181c436807517d61d2c219800310620adc44382a9169e30cc1f48413112e010c0d7803100fe16e44288525008210ba03fc4bb1812323a020c3e9112e010c1548c330352181c42f84b70d7a0df44e68631185614ec02084dd0e820d943908b9680eb21b40018831056e221c5c788970086017440f8607055205f40c2874b013a316c21984010536245405a885105ba0b94063844f085e040403f89e70c660c7c0d9846910fa221462184cf0ca500862dc8819000620c415b8887055200fc48c8021112e255c083886d00ea06041004075807e0aa40d782970a4a027c0ad842e804320641f48413007a24641bf8851007e207c15480e9030a2e340d4887d00ea155c01f8003106221b4010842f06ca0534494817881d3206401e891910a2207c49d83e1000620c41f4837d00ba01a401f822d056e221c15487e5108a21b418f887d02b60c540b38073016a024c08689770e0e1d443c58339093e223c446847712da039c2a58906807b206425284d50e96246401e4053849e2d3201ec1cb10fa21b401f800310620aa40ab80e9007a0adc443831500a60b7a0e5c851000620c415b88870c0e0aa41f4886d039609c44af8635182a0c840498167030a239423c86688397130442882a9007e055c074803d094a000c41882b7110e0fa41d381cb042e093c1ea824d1102101c08383e10b1e0df42548aba83970aa401f815701d206a40e581850a4a07ac16fc79d00cd07ae0408053004207ac1b982df0afe284c0f28b2f16dd135640c803d094a000c41882b7110e181c15483e9000a09d404e8c5b17d61d1c44b8949105a059c0c28043049a045c039891910a221b42008915018e0e841d48633039a135443e837b126e265c3b68bf5110913560ac81b3121e079201ec4a5000620c415b8887055200f413a809d114a225a252c00310620adc44382a904e630fc252403d92361d2c01f82a909aa22240b3818510a213541f4837d055200fc05a8093007a25dc38d44d5855200fc0ab80e9149e019a252c00f04e605f44448896820f061430583e908260aa444b89570bea0a5c5158864807b0aa402e8107049a02743a58053007a02141b28c3a82b70fa420982a9007e0dd40ad8315035201d40338897040e1e440a884078c0e255c6418896862b0dd40ad8020858702ec05c8906801b003459183ef048e0c5215ec2bd0bb60b0a1f4cc41186d0ede0d781a90c0e096c5b485c912ae17c43334341839e058a196c4a90aa6187453f84c6863f05e44938b86862b13542ea4241822e02d2074c24101d1080603382930f3a02d20e5c03f16c50696154827302fa054c35e887f0402091c127809f052e0c7c39f81ca82ef0c545b040a186ce158c518400380060284090c43b118d02b621988508143000c023c91910a1000e1548003014224cc0bb8a8b0169000e001804704fe064c0d28093013a027c3fe8af9015a211443a837d189a21f4254886d085e0cb43a5812117b6221c2408c8d11ca1d0439984e30b3a02f2196c0ad034a02740018c4d10fa21d404f87fd070a04e402382a902ae207c196888714922204292855716ca059c275432d815a000c0ab881f008e06940498875013a313443e886d085e0df43f2884515f2027c3fe82a9170a323444087450e7a1c044928821110a21741a8882d05ca258c134806902c102b615481a5013e2be4058832d008e1ff44348439086a02b461b432d8ffa0cb414a8350834b24cc54582a9016a05de00182a90342010c4b18296815b05dc4384003855202b41a080b5000602b41548043034a2f921a0c00303020eda001c0ad00060aa440187fd06822d821dbc09f052a267c03340ad848a02b21d3c43912750c2e465829f90d6219c437855304c711a432241a78aa619120a8c44b0921011e1548185053e011c0d4804312c602c46094047853e0aa40238043034e30944c74047929a045402f885f053e0c2c0c2860b055217a44e5860d053a0c5c04e804702a212ec1db85b5075214dc29f83a707d2098c170800287d3182c56884090c990e9e2038336808f061415485e90c1a272c18b860b053a02744a6811500be28e42868139053e0c2c02382ed074e006c0ab87a107d216d41d183f312750fa651c850d10be0a7c18581850c16011c4d88ba5094e12e41f4858907e610bc252864d1472143442f893910ce21bc2a984c90ec61ebc636888687d317cc1df83e9082210f21d3c3a706c616d45d245e9929a045415485e9105125364b18828927710bc4364939853e0c2c4404829853e0aa457c835090070aa40d480ad0086) (q (ReplayFast.packedGroup 6 0x9540b7855f07b623da12ac469021a126a0cbc23307c2154c4eb416f895211a408685b90f8a1fd4241837d032e139c154816f167a0bd43da419788f21f143fa87750eda1c44465863d0c822a3430a880b043e17ec6088338825f1fcc234810d056e203c3e287f50ffe095440484310a2210943fc880106fe1b941be812f0fd6065c4e784a111be2e041ec86bd067a1c2438588cb0c8a15142e5858f0ede13a420384e28d7b085c11286118baa15ee2bd8046832f0df43a8875d0ea61d54460871111961c7c19e8645042e15142e68a830b1e065c274412f856e203c218842506fe1b9440087f9173a2684234810d15fe1fbc466882d0c6a04bc3348479093723e424d85d90ea21cec5fb425584aa0a1e21887f884ab1fcc12a87eb050e08b40238469021a0f8421284a111ee20043aa85450e3e26245fd8854850f11a4086833d0e121c3c3ff88cb0eb219143548545008e26241b68b010ff1095623487f3021a08cc3ff84310d7904be30882e504ce04bc3f982b1067e1f9c3f58a190dde1b8c13e88dd02720954023412f84ce0b943fa87ff025e10c4216880d0ff22334455837d105a1c1c4ad89170dda01a414346bd91f61fe235dc40f09ad0af617c86ed0df2234c0f982bc8d3f08b45fc41f18b8a07c42dd469788e2250a331c51516f50e2e1b5838a86f3216c4b98aa706f1187e015886a8c1b111c40642d585ca0bf41a582d51059111e13384468be7156c53c415582aa011a2f4c013001200441af403d8ab600f22e4ca77116d16f648e88b486c712ec1b145a18e220f0a29fc4a9148e29020acc159008d14ee2e983c10a69143e15887ff084a200424084310ff2147c51b87ef16ee179c3fb82590c2e195c133850f100a289429a85d50ba615142c78ae48a6b0f44602805f00fa149648581908a1f147c32b861f11d2011c2c788ee89d712bc29a441989061062272c26d05fa25e226ac4b102d61392268c10106a20b944b043798a560de2267c985008d12965748496800f2bb447f82ad000d1256314878b092a302c23b449587c21d443c5849716e230f205ec6ed118213a4273858f14aa224a054c5fb054e0c5c05e866308fa12441d485b3152a24bc14c8089015111f618b806501f6111650f8964884718d41888666883b154c23b4407895e2722129c253008d0f5623889f6876f0b5402343b392861514211847680a3014434b8730874f2fb40234201988e0804383438388d2043447e4209940a071c10484f286e70b6c5e1804686df15142ab864f063f0b6c023431586aa2bac1b542ed8e760fe4470844517ed0ba633c80950d010b7e23e8ace855312a4622884309c607ec41c85a1079e1e0423f8712834b169c0d28a6685272ebc33542918c460b041378ba8851f297c3538098850729b4469408381060f4213bc22f12fd096e3158726848b10ac44a4241801a209a107c245169503de22a80f70921080646086ed112205d4177889283d70bc414141cb8dd61c444758be7188e0bc43eb41af896e09dc2fc41a58cce03f424841278b7a049c2dd41a38a5619420c0c52b163505f63e3834a81db03b40334163876a0ecc1c8415b8a5a2c42093c06f0471046e465855908c62fc42a4872a822f11c4326411384fa2cac34f8afc820f0ba43eb40e982e227a2063c7f70a0a2efc1074047808e207205ec317092a19ac2f886310b66084414c407f8e762304500899b09cd011e3f68435103d01065be811a807b2a6c45a40318b3606e435d870112f1008618b89350cd618cc248401796a231b2006c80b1032005c440800d030a1424018400d808e206401e80171276220401083e908260e0c006887d103e20b43f2884506fa01040b389370ee61cdc5008079926e1db44928775095205341348bd50ac6153c398868300eb06dc0934041870a206401e80171276220401083e908260e0c006887d103e000c41882b7110e181c1548beb008209cc5c7803f076e0bb421e879105ba1174350888510421d9440d404190320aa40018831056e221c30383e908260e0c01e801712762204010800d10fa207c41687e5112e0a7414c80690086024c1728b69027221b40208561110a22b4350404184d20df42758bd50ebe1be439d8acb083610740fd85d9090628441e74031800620c415b88870552235444b8957171e0a5c5b2809f048d0036154804103020034018811300ea2e3c149803f016901d60208181022614540018831056e221c15488970086096c1f889b90baa02142bc8056801b01040c08515000620c415b8887055201d444b805d001901d62fa836f171d010628a81a5000620c415b88870c0e0aa45f58c4d0e9600fc1db40318a2a000c41882b7110e181c1f484130552010444b803100ba010c12d82950366313421e8915016a031c040845709a21752020c3e9082617d45c78993087900c628a800310620adc44386070552225c14d804304b6027462681b28043000c41882b7110e0aa41388c55182a05f444383210c6a181c334890d0f4d005e01e881f1032000c41882b7110e0fa420982a9045a008409c803104e2315460a8041189a059c0c281a310fa0e0c5c385570ec613ac3c78851107e005a018c021027200f440f8819000620c411682b7110e0fa413f8845105a03a413a8c4d10fa155c0188107170e1da436b81d1036a06dc48c8851017a) (ReplayFast.packedGroup 6 0x19b636d80468bcb073c63e45e391ae011a0e0c1c1008d166649080468b1b305c02341e183c2011a2c5cc23008d162642c80468b0f215c02344938926011a0e4c1cf039116163de80468b07253c023457f965a011a2bacc19008d15ce4d980468ad3289c023453d8e5a011a28fc9f5008d145e4ce80468a17226402341bf837e011a262ca17008d12fe4dd8046897b073c49141d783ae011a121c243008d015e0e780568387070c023449b839e162a24ac575008d114e2b980468837073c2c4424b8496011a12fc1cf04bd09860e78260838f073c0e341e583ca011a0f3c1e7008d105e2c28046880f161c02341e383c6011a170c1cf05c10f962bf80468767160c02341dd83ba011a16cc2d9008d055e0ab804683b30764023424d849a011a127c24f008d0946128804685c7073c1714335866a22021b9c66d008d02ce059835086df084c2d941c1897a070219ac58d10110c9e3a2841a863b02f437042dd8a56319a0dec1bd008d083e1078c3085b7051440842ab83f607f446940e581ce0392147c6730ef615a211fc267051d065616d81070d62011a083c2db11ba011a02cc059047d03ae2f280ea81df059c27a40eb9016041c40487ff0a56201407580470aae1af4314880f00f21fbc31787f105fa1fa41d686150f8a1fd407787eb029210c43fc842510021204155410781d6011c31787f100f21fbc314880f05fa14ac40285ed0ffe05344058b7708621fac21287fb14120dfc28286e10d5a13da077c2b11692184c49f852307c21fe2075c7e90b0e18ac28f89ba80f3202c07587eb00f203bc1538a370fee28d42858809100a28843fc8107032a1854315862f0fd21fc43ff83ad101e1af43e287f5084a31a440084810556270402342ab87c2155c3728a870f161e5c3ca85930b321be447886d70eb22364113853c832b1af4405807901de0a9c3fb8809146e041c407850b0ff20f840758a35144220143f587c50fea0dbc3ff842510022e2424087f10c462a1c2c9859903be011c11486e50f161e5c3c687950df223c436b89250eb2236411381950a79077e16d8b191915041e3148ab5062e24d42778299052e09d42108a4281df202c03c80eb0fe60adc40780ef1012031c3ff40ef8fe61ffc40582b713a2203c07587eb0d7a10c43fc80a987c208cc0868af70e1a1c3c39a8759187a11dc2c785450cca193423c892a80f31ffc0ef862f0fe203bc3f987e90152202c07582a704d227ec40283ad0c5618542f886bd146e041c40784a90a3a1fe43f587c50fea1094634880110760df4240804703b60fe403c816702d60a641ac82e50a9e00c20efc80b1262202c07787f30152248402386bd01d60a9c51b8107101e27ec40284a90a3a1fe43f587c50fea20045c4837d09021fc4311826903b60fe403c816b01420d642a7859b16e902861ed80a083b7178c20b41078c522ad449a8b9f08fa054463f40ef81de201415b89d1101e02a407587eb1016041c1908b730cd2163c2d387ff086231a43fc864d0a8a15f45ba8c4906fa2ab2083c0ef100a03ac3f582b713a20cc405487f11792151432782dd056e101c40740ef856e126c054c80b01522d4c3fc40a9901602a415387f3056e203c40480eb0fd608cc35e80ef184e163c3c340ef8d7a0f8440582a70fe60adc4e8880f01d61fac11982e5066a0ecc386870f08ba1cd43ac83e5156502a607588091016184c07788050a56145c05487f3153e041c3ff411d84220632083c80b0c26145c3fc80eb0fd61af411984950e760f8429584251002041c172832914b20ecc0a8870d0cca1cd42c78ab2820f0df461386690b1e11e455d85dd17ed02a63fc88090d7a1ffc2128801170a203c054893481df202c30980eb09822d4c29340eb90161af415588bd10121c4c407862912022bd455e8523100a1fe41f081070fe203ac332858f06e624c4254880106fa2b5c262876a81d71c4c40780ef0652255c35e880b055622f455e880915ea201407589010a4618a4498890502a21244617864d07422b4c25f81db03be0fcc229811d04ea1e843a740ef90160aac45e8713101e2af457a88050952240429187f9184e281c23c80ef00be01941938421168503be2c786bd10120f84407862913b616cc32683a3075211742398497084a1d440778800820f0c84138895f063a281c07d810686e7202c15588bd10121c4c4078abd15ea201407587f306e60b9435e826904fa228438588aa86e71af440582ab117a2024389880f157a2bd440280eb0fe6240429187f907c2281c23c826904fa2b5437440eb81d62a8c3f8826906e51c4e40582ab117a202435e82b70fe628dc5a485230ff22e1464446ff86c209d42fc46e58aae1f6a29ec3e1166a241a0fcc1f90611041e31486690cce16cc4ed83a3075214f4326847307fa1242081c103020d1af65b6880a8c7b18945d444078c5215fc203880b0afe18a4303865712861ffc6348b2f0c3710940d2451f98d21ffa24dc80b05161ffa20ac4fd0af22a1212dc57d1891068e0d1825b18d1101e14287fe8673154c4048561008e1514127880b0a3e1752154c469021a23dc250855f0a9a1d743a986eb119625c4594861a832f11e415b880f173a043459082ab0fde2334599882d11561f8c31a8707082a199437f88c10b1e274a0b7c4690fd6065c404880b056e203c2128801018e))))) (q (q (q (ReplayFast.packedGroup 6 0x10440080fb017a12040268617012a2aa43fb80d90fde27ec40284a90f6e094c4f7895d0f5223c426840d9817a0104400804d01f6047c06c87eb11d2166c2ce837d09021fd43e286170c7605c459d8bbd060a198c25283db07c62c1c48340d9808202f402685b9012a2aa428780d8823f16e404a8aa9023e10c430f411f80821fe2026c04d01f7010435e40d9885a187a026c5b9012a2aa430f8041101a013404a804101b203ec2bb880481f72aa4075864c81b301342dc804108da103c1ca80d91342201206cc5e70c1e135c402404d81b202f404a8aa9008220343f587f7117a2bfc2ff87ef10021204254804101d616643e285b90ffe10a4218882d0ff2188c136837d190a076c0a180a10dd601341ac40d9817a02545548041101a03ac3fb8599029203643ff84250ff6180403c40d980822d4a05ec0410016203a04ac04100162a7a040cb1504f21e6c06187ac80e702540f5404d8b362b32020c00b0eca0132016c1550bc5002e039843500e617ec00582b51179002e3ea8081109601cc40b802d105a09a4005886702960bdc37086e7118222e402082ad08561fdc43184a9179224dc1768abf099614c40b58b048083205c2dc800b10ce01cc32b80d8801700b441682690b72002c55488170faa02044258073004217ec32b89a1000e0ab4215882510c60b9c52e817106fa27e45498a6f0dde1bcc04a858f08f21bec39087330cca27942738615095e0afc0fb83ce805b002c55488170102212c03980210bf618d407d89a1000e0ab4215882510c60df40b880bd0e0e20dc3ea8041005903ee2dc881700e6195c43380fb01b313e4412826701b22f1a07dc6350102212c03985fb055a10ac616832104e2257c60a88630cd2024c0b3847911c901ce03987fe818f051c13e88a10e160f0a052c361163901ce04087f900421094400800b15520434039880d0fea1f14358880505520f641f1816f032e0ce403d4073810217ec32b8073154a14e43ff828b014a2cbc2a2842506fe01e43f7880504ce2a5c0a686e10dce1bb445c89830b5614144a089fd09e902963ff80c704b60292063c7ff0c5200842fd861a814f01e43f740738bf601e403940a58cae2cbc34b8c4880e70aec31480810042002c2fd86570ffe0a2c212807306fe02942d58505128220ac06384f503060caa052c80518d2250c2a28bd907c9020621d8b5280ef12a4622837d126e138c0b5853106b100b60b8831d11690086216898a8017073446483850bf604a41c982a705620d141498511034a002c0108579078217542c783bd09ae137c253813901f6099c52688e6804304a4149851107260ac40f285a7004217b43198c65059e0024008835d0af6135a010c1e50b4e04a4149851107260ac42fd80210756002400880130bea0d7426b84db08b215ea010c5ad0b4e0e141c982a705620d1409482930016069428882b3066217ec32b85b902ca02942ea808107e201dc0538669089a11e42458943101a108c01084c502e220b41fa88b70272178c01640a7854e0ac4005838105660cfc08f83470bf6109423a80a6814b06941c28393054e0ac41a281290526002c15983310bf615dc2bd84230cd20cbc40680a507dd108e0a386570b7211e4244848b101a008445a817107eb1b8439d88c10f9220020f2c393054e0ac41a281290526144415985fb0846174c2e685770ad615ec0f284a3059e199c13d848b068f029440642cf8bda18cc6328009002211641ae84da83cb19943198c48801717ec1fa85ab059e07945ae8665001631940c541a587260ac40d2434587260ac415982a7070a17ec1a2848504a60d1c39684450fd6085c0a385f70dce1a240cc81710fdd11161fa85ab091e0dfa1c9c1290bf6268414941298eca0e4c1978129032617ec3f7851b07df10b40154393870a0cbc1bf812903260fd45318765100106c629281b0825317ec5bb8128865f109401542938eca20120f2c5ab0a0a0f02052c5b90cae0cc4010826704fe0b9418887e7105a01a4052861d02521ee450c81710dde1b8c37d8a090bee0afc09c81e5052621cc41e87dd109a0cbc5be837d09062a4c0fb868085271f9c2fd89a1067e1cc20f2c7e7086214741f7861110cd0736218802a834b0acc3f541298eca1faa052c3f5142a0dfa039c3a9034900b60e681e480432e743ef863b0e8e0a9c3a7876d005a008428d85ad146e2a2c5ac402d946e141451b8773062e0a9c1c0802d072625944598297088a11f42f88211052500b651b82a7014a12145168b3f0ef616b42e3802d00e604a23bdc42117bd04a618b82a7173e17c431a829905c228cc09481e48a371dcc18b82a706fe00841fa85ad0a36111463c8a2d130e2402222c3170889146e00782750a351dce1538a908edb203c3b2c43500551d3e57f87478fbe187c3a2c4350fdd069631881a481f727ec4d082b30fdd008618b8021126a19ac2f880fb12c91d0628a873e8d6304bc406466388d2203216ec62b0d61011e16e804683bf077c02342d58cc6011a104c2d5008d073e0e782088e7b073c569405380a6011a32ec65d008d05760ae80468a7314e4023473194ca011a2c0c1cf0b0107a60f480468e5b073c50d472798c2011a186c30d008d11660e7845882bf073c0af47139766011a36dca03008d1ac658c80468d5f2ff402346ad8d5e011a339cb9b008d) (ReplayFast.packedGroup 6 0x2b7a265c3230642062a262c469095f0f8456044a78642116a0f2c5950f521ec446088f10e6a224452081e51091128e1e183210251123e2c7845285370a6c210846286df11d41b78462891b108c22d448b882a1742175c65705d5122632b85b688fb195c2da41298cde04a223ac6650251118e334812888b7199c09444538cd604a2226c5af02511116246812886470c8c0944325864a04a218dc31b02510c6618c812886530ca40944437891604a2214c5b102510c461888128862f0c5c09444238b5a04a220ac5a70251102e2d5812886430c8409443f58c0604a21f8c63302510fbe318812887db181409443d98c0e04a21e1c635025100c63128030812309d404842db829a0b6a186c24b061902062008080877b13f42b7417984da05e2076c60b01d90eae1aa8b92874f12cc20a437980160de21d1c6390fb1080e0058202873b002c3504049800601220fbc62b03ed028e25a80a28737002c62742d58af60b52003c5fd000d05de1528176872f15b443c439580162d021a3c61f047f02a441741f78ae2247a045c0ab151e022a0d1c3e9171a104c1bf4063917e222a003c435000d00be031802e825f1bac37b823e80c710d4054403383ee14ca017c02f085a00ca017c02f101a0cc4097402f806600bc094862900c610d404b4063805e10b40058335045a018c59784310a8a10d43fc869f0e1a1cd423b4063805e04a40318c1b179610d4624406380c610d4017812918361fac0d18c490a32192c25a86ba80c7064c0178129173a002c21a880900f21fbc49e8062850b2144005884e822f1f9400587e0812f045c23683ff08821af43e287f5056e04a44058393173a30bc03c82d90c9a1fbc3f88545076604345f488050e121c3c37189250eb22ac42fb841106ca223c04b84c6822f0a146248407022d0a161a3828510590e4e405838180162022142c495056e0a14086880b00162e7440480790c9a1fbc22e8be90e1e1d644e284370ff10d26422800b10810d1e16c8345189212541d3434588e2197219ec2a5055e209c504881886730e8c43d4281804a009c4f487ca82f30b9c140401b83c6006c02a40a990da00ce3ff84390ffe10ec019408795ee046c38440339096021c0198817001621ac15b81290bf621bc31480a8810f002c4358033102e0adc09488370faa05e431a8087105905e64258033102e002c43582b7025217ec41b87d515ee1c2408d80a910dd00ce15b81290bf600cc57687fe80671ffc436843910da002c435803310ce1ffc21d884b02f21e5c338878c8617155c0bc87610f1901462318b3d1746014214fc145113d00ce43687ff006605be21d884a806721b43ff8867056e04a4019858f02de21bc314829f0a8a193422e8439056e04a4314886d001621ac2fd83e1021a02a440b82b5157a10ac2548c3709420df45648750853f0adc09486290b1e21b4005886b0bf6219c21c83e10152205c15a8abd085612a43b5837d186d05be019858f10da1ffc31d830b087100ce43687ff087221b4005886b056e04a42fd87ff10ce0f840b7886f0c52309c332847901fa04340548817056a2af4393842b186e054456d837d185e19343a888f303ba23040198b39126d05be436800b10d60adc09485fb0ffe219c3ea8377102e0a7c5b98b2707d220b430e826916ae05140b7429f90da002c31d882510d6219c41b87d5053e072c3da430b90da002c435886f00b60f842dd830b0f190cbe1cb839b0acd0cb62f889e28107020c2e5420388da25ca051c45302b9024605183fd08ae0242020c20300823032098c1310a850c760ea81d1009e0fb2189c8e310c10a2e1388bf2840b12c410241bb857e0b040dd80bb05150c16005880a860710bc40542f780160a6617b886c81db0a6414d818901d90bde21786bc85e315b443c8131168d082e2d4820a85df002c43642d18956153c26442c3857e0b040da82c283c302d42108b0882af055c0f042cf856e20c2156c8190553002c19a4293975a167a145c39d0d9d096e159837281bb039406e8ada84a3214c5c2887684870adc3ef40f98f9a0b4416480f9151d07ae125831f06a507960738126839b225442541bf87b6241a0d2cb5b0679042638587af188e156408482f11801036e06d8784832f1ea43da86ed0dd608fa0b7c37d0952154c44e861d065a1ea41b388c111c22b0c1ac416584d218742f941338452156c23b411b8dc6046a094c887172a21c2092c229028e317208fc2f7105903ee10881a881df15ec43040d984a20d2205ec2a5063e133c545831304860d2a031c4ff096617ec5df8a75078a1f4427b8063157204cc2054097824a0d6c0a740958aa6277c4ea404d837e09c461a4041812e173a015c1bd03c5002e005804100562a7c554402d85e20bbc133889b119e08f2015c04d00820a9c3f780d90056109402682b1008210c41bf8511012a0a9c07d800b0b72203c0778c29096602f453a8147005903be40087f909021fd43e2826702e20fd422d8b3b11a6191c1818429101a185c4ae8a5f02162d5206cc02b0862010402682a70fde00ac0208425100a099c1bf802b012a03ec020800b0b72052c40787c50fea20043fc80bd090203ac0ef842911b620b441a86e10c460bf4376850511e21984469858f01dd02f6306880e812b013415880410fd501362dc809515520134212861e809b)) (q (ReplayFast.packedGroup 6 0xb44428213101900b63ef802300da0e54073846901aa040c2af854d0552064c12081170692072c3da87b30e221bac3468759116a05140868bf91156227c016806f00d5072e2af854d022e0d2458b864117ba0eac4ba40d588d2040c2af854d0552064c12081170692072c3da87b30e221bac3468759116a05140868bf91156227c01683e300d701ac06a41cb8abe1534120811706922c5c0e5829f0545072e58b87090ea62c344558b810479040e08b83490bbe11a432287b50f661c443ac810d070622ac59483ca81cf0e5403680230fbe08fc2a98469021a0e0c3228223046e1ed43d787b30e221bac3b1875911562f5c08187c510161f5c21880e70ff20f8424e41038aa611a432287af0ec62f5c3da871111561ecc3ac86eb0f521bb41c182370446085c08685df028a04e40c9826b039609fc00683e908622c7c3e784a902062b74263849d075e1c520e5c2310502072a135c55308d219143d98759021a2712118c1930482271c411422583161e3a011c0230a0d084e21a823e8417101c2244135868a193c557844881ab110c06a40fd93a2301c0a8841508e901461e4864f04261942011c7df01fa0144036810d072a052411289d1047e008c08b8393086a22041ce8789041619346038415026a209c54b86e711421a2438589a506660b940fd420b857615141ca806d021a052411289d1084e062c43a870b0da60ccc5e9822705ca07d40fd89c313ba2f1c184875f0bc21cec20c41fb87ea0a32089c3d900f103f6028823f0fbe274404b8051047e274403683950046162408f86e10dda07ec1b1864d08e2044c00583d3082a03f41ec847508b60ca40cdc427092103f620a800b105a209c52e83f50972066c23a80fd04160caa0fdc3e5022710d44404023829604341198af70cf61c24385870d0e1e008c37189250d92062c39a87591656234451f811315c215541aa826b0f46227c1188c3d15b607ec23f868080a30144283c7eb047e10d440c4051847e0144070c295101901463ef839506ee045c1a4806d091211a40a585df0a9a157c02887a90f6a1c443758b0b11562fe44688bf1043e176c2f086810e56038407386b880a3052c2ef855f0a9a04342348b1712e21ba4450868b0e162c2c4558bf9043e241c070805101a913be2868612823310a408c441b8c9e0f2429b841a89770f2413d44a787de1382246c61d0df6232c5f782c0831b027c0bb818d04e62d9a0dcc5570292062c49686fd0da60afc09281b90585122659b839483370fd41f7844d08b5016613f828111a606640cd82fb00b109861fa808504c101b6010829880b301b402c43eb87860faa239c3ef07a50c8e0b9889e840f163c09440fb87860c8c094820701f51146205866c8893125439c40398d2a00e221fc377072508ae38587af17f222ac115823c887b0f0c191848c883f141c27383c105dd10361908806834b11e403e84530b1e1b2a084c2330212046c450870917e2311c0d244058622116a1fec5bf0b1e0cfa0cfc677033d0d4e285835287d70c44231439590ce21f421a880486c718b4563434f890a1122109c73d08e5079e1e18323042504d61e181348037006c0f3433f862e0f6422d431d881a0dd450787ac85e312d40aa815d0dfe145a177c3f508160214165c01f051902c61ed80b082630fd422683ef026213ea15cc25d06a10a764378295886a2212130c28d08b60d442148260851b102c22d40ed86a217c408a80ec842706f416541e1855e0dca0c5c8a10ec62bf209ac3d9094d04661fa845a8157084c24481b10086021618d831900cd01f61ec831708c5007e1fa85ed07e20fbc2f484f080330064042840b07ea274423a801f0896194200fc08508160fd44e8845b0636121418c806700fa0c5c00f80090bd20044009836309e213ec284818a803f0bdc04283f513a2102c22d831b06220c5c242831900ce01f400c8119155e193c2b6827a8033021420583f513a2116c18d84850632019c03e8317062211d417b831f003e142400c849101560ff413d8397026a2b42055c07d0eee107c178407d8afa0fac2e84019810a0fd44e8840b08b60d0c19f831b090a0c6403384e706f211d418b800b074210dc00c800506f6265c436401987420bdc00580ab087a10fc4cb80190169007e04283f513a2102c22d8343067e0c7c18d84850632019c2738379062e0c4423a85cd0782174c2b6807d04f6114421b837f09ea09bc0c584bd0366001400f81e1132e1ffa060c01101821012042c5b907260bbc219808482fb0a54146817c84df12ec50e40bb86960d3c54582b88163158c233804f06ce1aca042c00b05de0de443e88510176209c1ce831f0482202c15282d7105a09a40a687e5108a0ec4209837f010a1104316846d0a0a19343af87690a8a1be436b822702c20b941808a4b13560c72042c26f054a182c18f82d706f2002c1ca85110be2300c324898f07d6104412e81150baa00742e8808509de02c414e45118c16002c1ea833707a60e5c5a3850f8312071a137c5ef07fe10241ca864c81770e7416b882d04d20c7c0a6800b0fca236c17e86230dc21b9c37c88b9058209bc16880bb160a13342b18bb686f30bdc29583790aee13f44a385a5010514162368685132d13e610780030bed04d609a81c689cf141c64844e3964a2c12268c4fd0a26020a267c14b1176) (q (ReplayFast.packedGroup 6 0xc6418d82e50c3a06542a6855f035222dc09c87930166003c0c841a984ce1b8437686f911a60b040b98ba8832b099c24686ef115e229a012c02503660774228416d83fa1fac158880a81670abc12581a90086021405940e781ce05b4070418d886a20320b6c005004627440ef800500460c7c4e881ca81cf21bc07387fe82330ac4277410788960dba073c023000a02f418f89d1072a041c0a5811907ea20dc3ea886d068e2094073825b0876099c2a284950976212c08f84410dce133c45c8367147e04fc44f4119820e064c436843b0445041e0028023063e27440fe8107103206345ce80e70446082c328844b08ea118c214831b15160d4a083c1eb0a3e045404240738816094c20f4051910a002c441403987861012002c06d072a001401c805100e60e4c2ab8229101a11a44eb87ff07c20a1a039c06d086a10ec1a3886f098a212a028c051000a0e540a680730726155c114818b125a1b4c0e8816d105a047c13481b7036a1b843738a3d0d12196401381191769014601c89d10046002c002807300da0e5421a842b00a20b5c4168269029a041c37086e70e761b5445c886b106e1f5461b8557045204640ca84c9044e04fc0e881f30d82177420c81b8807300e4244888482f711a41ca8561166100e6002839500e6008c00c88810452155c4e887e5108a05341fa806d03161e3c369822703a205b4416811f04d206dc0da81b902321b9c172868908b619644f5858f02f616fc36183e1007105b60398023003227441fa82d70836101208cc557029a282437386890cb205b41148a5b04ce062c369822703720bec45840d58be20fc44de849080d712440e484a2800b001440c804b94461faa002c07300462d240028395009601b2000c4ad0001012e442806b048100160398023000a012c045cb490fd5012e405800580e6008c00c89d107ea07f4002882d0622083c16b8655080a0d342c083d6800b008c0fe807300320cd41fa8bff00060354413827f072a155c039802313a205341fa806d01aa21143f2886d123621441f080050232267c22d8a8b00ce163c1a880d7042e16fc3cb86d703a207540db81b5009622c2002c42700e60fd4011831b010a1ff408a8043000a12f410981a909da022c4534213800a0d040078792800b00143c941fd855e0acc40c40fd89d61dbc561407381fa01b41ca81fd00e6084c44284690d0d01ce0fe80fd072a202c1c08a8900e507f607e87eb072a03f403681fd1016084e1548b870ec61ebc354880c83fb03f4011806d072a07f418283351016044c5c387670e460d5c3fc87ff084a1fbc2548b870ebe2304622826710020df417689371586028419141fd860a0cd40fe8bc5048107f65ce82b10a46184a0e9c1d3069628ec1a640fd9236008c036839501fa064c0fe823d0b722e1c11485270ec61e3c1098236847b08c4442856108d22cc2118c435068d07f61ca80fd0326246c011806d13a2088c0fe88510aae2e1c1148a8907c21d8c413878f07f907f64e88193050a045c440886d073a0b5c41681fd104e06c419f41fd84d21ee45178a81178e07f417d80350a9e0f3a111c0230016088a07ec06d072a03f45c387630f5e1aa414e80fd0b72246c0118231004603f41ca8b870ed21bac0a684f8846f214420e888484632064111c52704272e74159861281fb0e5448d802300da0a1415682a9066a090407e88850ac22084234875f0ec61cec3d786430bb2187441683110d46267c0338423087a114c1f6847917ee21d207ec39500da008c12c886d055e000c0a6891b13a20e741ea82131306151401683630c9a017408a899f00860f4c20a8223082603f42f387930a86003c2f24223876221b2109c39504ce2f020e9c31b069e02120d8c42302a1063621d881882a30a9418b83d915160ae40c68066809f013c1ed83ba8163074c06682c48047008c3ef409790a222141f08b0280df27443268363005a301c02e88a9082a01ba016c9d10c9a11c460383d1091500964b781b0804700940368395029a008c4058393173a08b40168079101a08fc1858286805b16f43f74023804a008c0368395012e00b411f822d0aae0e0c14a402d83260aa41a48117110a00b41204097829a04340c9823f086a090445a88a10e1626fc0a68193047e10d412088b50dce22e44e88335073a1e2404b8509081607ec1638325072e091c2828c5e812f0cd41ce814d032610d412088b50dce22e437088c10e761f944e88433050a260c05882d10a8a19346038415012e179c1f6854310ea0b1c49b845302e611e41ac8bf6812f116c23a8325084e0542035c26708d227ca016ca9704ce22844f9870b0f5e119422f8b3d156d0096011806d005a009419a83e5049e0aa44e88193001a01ac16c823f0c9a11c460384150b9a174429083d100ba22a422d845307da0542035c335073a08fa012c02d00460094035807382261fba035c19304260902012c7df00da00b41ca823105b220b413682e7021a274445587e313da08fc38387090e1a009404b84350dda1be43718735108a22d40a28b29084e21d4039806b046e088c15582bd03e6170415f83dd0c7908de4c087d684631f7c01689d10462025c11f4231805a274411f81cb886a1632081c9c510a1039e4e8864e81ab0ad4277406f88b6114c1f6849080d7151c2aa84c3148a0d6431386d8805b) (ReplayFast.packedGroup 6 0xee442839500da00044f7880b0f5223c437c87b304ce11a430b801b09521e6440c87e5056e00c41c2801d105a0bf432d89670dbe212416086210b361ad41fd86910dba2d5433f80c9019a00ec11d83df00e1007600082430062078200dc0d30002090c0188117003610d42fe818d063e2abc16e801d01d612ea00ec0310002090c21a862f03bd006e00d800100da0e54405801d023e20b4370862305fa23c44b083b0803b00c40008243022e221418f862f0b19006e0008243003610d4045401b8002006c41682fd0c46045c133824300da00c4442831f00d2202c213887509022d7c3e187c10e021d64160891b01da037c0658ada8037045c00d8435101a17f4000824300620edc31781190269006e000824300620edc08b806d1032221412580190c5e0d14405891b07620fcc209801d132e162c1e981c301f2229c00d401d8002090c01883b7003a0dec0ab830c822f0e54000824300da11a44f787a90f6a1ecc47886eb0eb22ac40b68117101604fc4168b5f076104fe000824300620dca08bc00100da10d415484310ff2045656c8425100103b64098b4910a10126300843100160122073c2c114522d7a024c1850a1a01245df84f709ea12e423e40e18fca1f5421a87c481a720943a288268167038443740518abe0142054c7ff102e02a43ef81fd01662af443640b3814e000443682450551029e0b7886c80e716041a8403180e600c41ca837701da02cc000803100e608a4073839512fa17f40698435014e2032069c0e7006201cc1148395000225f42fe80b30292155c08a83e10dca21bc41287970f2a1b5c3ac81d500f210ac61b80d315b102ce018839500e605242ab811700e603543e780b2822f0f8411286e4822b0354425407381ce01cc21a86bd00020adc3ef80e7006201cc21a8395022a039c21a80d50ff104561f0896b011501ce03980ed8042039a039c0e701aa000415b87df00620e5442583e112d617f403940e790da0c0c06a8851006221b43f283950aae053440580e7099a13241b383b101da11841ad40ed80020e540a680310aae2b640c5875481cf000442887e5108a1d7c3b3876311e21d643c781ef0761037e4b0891115b1035606a843101610356058843b0ffd033e219880a81670e5401882290292155c50482670316133c37386d30d12049452d87148163246c40540a1841a11f204bc21108f901ce08c881680a311ac1b38bab0c8500c61548393006205ec49d404f91e200041ca84ab095a0d6c1e6867905260b7a018c2a900a20e540a681170692000415b87df110221b403482f700320b5c254882d0c4609a4018830512320a14213887509020df405081db07f2013c2a7889f036e05ac34e8076809f09a40008623072a0534562875f0ed21be409d86d7016219e411381b502c20c04340403180a2000415b87df00d20b5c416886d0726000412082fd056e1f7c44082690c460e5400c84a905ee053408b834908660a1401885630a9e0a4437e872f084e21d41be814306b100c60008623072a12a401889830ebe1d8c37c82c10522033c1b3804e80d322041ce886c804b0d1c436402387e211ca007c5bb0896081a002c5a30b750006007839501ce01b40a5806900021f1440583930aa611a44da86450ffe1cdc3ac87af084a1d8c4008a3f177604fc21884e30ff100061ca814b01ce01b423480050aa6191446187af0f1a1d8c5eb8afb0992175c011843508761f5442583e10001008e1ca80e70aa6052c03684690c8a1ebc3b184c90bae04fc5dd8afb17ae230c3c687e50d061c64011838506d20f74000ca7b03e20002011c7e5072a039c2a9814b00da11a432287af0ec613242eb8afb17ae18ec428809707c208840008a7a800b08c400280231102094c039840b004a0c5c076833e80cb05440d88065067e035422940739102008c002825301ce01b423483950296064c50580250a8a06c419f85cd0ba20fc41f7852907ce0f4a034c00f072a039c21f800f01ce008c036839505660a944138469156222843d781a7004b209c0c98005004622041298025105a0f0c18883b70ad207ec029c0bb031e06f42118214804b22040118005072a039c55888a10f5e1b9c34486e10df21bb4036846904ce21140a583310c3a26dc321854d0abe01640b3817102d20fd4039840b03760b9414684530bda2d7427d400f81ce01b42348395000a008c198800f0ffe1f1440583930862154c32287f90f621ecc1f087350eb2294424b81f113ae128406f8238801f008c0b680e7000a01b41ca800f17fe0014011802506e620b2012c269004900062a98a3f00021322012c0e70c3a008c002824b00da11a41ca85530c8a1ecc3ac87b10e6a1ea437c8053086a10ec3ea884b07c20094573405381ce18740118005049601b423483950aa619143d987590f621cd43d486f90c761f9448d8851046e0f84012c1f10b76163c012835108a604045b5402586620b9404282c100d202e411c400f82da0aa419a82ad0692045c120800d10da094c0e98373105a003c08a8a8b02220d0c2118453004a1424290828500a615142e883d10742066a029c4a90c3a11a432187af0ec6132409c814508d2187432187a911821bb413380b30cfa059c3558937013100962e685d30782077402983d0801f0dcc416886d022e0d2412981d306a2021402180250a12)))) (q (q (ReplayFast.packedGroup 6 0xb3c00d80ed110a0044217800d0c2e03b409f8881015b29c41f080ac827f185c076842710ea000c30581570286049c1bf84f1022a163c2a2895914f9049e21980ec802303b42178885003603b42138011110221d44f787b30eb211a456c80ac823f10bc0764115824e057c08f40ed901603d408a818d101617f409f815702de061c5df83c514ea13dc076826e822b202c2fe813f02ae03d42168187101a0e4c2188bbf16921fe41e284f1022a0f84036858f0fe2151430e8a7a830f04fc51b40e182ae102c02281b703c9004e1ff836101c2061c0aa81c1002502463058157032201dc048837e8293062422c818a81230244075413382ae05b406683ff06c2034c0a84027804e06444cb80d28083010419a40f5805e2aa200bc819002e282444086e70e6a04ca00dc243110a202c00d842e817b05b40ab815b017a14dc04a849a8037006c413880b01ea22040a4885113de11a43d9875915b20ec208cc0bd023203aa00dc80b104e10bc30b801b01eb04e4223401b81de07843da86eb14120cf440c8259026a055c0a180cd03be006c0c580bd035606cc12483ff02fe010c545835d00ce02fc06085f1081e03d41708636832b18e40ca4001863a00020f5c379000107a6178800083cb134400041e1862600020efc3390001028e051800083bb080c0004015802a0cba0edc1f7000107565d880008347068c000402f805e00020e9c741000103be077800081030204000415982b200020e8c39b0001072e1d980008393160c0004047808e00020e1cc4b000106ee00a838a83730b54000415d82ba00020dbc3a7000106c62ba8000835f161400041a9802a0a3a0aac1550001069e3898000800f001c000419b989a00020cac1af000106060c0800083231404000418f802a0c520c6c52b0001062e60f8000829f00540a74189877a00020c2c1e9000105ee289800082df2bcc000416d8a0600020adc8470001055e259800082a725440004151931a00020a6c9470001052e55080008293265400041458ce600020a1c4fd000104fe27f8000826b15cc000412790c2000208fc2f3000104662c38000822f124c0004115974e000207cc7ab000103b6481800081d7307400040e18a7a000206cc8150001034e4cc800081a311bc00040cf802a1dfa066c9930001032e2b88000817b136c00040b389a60002058c153000102a600a836a814f105c000409586e20002045c375000101de26b800080db1364000405b89ba0002028c4df0001013e25b8000809312d400040458af60002020c515000100c62bb8000804f0db400040118002182c25984fd067219cc2bd84d706fe05741798a0f1322027448a8457002100961ff828a803b00041fa84b309fa15ec20580ef06720104279401b800213f439f4017800212cc27e833907ea102c177801f09e613c423a805f04ba139c606837f086e307a00ac4c10003000441b8845086a1fd2000c001048600c400d8015003a005c1ca801500da02a40a5800112f6009200bc01b002a00041218031002e007643780bd0ffd005e018801510da0e5403680a902960094000800b0faa006c121861708d227bc02d89b5012a27843d487ff0bba12ac256804d014e20b4028835b079a2ea435b40158002090c018801d004e002c00b831f0162022c55782dd0029005e0138435003a0e5400d8017029600041ca839312f602ca013c01d0036009c442880b000200c4121831f00d2165403687e5072a005c0a586ad105a188c134842710ea120453e853f0f761efc4928733158a28fc26a855506b1009e00e83950002006c00b814b00da185c23489ef18ae1ea43d787b30e7623043b18759158a157c40580cf10a2109c43a848100ee0e1a00ec01b0c16007421a80790002006c00e8431086a0e5400b814b00da0e4c3fc80b30aa611a446187530229007601880010486006c00b819300da202c026882d003a2214213831f00d2006443a84810866214401387c10eb2034456c402786fe14b443a80010c46090c152860b00da00c453e89670b1e0b940ad84f50bea06244c78a8b01b1007601880010486006c1ca880b009a20b413486230fca005c0a5806d13de1ea43d886f911e21cd432d8969003a02542a984ad046a22c200ec0310002090c00d8395002e052c405804d105a09a403689ef0f5e1d8c3d488f10c461f9448d885100a2013c26487790a9a0f3439483f90761005e0188001056e01b41ca800d055200742ca808b0092185c23489ef11ea005c2a987a90f621ecc01381ed11e21cd43ac8045024d022e000824300da00c418f80b1155e0b7421280130012004421887050e910126154806d000210c42128250803b0004121800d086a01243f5401b803620943ff886d000200c403680a9072a090c215825b10c6047c5a2882c8037034c00d8001048600c400e84350116032c000806d072a052c306408b8002090c21a80310116032e18f8aaf05ba3124058c001048600c42038471097d022e1ca82a9000201b425482b7006202cc070861713de154c0f2401d872a006c000824300da00c400e814b088e221418f80690b2a28ba00ec01b0002090c0368031003a0c7c034880b016201c6428803b970a0ec200ec8190fca099c1ca801b000201b4442861713de1ea437c88f1101600ec428801d105a196c27286df1212166c16d80510799) (q (ReplayFast.packedGroup 6 0x19f433a81670d56234c04c8a5309022dfa00fc80b055e0cd412c88850c2e27bc23487a90f6623c43ac8b0f076100761be81ba8037156c53d4019822201ca00bc44f0f3e00141d481068027001418b83d907860edc5d04011800a11a408d86ef0d8e1d4c0748a1914a2038c00882210e061a045be85c8802300140b8801113fe0672003c0f70a820b22002c0050ffe001c002886c802305a409e81988013039417d80db15b50016076843501da10bc008801b00120014013801f06fe015c0698115110221440068875108a1f94009806b10620f84114814715ee0434385870d0e1e23ec3a186c90e6a1d64233803508ee30f424f854b1289004e00280110c16009c428801b0012063400f837f00ae034c08a888107c221d40768157059e12041528013105a188c00b845d0002301c48980df00b6163c172812d00ed005e002818d0022015c069864c80270014008860b031a015c069827105ae06042048652802303b42178005031a049c008801301a6005c00f837f009a301c3264017800a034c1fa8009031a055c0b6813302b6054c0c0819b01d609e422680190a85004e00883f5024e00140c680ed07fe109c1bf8013002e2cbc0128004802700441fa800507fe0604076846d03aa1e944168127084e0dfc0f58881104e0024009814b1062059c173806302f100460938851000a07ac44083e10012209c42287e5031a0b3c00e80d300222064114801f10ea018455985c50b261574042882d05ae194c22e8ad9179e1d72042c4810c460bf446280df02d2118444f4011800a0b3c069812703d622041338851108a1f94004816d02a603ac00f852f10ea0044240882d0c460bf45af80df0f861f0423387010eb22dfc161401d800a049c0f58881059e21441f08827108a1f94004818d088211b400f88750902007440c822900c22acc2e285930a8a157432982d7105a23140b4889e80c308a40a3878b0f2e1e5437688f10d9a1d6406e819f17710076093837f075200140f580610bd6052c04b801c80c3055c0b680cd024e0dfc1d4800503d6099c076808502fe02c403080a1026d021643a83a907421d2c06082eb0ee202dc061882d0c460bf407340778a86143c27d406b800a015c00d8009031a03b4152842700fa1244078805d04c1015e305818d07fe11b419b818104ea07541d2404d82ae032c09840258166265a00bc157002d00660ab816d02a2073a00bc4f704de0232009c00507ea0064004818d01da055c219816d019a083c1bf814d09ee015c27883f30422095c226808500ce09ec22284628023055c0b682d7031a194c2078076801300140ab81cb02ba00243058b8f00260602004c00502ae072c0c881c901da002400b83f503d600442178827110220644188851105a0b9c119810d07c227b419d81670b1e022427d401780120b3a008c1af00090026023800582ae00441fa800504fe013400487df002e1f944228885001a22040a38165105a09c40128321078617e420082e302360b3438486c7018a222c1e38bb901ae07e200fc42701d9002608f8011000a007c02680090fbe0fd40ab8885001a220441681270466187442883e113b215140ae8b8f002617e4011809500b604e4208845d0b91007e1fa81570816050c0ef804501de2984278801f02ba07a4048835e80130fd40ab8271004a0f0c2fc8013014605740538008809b03b4217888500220014026806b062e026c076800d110220b430e80ac81370fd40ab840b0286077c165406b862e03b421382a507ea055c1388025078610344aa809d013e01ac079404d81da0a740028011062e049c07080ed009a0fd40ab8881105a21441f0846913e21ec43d987350eb2125c23c809b02ba15140e185bb07e2081a04dc2a5171e1f4a007c61d04d211a44f8811b0b921ea43a9813d0df2294425086790192041416282c103ea1a02002c11f000a00444428827001e20b400b88810c7e1ea43da86ed0dd6026c4d488308137282440c80ed0866099c00883f5067a007405e842903362a2c213837f0296059c0d080b50126026c14489ad00cd00760b680ed0866055c052401781da10cc07f400f800a22144138267002200740078819018e20c400b812710a103fe1fa80ed02ae102c0a180a589e20226213837e801f0f0c1fa815702da033400780bd089a02c41b085f90f4a09e4075839f093601da00ec3c307ea03b40ab840b028613c4279800f027e0ffc0ca84cb08662d74094400f82ae13c40768433019a2e0c07f837e800b047c41388850022003c4168005119a20c2002c82d003a220441388450fca0224093881910a20f84133846913e2046c2e487b50dde1c743c6813d0dd626dc5be8a5f0d061e0c35f871902460e440548399076a0012007c885002200744408827108a1f941fa8119024e206442883e1001e04243ef400f87ea046440c83c3108a1f940ab8311076e15a400781c302ba02943a5400f87ea055c007811b0f19048e4db803502460a0a007c3c3076e0c442b483ff074617e41d2815d03aa1514007411982ae05b40668159034e1b6c08c83a306b9007609a8145003903fe2b28608811b055c27b8a7309e102261fa80ed02ae0abc0b680cd02b2092c08c81b303560ffc1f88043030605fc2fc808500ce2a2c1d2808d0112111407f413f82ae050c0ef8148803703b421981a28023) (ReplayFast.packedGroup 6 0xe0018021000600545ce8009000e0a9c18b80110026002c2f8818d061e0cb45b382e102f9002e0028015000e0c5c00182a7173a05bc008800b00260064007807d067e12441d485b309c208441a880af052d004e001801300230054003800902262032007c003000e0024215800f031a2032007c0050006005418b82a7173a05bc03e833f0536108401340078006005c0078007086a08c4008801b104a00140b88bb90d8a1b1c37686d10502049461b837d00fd006e0018007002710d4004804710dd00460018121000f003c00b80090006002c06a8809101a011c3fa87c50ff220043f783e1003e2a9416b8006801f000c00a8b9d02de012a004c005000600540058469001e0a9c18b80110462004c00d83e1095e096c55289f10f661d642508497020211e400483508037000c09080108027000c0088435002a2e740b78816802300140018015001e0c5c153801708d203541c080110ff220041f084af00362a944f8861d0f5206942524011800600545ce816f0fd5003e0018469002a2e740b780d5002610d4118881700220f84257825b154a100c4f8861d0f521ebc51e871f0052003a008c8330f9e00444114013802e000c00a8b9d02de002c06a88090fd6004c00d8aa5080627c430e87a9147a1fe41f087c5001d006e1db8006802f000c21580170ffd004e3f580130fdd001e0028003002a2e7400583110072001c1f54017884a000a00ac0050006005421c843501aa08c421581cc802b1ffc001842d0ffe001406a80030016109462c88088027228c002400380060a62004c453094e01f2001c0d5003600542dc87e5108a21441f0880b000606340238017105a00240c98229005621d4436801f104e0c5c152807d067e006423c84910b1e0d8c02685450025007e002837d028e09a40b88725003e2ee464b80350d8a04ec174402b9872202a013c29704e60472009c78b0b7d00260028003003600542dc8017105a09a4023880b01aa214461c886d10ea0df407e80090ea21d743aa873b0dd61c7c500827d173204e41b2818f132e03e41d683d2801300141208269031a0f8442287e500261bd43ca86e9001225b413e81410cf21a0413b894b14a1004e002837d01fa0f84391873715c62e64500818f08ce223c5288105006e1a3c349869914da08740da859712da05d40ff87968007202c00a801b110a035442883e1108a1f942348027104e090400182a5095e003c009882c804f221423480d510a20f8442287e5066200ac01386a90ab600f43d487b313ae05043768759043a08bc33a869b020a039424e402b800a22141f088450fca05c408d86ef0d8e1e340748a1919322bbc071800f060d009e002846901aa214442287e5004e20b44f885c90f522304436814f040a0df41d840279032092c0ac81fd06220f0c1db834d0ad22a2c0f381bd0bd609e40f182c90e96070c01f845501f5007e00282f90b2e2a4a00bc18d05ae0c445f1865f002e034a00ac01b002a220400f83d9007601e200fc01b002a22040188be3105a011c06a8851104e202c00f8819000a09a442287e514121b8409d8032802b001400d80d506621f9442288511102202c01d8827004e099c40c8171002a051c5048a8114d21b8401a82190dda03a44d780e3060e1a043528678802b001400d8881101600ec013881901aa2144413817104ce21143f28331002a1b8437386ed0d1226bc172802b105a26dc02c813d006719d435380328057001412983c3076e15a402940159102094c022801b110a202c01d802710320354428882704ce21143f28bf104fa04e409e8a5f00561a9c4168015006700143768a0d00a10056002861d0efa1d3423482670e361d443d48643002a015c01a8a6d14321bbc37d82bf058200cc05c80c915260df41c484870931015e00286830e3205c40b1889f0152266c298838d11ce0df4097877480a300140b886ed0e76230404c87c906fa11e424784e8809f074407580508077001418b82a500060192015c311076e00ac05d4027800a0354157804104b2009c29d84231515009e00280d5055e010412c83510a761054055401f855e007a00dc86d000a009c00d827f01aa202c21387e5108a21441208875170a0df4240888100d2034416b831f180e20b40a3826905fe00ec2c78acd0e02013438d89e5009e09a40b0867506021a6a027c00502d612c403a404d800a1cec4608bf70bba2afa01dc005031a0f540688031000603540ed8a3302ee12142e883d100be103c0e3812b01f1009e436880b000a035421387e5108a221442888750c2e0df424088e90b3a166c234895d094a2c1c0858105037d0096027815500d9006e43680051016035403880050036202c01280d50fca21144288827103201a413382d7063e20b40a382fd14d61bbc37986fb0d12268c01a8160804b001406a82af003e214401d886c803f001406a8335008200c406882590baa0efc29a401b800a035400d87e5108a22144288827103227bc0b887a9032e1cec460838e803721b400280d510160abc00f8595110a2144413861713de0f843d4801b11e2092c1048848803f001440582af01aa0cd40208259003e221441389ef0f5223c401282e1105a01140ac81b10dbe14d45c84025904e03544288885108a1f9419a825900820abc1db89ef0f661d643d486ed04ce111c09c81410356))) (q (ReplayFast.packedGroup 4 0x4341738be913da1c240b986e3029e09f2000c00300160024442818d048622041ce80d1006207746038471009210540bd8543010601040008789058e071422d845307da124402e825f00590006001800b00122214121888101a2301c018818d009210542a1817b03ba0e7429c81d903ae016c03783d90001002e00180f48013000c42287e5106200240438003000e20c442287e5001209042198851001600141be8201160e256c00787a90f6a230438886eb021e22d434d82050ce9003e1f0854916262bc43958b0d0e2e1c2c38f81ba801b00141f0801c8013001c004800d0866000c0038005048620c40638269105a099c413832107b217841328851084e21d41be808f02ce0a842d08093064d00360018007000a20c442287e508662144086800b04aa0df423d8483001a1ed438882f5043e2fe2006c469021a098c3208619019e0fdc3ab89ce80170ec40034009866a002c004810d0fca211415682410082099c11588a10de209f409c814118ea074c341804f088215441c1807b01ca086a004c005000e002c0048335008a0434156800d0482010412781b9022e05644668025012a022c0e9806d105a1d2c011804f0bea02fc061808101261f8c17282d3037a1d6c03380430359002e00188308013000c1214007800e00bc40540078fe6) (q (ReplayFast.packedGroup 2 0x16442ae84610e561c5c006800700160ec2004c003000e0014000800b001221144188433021a21440078af704661c3438787350eb230f423b81030b220ee423081a8801f000c0058009110a20c442287e510320904008800f105900460ac81cb00161abc16c8c0708e203640c2857f049a0152007c00504ce) (ReplayFast.packedGroup 1 0x2000c11f4001800e10bc00380050006002c418810d000200241168845086621445fc83e10e161c34387871f0e6a1d642e184770206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h108 h122 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R Z3952 u12 12),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,(R u71 Z1158 71),(R u121 Z2100 121),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z369 71),(R Z4162 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1363 u28 28) u59 59),Z2388,Z3325⟩,⟨Z758,Z1569,Z2676,Z3596⟩,⟨Z948,Z1814,Z2796,Z3820⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4034,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1189,(R u108 Z2203 108),(R u57 Z3117 57)⟩,⟨Z529,Z1393,(R (R Z2461 u44 44) u64 64),Z3388⟩,⟨Z811,Z1592,Z2692,Z3656⟩,⟨Z999,(R u101 Z1891 101),Z2830,Z3854⟩⟩,⟨⟨⟨Z183,Z4095,Z183,Z183⟩,Z1209,Z2276,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z638,(R Z1470 u30 30),Z2541,Z3501⟩,⟨(R u26 Z869 26),Z1634,(R u101 Z2742 101),Z3721⟩,⟨Z1056,(R u101 Z1934 101),(R Z2883 u64 64),Z3885⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1231,(R u14 Z2333 14),(R Z3237 u59 59)⟩,⟨(R u7 Z719 7),(R (R Z1551 u78 78) u90 90),Z2594,Z3563⟩,⟨(R Z912 u90 90),(R u101 (R u65 Z1703 65) 101),Z2771,Z3776⟩,⟨Z1123,Z2028,(R u57 Z2928 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3956 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),(R u108 Z2144 108),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z427 65),Z4167,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1367 u59 59),Z2411,Z3335⟩,⟨(R u14 Z772 14),Z1579,Z2680,Z3615⟩,⟨Z961,Z1825,Z2802,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4056 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1195,(R u108 Z2255 108),(R u121 Z3132 121)⟩,⟨Z541,Z1428,(R u57 Z2490 57),Z3425⟩,⟨(R u65 Z840 65),Z1598,Z2697,Z3663⟩,⟨Z1017,(R u101 Z1901 101),Z2836,Z3873⟩⟩,⟨⟨⟨Z189,Z4102,Z189,Z189⟩,Z1217,Z2299,Z3194⟩,⟨(R u14 (R u10 Z653 10) 14),Z1494,(R (R Z2563 u52 52) u58 58),Z3510⟩,⟨Z877,Z1653,Z2755,Z3737⟩,⟨(R Z1072 u69 69),(R u101 Z1939 101),Z2892,Z3900⟩⟩,⟨⟨⟨Z334,(R Z4135 u42 42),Z334,Z334⟩,(R u57 (R u26 Z1242 26) 57),(R u14 Z2345 14),(R Z3260 u128 128)⟩,⟨Z728,Z1555,(R (R Z2619 u52 52) u59 59),Z3569⟩,⟨Z919,(R (R Z1734 u2 2) u42 42),Z2778,Z3783⟩,⟨Z1127,Z2052,(R u121 Z2937 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1174 71),(R (R Z2168 u74 74) u122 122),(R u108 Z3098 108)⟩,⟨(R Z436 u74 74),Z1379,Z2430,Z3352⟩,⟨Z790,Z1583,Z2684,Z3619⟩,⟨Z969,(R (R Z1844 u44 44) u52 52),Z2807,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4076 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1199,(R u108 Z2263 108),(R u121 Z3142 121)⟩,⟨(R u108 Z581 108),Z1438,(R u57 Z2503 57),Z3458⟩,⟨(R u65 Z849 65),Z1606,(R u37 Z2703 37),Z3670⟩,⟨Z1021,(R u37 Z1907 37),Z2850,Z3877⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z4111 u60 60),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1222,(R u101 Z2313 101),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u14 (R u10 Z665 10) 14),Z1498,Z2574,Z3528⟩,⟨Z891,(R Z1657 u128 128),Z2762,Z3758⟩,⟨(R Z1098 u30 30),(R u101 (R u71 Z1988 71) 101),(R Z2909 u128 128),Z3916⟩⟩,⟨⟨⟨Z360,(R Z4139 u42 42),Z360,Z360⟩,(R u121 Z1274 121),Z2372,Z3317⟩,⟨(R u71 Z740 71),Z1559,Z2641,Z3575⟩,⟨Z926,Z1755,Z2784,Z3789⟩,⟨(R u7 Z1139 7),Z2057,(R u121 Z2941 121),(R Z3944 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3996 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1183,(R (R Z2193 u44 44) u59 59),(R u57 Z3110 57)⟩,⟨(R (R Z515 u9 9) u12 12),Z1389,(R Z2457 u44 44),Z3382⟩,⟨Z803,Z1588,Z2688,Z3641⟩,⟨(R (R Z992 u28 28) u52 52),(R u37 Z1876 37),Z2815,Z3833⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R Z4086 u42 42),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1203,(R u108 Z2268 108),(R u121 Z3150 121)⟩,⟨(R u14 Z602 14),(R Z1444 u90 90),(R u121 Z2525 121),Z3483⟩,⟨Z864,(R (R Z1630 u30 30) u64 64),(R u101 Z2732 101),Z3703⟩,⟨Z1032,(R u37 Z1913 37),Z2859,Z3881⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4121,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1226,(R u101 Z2322 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u7 Z707 7),Z1535,(R Z2589 u122 122),Z3543⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),Z2767,Z3762⟩,⟨Z1107,Z2011,(R u57 Z2924 57),Z3923⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4150 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1280 121),Z2382,Z3321⟩,⟨(R u71 Z748 71),Z1564,Z2645,Z3589⟩,⟨Z940,Z1760,Z2791,Z3809⟩,⟨(R u7 Z1146 7),(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122),(R Z3948 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3953 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1161 71),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z370 71),Z4163,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1364 u28 28) u59 59),Z2389,Z3327⟩,⟨(R u14 Z761 14),Z1571,Z2677,Z3610⟩,⟨Z950,Z1817,Z2797,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1191,Z2222,(R u57 Z3118 57)⟩,⟨Z535,Z1425,(R u108 Z2466 108),Z3390⟩,⟨(R u1 Z814 1),Z1594,Z2693,Z3658⟩,⟨Z1000,(R u101 Z1892 101),Z2832,Z3861⟩⟩,⟨⟨⟨Z184,Z4096,Z184,Z184⟩,Z1210,(R u37 Z2285 37),(R (R Z3183 u30 30) u58 58)⟩,⟨Z644,(R Z1471 u30 30),Z2548,Z3505⟩,⟨Z871,Z1635,Z2748,Z3722⟩,⟨Z1058,(R u101 Z1936 101),(R (R Z2884 u52 52) u64 64),Z3886⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4132 u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1232,(R u14 Z2339 14),Z3251⟩,⟨(R u7 Z722 7),(R (R Z1552 u78 78) u90 90),(R (R Z2615 u52 52) u59 59),Z3564⟩,⟨(R Z915 u90 90),(R u101 (R u65 Z1704 65) 101),Z2772,Z3778⟩,⟨Z1124,Z2029,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3957 u12 12) u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1169 71),(R u108 Z2145 108),(R u121 Z3040 121)⟩,⟨(R u65 Z428 65),Z1372,Z2420,Z3337⟩,⟨(R u14 Z773 14),Z1580,Z2681,Z3616⟩,⟨Z964,(R (R Z1839 u44 44) u52 52),Z2803,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1196,(R u108 Z2259 108),(R u121 Z3136 121)⟩,⟨Z545,Z1429,(R u57 Z2493 57),Z3427⟩,⟨(R u65 Z843 65),Z1600,Z2698,Z3665⟩,⟨Z1018,(R u101 (R Z1904 u69 69) 101),Z2837,Z3874⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4105 u42 42),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1219,(R u101 Z2304 101),Z3204⟩,⟨(R u14 Z656 14),Z1495,(R (R Z2565 u52 52) u58 58),Z3512⟩,⟨(R u26 Z879 26),(R Z1654 u128 128),Z2757,Z3739⟩,⟨(R Z1073 u69 69),(R u37 (R u7 Z1962 7) 37),(R Z2906 u128 128),Z3905⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4136 u42 42),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 (R u26 Z1244 26) 57),(R u14 Z2349 14),(R Z3261 u128 128)⟩,⟨(R u71 Z733 71),Z1556,(R Z2620 u59 59),Z3570⟩,⟨Z921,(R (R Z1737 u2 2) u42 42),Z2780,Z3784⟩,⟨Z1128,Z2053,(R u121 Z2938 121),(R Z3940 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1175 71),Z2170,(R (R Z3100 u122 122) u128 128)⟩,⟨Z493,Z1381,Z2433,Z3353⟩,⟨Z791,Z1584,Z2685,Z3620⟩,⟨Z970,(R u108 Z1852 108),Z2808,Z3830⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,Z1200,(R u108 Z2264 108),(R u121 Z3143 121)⟩,⟨(R u108 Z590 108),Z1439,(R u121 Z2516 121),Z3467⟩,⟨(R u65 Z851 65),(R (R Z1627 u28 28) u30 30),(R u37 Z2716 37),Z3674⟩,⟨Z1022,(R u37 Z1908 37),Z2855,Z3878⟩⟩,⟨⟨⟨Z285,Z4112,Z285,Z285⟩,Z1223,(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨(R u14 (R u10 Z670 10) 14),Z1499,Z2579,Z3530⟩,⟨Z894,(R Z1658 u128 128),Z2764,Z3759⟩,⟨(R Z1101 u30 30),(R u101 (R u71 Z1997 71) 101),(R Z2910 u128 128),Z3920⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4141,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1276 121),(R Z2377 u78 78),Z3318⟩,⟨(R u71 Z742 71),Z1560,Z2642,Z3577⟩,⟨Z932,Z1756,Z2786,Z3791⟩,⟨(R u7 Z1141 7),Z2058,(R u121 Z2942 121),(R Z3945 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4001,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1184,(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨Z520,Z1390,(R (R Z2458 u44 44) u64 64),Z3384⟩,⟨(R Z806 u78 78),Z1589,Z2689,Z3652⟩,⟨(R (R Z994 u28 28) u52 52),(R u37 Z1885 37),Z2817,Z3835⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4088,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1204,(R u108 Z2269 108),Z3158⟩,⟨(R u14 Z609 14),Z1447,(R u121 Z2529 121),Z3486⟩,⟨Z865,(R (R Z1631 u28 28) u64 64),(R u101 Z2736 101),Z3716⟩,⟨(R Z1046 u5 5),Z1931,(R (R Z2880 u52 52) u64 64),Z3882⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4125,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1227,Z2325,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u7 Z710 7),Z1541,(R Z2591 u122 122),Z3545⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),Z2768,Z3763⟩,⟨Z1117,Z2022,(R u57 Z2925 57),Z3924⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4154,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1282 u90 90),Z2383,Z3322⟩,⟨(R u71 Z749 71),Z1565,Z2646,Z3591⟩,⟨Z943,Z1761,Z2792,Z3810⟩,⟨(R u7 Z1148 7),(R (R Z2086 u9 9) u42 42),(R u121 Z3026 121),(R Z3949 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3954 u12 12),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1163 71),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨⟨Z386,(R Z4165 u60 60),Z386,Z386⟩,(R (R Z1365 u28 28) u59 59),Z2392,Z3328⟩,⟨(R u14 Z762 14),Z1572,Z2678,Z3613⟩,⟨Z952,Z1818,Z2798,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4041 u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,(R u108 Z2252 108),(R u57 Z3123 57)⟩,⟨Z538,Z1426,(R u108 Z2472 108),Z3397⟩,⟨(R u1 Z821 1),Z1595,Z2694,Z3660⟩,⟨Z1002,(R u101 Z1898 101),Z2833,Z3866⟩⟩,⟨⟨⟨Z186,(R Z4097 u60 60),Z186,Z186⟩,Z1213,(R u37 Z2290 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R (R Z647 u69 69) u78 78),(R Z1472 u30 30),Z2560,Z3508⟩,⟨(R u26 Z873 26),Z1637,Z2753,Z3724⟩,⟨Z1064,(R u101 Z1937 101),(R (R Z2885 u52 52) u64 64),(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4133 u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1235,Z2343,(R Z3258 u128 128)⟩,⟨(R u7 Z723 7),Z1553,(R (R Z2616 u52 52) u59 59),Z3566⟩,⟨(R Z916 u90 90),Z1712,Z2773,Z3780⟩,⟨Z1125,Z2031,(R u121 Z2935 121),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1171 71),Z2148,(R u121 Z3041 121)⟩,⟨(R u65 Z430 65),Z1375,Z2424,Z3339⟩,⟨(R u14 Z774 14),Z1581,Z2682,Z3617⟩,⟨Z966,(R (R Z1842 u44 44) u52 52),Z2804,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4062 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1197,(R u108 Z2261 108),(R u121 Z3137 121)⟩,⟨Z577,Z1430,(R u57 Z2497 57),Z3443⟩,⟨(R u65 Z845 65),Z1603,Z2699,Z3666⟩,⟨Z1019,Z1905,Z2841,Z3875⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4108,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1220,(R u101 Z2310 101),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u14 (R u10 Z657 10) 14),Z1496,(R (R Z2567 u52 52) u58 58),Z3515⟩,⟨(R u26 Z882 26),(R Z1655 u128 128),Z2758,Z3753⟩,⟨(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R Z2907 u128 128),Z3914⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4137 u42 42) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),Z2361,(R Z3262 u128 128)⟩,⟨(R u71 Z736 71),Z1557,Z2624,Z3572⟩,⟨Z922,Z1752,Z2781,Z3786⟩,⟨(R u7 Z1135 7),Z2054,(R u121 Z2939 121),(R Z3941 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3989,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1177,Z2188,Z3105⟩,⟨Z512,Z1384,Z2435,Z3357⟩,⟨Z801,Z1585,Z2686,Z3632⟩,⟨Z973,Z1867,Z2811,Z3831⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,Z1201,(R u108 Z2265 108),(R u121 Z3144 121)⟩,⟨(R Z593 u74 74),Z1440,(R u121 Z2519 121),Z3477⟩,⟨(R u65 Z854 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2722,Z3675⟩,⟨Z1025,(R u37 Z1911 37),Z2856,Z3879⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z4114 u42 42),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1224,(R u101 Z2317 101),(R (R Z3210 u122 122) u128 128)⟩,⟨(R (R u14 Z676 14) u30 30),Z1528,Z2586,Z3531⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2765,Z3760⟩,⟨(R Z1102 u30 30),(R u101 (R u71 Z1999 71) 101),(R Z2911 u128 128),(R Z3921 u42 42)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4144 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1277 121),(R Z2378 u78 78),Z3319⟩,⟨(R u71 Z745 71),Z1562,Z2643,Z3578⟩,⟨Z935,Z1758,Z2788,Z3792⟩,⟨(R u7 Z1143 7),Z2059,(R u121 Z2943 121),(R Z3946 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4008 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1186,(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨Z522,Z1391,(R Z2459 u64 64),Z3385⟩,⟨(R Z807 u78 78),Z1590,Z2690,Z3653⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),Z2824,Z3837⟩⟩,⟨⟨⟨Z179,Z4091,Z179,Z179⟩,Z1205,(R u108 Z2270 108),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R Z625 u5 5) u9 9),(R Z1468 u30 30),(R u121 Z2532 121),Z3488⟩,⟨(R u26 Z866 26),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2738 101),Z3718⟩,⟨Z1051,(R u101 Z1932 101),(R (R Z2881 u52 52) u64 64),Z3883⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4126 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1228,Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u7 Z713 7),(R (R Z1547 u78 78) u90 90),(R Z2592 u122 122),Z3546⟩,⟨Z909,(R u101 (R u65 Z1692 65) 101),Z2769,Z3764⟩,⟨Z1120,Z2025,(R u57 Z2926 57),Z3927⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4155 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2385,Z3323⟩,⟨(R u71 Z751 71),Z1566,Z2674,Z3593⟩,⟨Z945,Z1773,Z2793,Z3813⟩,⟨(R u7 Z1149 7),(R u121 Z2093 121),(R u121 Z3027 121),(R Z3950 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3955 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1165 71),Z2112,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z424 65),(R Z4166 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1366 u28 28) u59 59),Z2408,Z3333⟩,⟨Z768,Z1577,Z2679,Z3614⟩,⟨Z958,Z1819,Z2799,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4047 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1194,(R u108 Z2253 108),(R u57 Z3124 57)⟩,⟨Z540,Z1427,Z2488,Z3424⟩,⟨Z833,Z1597,Z2696,Z3661⟩,⟨Z1012,(R u101 Z1899 101),Z2834,Z3868⟩⟩,⟨⟨⟨Z187,(R Z4098 u60 60),Z187,Z187⟩,Z1215,(R u37 Z2291 37),Z3192⟩,⟨(R (R Z649 u69 69) u78 78),Z1475,(R (R Z2562 u52 52) u58 58),Z3509⟩,⟨(R u26 Z875 26),Z1643,Z2754,Z3733⟩,⟨(R Z1070 u69 69),(R u101 Z1938 101),Z2886,(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4134 u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u14 Z2344 14),(R Z3259 u128 128)⟩,⟨(R u7 Z725 7),Z1554,(R (R Z2618 u52 52) u59 59),Z3568⟩,⟨Z917,Z1724,Z2776,Z3782⟩,⟨Z1126,Z2049,(R u121 Z2936 121),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3959 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1172 71),(R u108 Z2154 108),(R u108 Z3086 108)⟩,⟨(R u65 Z431 65),Z1378,Z2427,Z3351⟩,⟨Z778,Z1582,Z2683,Z3618⟩,⟨Z967,(R (R Z1843 u44 44) u52 52),Z2806,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4070 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1198,(R u108 Z2262 108),(R u121 Z3138 121)⟩,⟨(R u108 Z579 108),Z1437,(R u57 Z2499 57),Z3456⟩,⟨(R u65 Z847 65),Z1605,Z2700,Z3668⟩,⟨Z1020,(R u37 Z1906 37),Z2843,Z3876⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4110,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1221,(R u101 Z2311 101),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u14 (R u10 Z659 10) 14),Z1497,Z2568,Z3524⟩,⟨(R Z887 u2 2),(R Z1656 u128 128),Z2760,Z3756⟩,⟨Z1076,(R u37 (R u7 Z1974 7) 37),Z2908,Z3915⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4138 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1253 57),Z2367,Z3263⟩,⟨(R u71 Z739 71),Z1558,Z2627,Z3574⟩,⟨Z924,Z1754,Z2783,Z3787⟩,⟨(R u7 Z1137 7),Z2056,(R u121 Z2940 121),(R Z3943 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3990 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R (R Z2191 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨(R (R Z514 u9 9) u12 12),Z1388,(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨Z802,Z1586,Z2687,Z3635⟩,⟨Z976,(R u37 Z1875 37),Z2813,Z3832⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R Z4085 u42 42),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1202,(R u108 Z2266 108),(R u121 Z3149 121)⟩,⟨Z599,(R Z1441 u90 90),(R u121 Z2523 121),Z3479⟩,⟨Z859,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2729 101),Z3699⟩,⟨Z1028,(R u37 Z1912 37),Z2858,Z3880⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4115 u42 42),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1225,(R u101 Z2320 101),Z3211⟩,⟨Z705,Z1530,(R Z2588 u122 122),Z3534⟩,⟨Z902,(R u37 (R u1 Z1672 1) 37),Z2766,Z3761⟩,⟨Z1104,(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57),(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4145,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1279 121),(R Z2381 u78 78),Z3320⟩,⟨(R u71 Z746 71),Z1563,Z2644,Z3579⟩,⟨Z938,Z1759,Z2790,Z3805⟩,⟨(R u7 Z1145 7),Z2064,(R u121 Z2944 121),(R Z3947 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4014 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R u108 Z2201 108),(R u57 Z3116 57)⟩,⟨Z525,Z1392,(R (R Z2460 u44 44) u64 64),Z3386⟩,⟨(R Z810 u78 78),Z1591,Z2691,Z3654⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 Z1890 101),Z2829,Z3840⟩⟩,⟨⟨⟨Z181,Z4092,Z181,Z181⟩,Z1206,(R u108 Z2274 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z637,(R Z1469 u30 30),Z2537,Z3500⟩,⟨Z868,Z1633,(R u101 Z2740 101),Z3719⟩,⟨Z1054,(R u101 Z1933 101),(R Z2882 u52 52),Z3884⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4127 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1229,Z2332,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u7 Z714 7),(R (R Z1549 u78 78) u90 90),(R Z2593 u122 122),Z3550⟩,⟨(R Z911 u90 90),(R u101 (R u65 Z1698 65) 101),Z2770,Z3775⟩,⟨Z1122,Z2026,(R u57 Z2927 57),Z3928⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4159 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,Z2386,Z3324⟩,⟨Z754,Z1568,Z2675,Z3594⟩,⟨Z947,Z1813,Z2794,Z3816⟩,⟨Z1151,(R u121 Z2096 121),(R u121 Z3028 121),(R (R Z3951 u12 12) u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
