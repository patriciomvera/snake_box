import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2376014 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12819226795) (lf 1062975421309026468) (lf 125355600674856)) (node (lf 1220629) (lf 1396146124410372118) (lf 1657385143260479568) (lf 1220629)) (node (lf 10805829787) (lf 1441187618913386528) (lf 3482023) (lf 10805829787)) (node (lf 99517413499013) (lf 5973286937) (lf 3359063) (lf 99517413499013))) (node (node (lf 7231862348606289805445) (lf 4362477609) (lf 1908905) (lf 125356540198966)) (node (lf 1237015) (lf 35738222026805) (lf 17248887001) (lf 1237015)) (node (lf 35736342700049) (lf 21878079559) (lf 3277083) (lf 35736342700049)) (node (lf 12282290339) (lf 68725987057755) (lf 3424613) (lf 12282290339))) (node (node (lf 24740957921293) (lf 3557187603) (lf 1941613) (lf 138553498501216)) (node (lf 10330573015638421438472) (lf 68723570810925) (lf 16980598971) (lf 10330573015638421438472)) (node (lf 8264866511433774596240) (lf 1925339) (lf 3391797) (lf 8264866511433774596240)) (node (lf 1044931881915957384) (lf 1008927827197264028) (lf 3375485) (lf 1044931881915957384))) (node (node (lf 3288473609) (lf 11363464594523139899412) (lf 139104127639725) (lf 3288473609)) (node (lf 120409073885339) (lf 106115691405495) (lf 210014909087838) (lf 120409073885339)) (node (lf 55528357437477) (lf 53331750363153) (lf 3440961) (lf 55528357437477)) (node (lf 97318390292621) (lf 9445746397716005191840) (lf 102264782405656) (lf 97318390292621)))) (node (node (node (lf 10872832132) (lf 16040583343) (lf 127558517047462) (lf 123156845821996)) (node (lf 29139004497941) (lf 100617260679318) (lf 1007715) (lf 29139004497941)) (node (lf 12819095707) (lf 140750441922720) (lf 3178765) (lf 12819095707)) (node (lf 6641602578041397330052) (lf 14564270233) (lf 3359067) (lf 6641602578041397330052))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 128108474212521) (lf 138550948364346)) (node (lf 3691192343) (lf 33539064504365) (lf 1900760) (lf 3691192343)) (node (lf 87045020344130017658339344) (lf 40136939708425) (lf 3375401) (lf 87045020344130017658339344)) (node (lf 26940786663461) (lf 53332555702301) (lf 3375473) (lf 26940786663461))) (node (node (lf 95118293049477) (lf 12282405043) (lf 59930565189677) (lf 95118293049477)) (node (lf 119307280507017) (lf 35738356244535) (lf 68726792364093) (lf 119307280507017)) (node (lf 2886000675) (lf 5167947789) (lf 3359031) (lf 2886000675)) (node (lf 10994736874783114616866) (lf 794719) (lf 3473789) (lf 10994736874783114616866))) (node (node (lf 11879587985) (lf 11363464594523139899412) (lf 139104127393965) (lf 11879587985)) (node (lf 1286173) (lf 106115691372703) (lf 17249050849) (lf 1286173)) (node (lf 55528894341157) (lf 1728595) (lf 3547567) (lf 55528894341157)) (node (lf 792728653582860428) (lf 6778806307) (lf 125354526933016) (lf 792728653582860428)))) (node (node (node (lf 2483200005) (lf 3288719401) (lf 7047258185) (lf 1474612)) (node (lf 99516071190675) (lf 94905178124558541550665770) (lf 811059) (lf 99516071190675)) (node (lf 35736342749213) (lf 55530236715013) (lf 3260687) (lf 35736342749213)) (node (lf 30239321546787) (lf 6376087579) (lf 3408225) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 7315742763) (lf 125357211287616)) (node (lf 100615985504407) (lf 68723570860077) (lf 8389615723) (lf 100615985504407)) (node (lf 123708011454623) (lf 99135754491495030974873608) (lf 3522857) (lf 123708011454623)) (node (lf 10920940892388331929636) (lf 139103322218715) (lf 3482023) (lf 10920940892388331929636))) (node (node (lf 148437157003280) (lf 12550856883) (lf 8389501005) (lf 148437157003280)) (node (lf 1269787) (lf 4362592303) (lf 1711436585126035516) (lf 1269787)) (node (lf 11476983971) (lf 14832738501) (lf 3506487) (lf 11476983971)) (node (lf 129205167038635) (lf 53332287299617) (lf 3383707) (lf 129205167038635))) (node (node (lf 1543675923) (lf 99517749035156) (lf 909359) (lf 1543675923)) (node (lf 990879889489084564) (lf 864796144030826654) (lf 3162371) (lf 990879889489084564)) (node (lf 99517413499043) (lf 14631461010) (lf 3227975) (lf 99517413499043)) (node (lf 1062946280693858444) (lf 15772442787) (lf 102265050841116) (lf 1062946280693858444)))) (node (node (node (lf 11074117765) (lf 3288703017) (lf 1908965) (lf 102266795671606)) (node (lf 99516071190661) (lf 1126004372998078634) (lf 2056403) (lf 99516071190661)) (node (lf 53328528777241) (lf 125358017413317) (lf 3424537) (lf 53328528777241)) (node (lf 100617059377319) (lf 14832853147) (lf 3514795) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 1466419) (lf 15906726059) (lf 1835104)) (node (lf 13745439023113) (lf 68723839311925) (lf 1007707) (lf 13745439023113)) (node (lf 123705863938193) (lf 119310502125705) (lf 3391789) (lf 123705863938193)) (node (lf 10920940892388331913224) (lf 123709890863261) (lf 3252619) (lf 10920940892388331913224))) (node (node (lf 11678236816) (lf 12550824083) (lf 68726792429613) (lf 11678236816)) (node (lf 10404368998033204142098) (lf 4228341807) (lf 139105000063196) (lf 10404368998033204142098)) (node (lf 55528088969251) (lf 15906480269) (lf 3522875) (lf 55528088969251)) (node (lf 1417261) (lf 12986944728738332016672) (lf 3539327) (lf 1417261))) (node (node (lf 14161191059) (lf 34638307680279) (lf 7449976937) (lf 14161191059)) (node (lf 4228128799) (lf 11806208975238779502624) (lf 3285391) (lf 4228128799)) (node (lf 95119098552453) (lf 1540282755513368598) (lf 3195211) (lf 95119098552453)) (node (lf 11879702695) (lf 130307766132901) (lf 100066832859176) (lf 11879702695))))) (node (node (node (node (lf 1204357) (lf 16040452267) (lf 15638225063) (lf 102266124582956)) (node (lf 15944596496403) (lf 1396149973036613654) (lf 1657385143260479536) (lf 15944596496403)) (node (lf 10805829783) (lf 141300197744817) (lf 3547567) (lf 10805829783)) (node (lf 125906229502117) (lf 53332287234073) (lf 3424599) (lf 125906229502117))) (node (node (lf 1122313) (lf 3288670225) (lf 15638012073) (lf 105565599039546)) (node (lf 30238247673875) (lf 35738222026797) (lf 17181769944) (lf 30238247673875)) (node (lf 53328528744465) (lf 1638599) (lf 3326235) (lf 53328528744465)) (node (lf 12282355879) (lf 53332555816989) (lf 3457381) (lf 12282355879))) (node (node (lf 9887797112474236461060) (lf 3959873587) (lf 7315742821) (lf 9887797112474236461060)) (node (lf 84122774184073) (lf 68723570810909) (lf 16846250171) (lf 84122774184073)) (node (lf 1335331) (lf 15705260236) (lf 3424565) (lf 1335331)) (node (lf 1044931881915941000) (lf 1826911) (lf 3391869) (lf 1044931881915941000))) (node (node (lf 5435957257) (lf 1387141674136125476) (lf 139104127590605) (lf 5435957257)) (node (lf 120409073868947) (lf 106115691405487) (lf 210014909087806) (lf 120409073868947)) (node (lf 29139809902597) (lf 6510223377) (lf 3473729) (lf 29139809902597)) (node (lf 130303739125925) (lf 9445746397716005126304) (lf 105563317338136) (lf 130303739125925)))) (node (node (node (lf 1089541) (lf 8781505959783715651750) (lf 130857454583974) (lf 138550008840236)) (node (lf 29138736029701) (lf 104465886920854) (lf 1007699) (lf 29138736029701)) (node (lf 14966579355) (lf 140750441808032) (lf 3162383) (lf 14966579355)) (node (lf 8412490009117514285188) (lf 123159866572952) (lf 3277149) (lf 8412490009117514285188))) (node (node (lf 40134926016521) (lf 106114751783081) (lf 15638012073) (lf 109964048269376)) (node (lf 3691175955) (lf 33539064504349) (lf 17181769944) (lf 3691175955)) (node (lf 88521357631641) (lf 44535120437257) (lf 3408169) (lf 88521357631641)) (node (lf 26940786663433) (lf 68725987057693) (lf 3408241) (lf 26940786663433))) (node (node (lf 112711552966797) (lf 12550840499) (lf 8389501029) (lf 112711552966797)) (node (lf 119307817394325) (lf 4362592315) (lf 1711436586065690716) (lf 119307817394325)) (node (lf 11208532131) (lf 7315628109) (lf 3408183) (lf 11208532131)) (node (lf 10994736881380318601250) (lf 6510338079) (lf 3506557) (lf 10994736881380318601250))) (node (node (lf 14027071633) (lf 1387141674136010772) (lf 1067481769849749676) (lf 14027071633)) (node (lf 121506840682651) (lf 105015911309487) (lf 17249050817) (lf 121506840682651)) (node (lf 55528894275589) (lf 745555) (lf 3178821) (lf 55528894275589)) (node (lf 1062946280693907620) (lf 1876195) (lf 138548666662936) (lf 1062946280693907620)))) (node (node (node (lf 4630683653) (lf 4362477615) (lf 7047258153) (lf 123157382692916)) (node (lf 99516339626131) (lf 94905178124558541550665754) (lf 679987) (lf 99516339626131)) (node (lf 35736342749209) (lf 1459208065542299652) (lf 3178773) (lf 35736342749209)) (node (lf 30239724216359) (lf 104576584825608357357961242) (lf 3440993) (lf 30239724216359))) (node (node (lf 110511187370117) (lf 106114751733905) (lf 7449960547) (lf 1638472)) (node (lf 86871620378770) (lf 68723570860061) (lf 8389615707) (lf 86871620378770)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 3244331) (lf 88521223381137)) (node (lf 89464347790445215167578120) (lf 123709890977949) (lf 3506545) (lf 89464347790445215167578120))) (node (node (lf 1302673) (lf 12282388643) (lf 8389500973) (lf 1302673)) (node (lf 32437673631771) (lf 4362592287) (lf 141304224653533) (lf 32437673631771)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 3522871) (lf 8338730055520019054755)) (node (lf 129205167022243) (lf 12986944728738600517712) (lf 3408255) (lf 129205167022243))) (node (node (lf 1812127763) (lf 99517749035156) (lf 7449960495) (lf 1812127763)) (node (lf 990879889489084556) (lf 860289795624386718) (lf 3195139) (lf 990879889489084556)) (node (lf 125905692565667) (lf 1540282755513466950) (lf 3408201) (lf 125905692565667)) (node (lf 3288719403) (lf 13134568226422340206628) (lf 1277980) (lf 3288719403)))) (node (node (node (lf 11074183301) (lf 4362477613) (lf 15638241481) (lf 109963377180726)) (node (lf 99516339626117) (lf 1126004372998078618) (lf 2056371) (lf 99516339626117)) (node (lf 35736342732817) (lf 112163609419908) (lf 3473689) (lf 35736342732817)) (node (lf 11745435815) (lf 14967070875) (lf 3539297) (lf 11745435815))) (node (node (lf 110512261177481) (lf 3691421747) (lf 16846282987) (lf 1867876)) (node (lf 10330573015638421454868) (lf 68723839311917) (lf 1007675) (lf 10330573015638421454868)) (node (lf 123708011454621) (lf 8560262142083443753096) (lf 3457325) (lf 123708011454621)) (node (lf 128104447385737) (lf 139103322218653) (lf 3449251) (lf 128104447385737))) (node (node (lf 1187857) (lf 1482805) (lf 59930162339885) (lf 1187857)) (node (lf 87421711769747) (lf 4228341791) (lf 140754468831452) (lf 87421711769747)) (node (lf 55528894275619) (lf 1712209) (lf 3350935) (lf 55528894275619)) (node (lf 90673421238059478307651620) (lf 12986944727638820388896) (lf 85772107743256) (lf 90673421238059478307651620))) (node (node (lf 10403111059) (lf 34638307581975) (lf 7449944145) (lf 10403111059)) (node (lf 6375612447) (lf 1441187619047702576) (lf 3293443) (lf 6375612447)) (node (lf 125905692598437) (lf 1777753) (lf 3244363) (lf 125905692598437)) (node (lf 12819243183) (lf 1062977070778040516) (lf 105564391079976) (lf 12819243183))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 130857454813382) (lf 105564659515436)) (node (lf 29138736029715) (lf 104465887019174) (lf 13577299093589848621104) (lf 29138736029715)) (node (lf 12819112095) (lf 106115624206496) (lf 3383707) (lf 12819112095)) (node (lf 125905692565637) (lf 15101272265) (lf 3490135) (lf 125905692565637))) (node (node (lf 22541666164741) (lf 4362477585) (lf 15638241481) (lf 1523770)) (node (lf 30238650343447) (lf 35738222026781) (lf 2097384) (lf 30238650343447)) (node (lf 53330676293657) (lf 1646665) (lf 3277089) (lf 53330676293657)) (node (lf 819750800968704162) (lf 68725718605853) (lf 3506533) (lf 819750800968704162))) (node (node (lf 95118293082253) (lf 3691405347) (lf 8389501035) (lf 95118293082253)) (node (lf 119307280507029) (lf 68723570745373) (lf 16846119099) (lf 119307280507029)) (node (lf 2617548835) (lf 1679437) (lf 3473717) (lf 2617548835)) (node (lf 32438747504683) (lf 6510338139) (lf 3416479) (lf 32438747504683))) (node (node (lf 10805715085) (lf 1387141674136125460) (lf 139104127590573) (lf 10805715085)) (node (lf 981871590655615122) (lf 106115691405471) (lf 210014908956734) (lf 981871590655615122)) (node (lf 55528894308389) (lf 123159329734856) (lf 3506497) (lf 55528894308389)) (node (lf 130304007577765) (lf 1859683) (lf 1245208) (lf 130304007577765)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 130857051930790) (lf 100067638165556)) (node (lf 10182728842672787832836) (lf 855784546461073558) (lf 1007667) (lf 10182728842672787832836)) (node (lf 12819095703) (lf 1613893) (lf 3211535) (lf 12819095703)) (node (lf 8412526040113556504708) (lf 1794139) (lf 3318163) (lf 8412526040113556504708))) (node (node (lf 40134926082057) (lf 106114751766697) (lf 1925227) (lf 1572928)) (node (lf 3691241495) (lf 68723570860085) (lf 2056315) (lf 3691241495)) (node (lf 106113677910173) (lf 48933166948361) (lf 3424553) (lf 106113677910173)) (node (lf 57727112241161) (lf 12839366271999406604316) (lf 3441009) (lf 57727112241161))) (node (node (lf 253969) (lf 12148170915) (lf 7315693645) (lf 253969)) (node (lf 720660063086346376) (lf 35738356211743) (lf 1711436586065690684) (lf 720660063086346376)) (node (lf 11476967587) (lf 14832771277) (lf 3424567) (lf 11476967587)) (node (lf 102816082665643) (lf 6510338079) (lf 3539325) (lf 102816082665643))) (node (node (lf 7674638256168252833928) (lf 12148162724) (lf 1957999) (lf 7674638256168252833928)) (node (lf 121506572230805) (lf 105015911309471) (lf 17248821441) (lf 121506572230805)) (node (lf 95119098552483) (lf 679955) (lf 3227973) (lf 95119098552483)) (node (lf 1062946280693907596) (lf 1925347) (lf 94568469331996) (lf 1062946280693907596)))) (node (node (node (lf 11074084997) (lf 35737416605737) (lf 57731139051561) (lf 125356405981236)) (node (lf 86321931657349) (lf 138001528610971) (lf 1666398938913718322) (lf 86321931657349)) (node (lf 53330676293663) (lf 125907840344261) (lf 3375385) (lf 53330676293663)) (node (lf 1324083581899038754) (lf 14832853203) (lf 3473761) (lf 1324083581899038754))) (node (node (lf 110512261111941) (lf 797232803100295312) (lf 7449960491) (lf 123158724870216)) (node (lf 1253401) (lf 35738221977645) (lf 8389615675) (lf 1253401)) (node (lf 106113677893785) (lf 119310502125765) (lf 3260715) (lf 106113677893785)) (node (lf 10920940888539839889416) (lf 139103053766813) (lf 3539313) (lf 10920940888539839889416))) (node (node (lf 1433745) (lf 12282388627) (lf 7315497005) (lf 1433745)) (node (lf 32437539397651) (lf 34638576148527) (lf 140754468946156) (lf 32437539397651)) (node (lf 1351717) (lf 15906611405) (lf 3359035) (lf 1351717)) (node (lf 1053937981860438178) (lf 12986944728738600517664) (lf 3441023) (lf 1053937981860438178))) (node (node (lf 10134659219) (lf 12148048020) (lf 16040943791) (lf 10134659219)) (node (lf 990878240020267148) (lf 1581121) (lf 3227907) (lf 990878240020267148)) (node (lf 125906229436579) (lf 1540282755513466902) (lf 3424585) (lf 125906229436579)) (node (lf 7449468971) (lf 13134550210374361710628) (lf 138548935098396) (lf 7449468971)))) (node (node (node (lf 13221666949) (lf 3288702993) (lf 15638241449) (lf 1490998)) (node (lf 702645114753925252) (lf 1126004372998013082) (lf 1859763) (lf 702645114753925252)) (node (lf 53328528777233) (lf 125358017388676) (lf 3522841) (lf 53328528777233)) (node (lf 12282306727) (lf 14698569883) (lf 3375461) (lf 12282306727))) (node (node (lf 756688309946753156) (lf 3959857203) (lf 16040943787) (lf 2064508)) (node (lf 10330573011789929414664) (lf 68723839311901) (lf 16980599019) (lf 10330573011789929414664)) (node (lf 106113677861009) (lf 181426532859980) (lf 3522861) (lf 106113677861009)) (node (lf 1044931881915957412) (lf 139103053652125) (lf 3187075) (lf 1044931881915957412))) (node (node (lf 5435957261) (lf 29140480991253) (lf 139104127639781) (lf 5435957261)) (node (lf 102815008792731) (lf 4228309039) (lf 8255299647) (lf 102815008792731)) (node (lf 29140078370853) (lf 6510223437) (lf 3375425) (lf 29140078370853)) (node (lf 90673421238059478307602444) (lf 123709890961569) (lf 94568200896536) (lf 90673421238059478307602444))) (node (node (lf 14161207443) (lf 1396149973036711974) (lf 7449747505) (lf 14161207443)) (node (lf 2080595991) (lf 1441187619047702560) (lf 3326211) (lf 2080595991)) (node (lf 99517145063557) (lf 6510288969) (lf 3260747) (lf 99517145063557)) (node (lf 16040468655) (lf 1062977070778040484) (lf 109962437656616) (lf 16040468655))))) (node (node (node (node (lf 1335443) (lf 16040452263) (lf 130857454813350) (lf 1409068)) (node (lf 15944596496389) (lf 104465887019158) (lf 1657384043480219696) (lf 15944596496389)) (node (lf 10671579287) (lf 140750441922736) (lf 3178761) (lf 10671579287)) (node (lf 125906229436549) (lf 15101272217) (lf 3539287) (lf 125906229436549))) (node (node (lf 40134925950981) (lf 97318524526761) (lf 15638241449) (lf 123157785346106)) (node (lf 2080579607) (lf 68723839311931) (lf 2097368) (lf 2080579607)) (node (lf 53330676293649) (lf 44535120453701) (lf 3227943) (lf 53330676293649)) (node (lf 1384489) (lf 68725987057741) (lf 3285391) (lf 1384489))) (node (node (lf 112711552868493) (lf 3691405331) (lf 68726792478821) (lf 112711552868493)) (node (lf 119307817394327) (lf 1564735) (lf 2072701) (lf 119307817394327)) (node (lf 2885984291) (lf 6241787981) (lf 3522869) (lf 2885984291)) (node (lf 32438613270563) (lf 6510338139) (lf 3441021) (lf 32438613270563))) (node (node (lf 11879456905) (lf 1387137825643986964) (lf 130307497500845) (lf 11879456905)) (node (lf 981886983952621714) (lf 106115691372719) (lf 210014103650366) (lf 981886983952621714)) (node (lf 55528088969221) (lf 123159329734800) (lf 3522881) (lf 55528088969221)) (node (lf 130303739076749) (lf 7181475939) (lf 123155503644696) (lf 130303739076749)))) (node (node (node (lf 4630618117) (lf 35737416622121) (lf 1908841) (lf 102266661453876)) (node (lf 86321931657363) (lf 1531963) (lf 811091) (lf 86321931657363)) (node (lf 1318945) (lf 55530505183301) (lf 3244303) (lf 1318945)) (node (lf 1368103) (lf 6376104027) (lf 3375457) (lf 1368103))) (node (node (lf 9740205152083120300036) (lf 97318390276241) (lf 7449976939) (lf 123158187999296)) (node (lf 100615582834835) (lf 33539064438813) (lf 1024123) (lf 100615582834835)) (node (lf 106113677910169) (lf 99135164195684672269221896) (lf 3457321) (lf 106113677910169)) (node (lf 10920688686960707141640) (lf 12839492372788972978204) (lf 3457393) (lf 10920688686960707141640))) (node (node (lf 385041) (lf 12148170899) (lf 7315693613) (lf 385041)) (node (lf 7969714099905612644488) (lf 4362592311) (lf 1711436586065559612) (lf 7969714099905612644488)) (node (lf 15235063971) (lf 15906513101) (lf 3473719) (lf 15235063971)) (node (lf 102815948431523) (lf 1843297) (lf 3359103) (lf 102815948431523))) (node (node (lf 1204243) (lf 12148162708) (lf 909419) (lf 1204243)) (node (lf 720662262378037388) (lf 864796144299262110) (lf 141304157438144) (lf 720662262378037388)) (node (lf 99517145063587) (lf 14698569875) (lf 3211591) (lf 99517145063587)) (node (lf 1062944631225090188) (lf 1859747) (lf 98966515908636) (lf 1062944631225090188)))) (node (node (node (lf 13221568645) (lf 26941055115281) (lf 7047028777) (lf 138550545711156)) (node (lf 99516339658901) (lf 855786745484361882) (lf 2056419) (lf 99516339658901)) (node (lf 35736342732825) (lf 125907571875973) (lf 3408153) (lf 35736342732825)) (node (lf 11342766243) (lf 16846135515) (lf 3490145) (lf 11342766243))) (node (node (lf 92919001391241) (lf 864788446912544912) (lf 16040960235) (lf 125357748158536)) (node (lf 18143619768341) (lf 35738221977629) (lf 1007723) (lf 18143619768341)) (node (lf 106113677893777) (lf 128107132035271) (lf 3309867) (lf 106113677893777)) (node (lf 10920940892388331929608) (lf 139103322218701) (lf 3359091) (lf 10920940892388331929608))) (node (node (lf 1433759) (lf 12550824099) (lf 68726792429645) (lf 1433759)) (node (lf 50031738724379) (lf 4228341815) (lf 140754468946140) (lf 50031738724379)) (node (lf 29139809902627) (lf 14832738445) (lf 3391803) (lf 29139809902627)) (node (lf 1053944579064422562) (lf 12986944728738600452128) (lf 3506559) (lf 1053944579064422562))) (node (node (lf 10403094675) (lf 1499191) (lf 16040935598) (lf 10403094675)) (node (lf 990879889489035404) (lf 35738356162593) (lf 3252619) (lf 990879889489035404)) (node (lf 99517413531813) (lf 1540279456575832086) (lf 3457353) (lf 99517413531813)) (node (lf 7449468967) (lf 13134568226422339960868) (lf 98967321215016) (lf 7449468967)))) (node (node (node (lf 13221798021) (lf 35737416572945) (lf 1908937) (lf 123157516910646)) (node (lf 810731505810817156) (lf 1126002723126591642) (lf 137454121795762) (lf 810731505810817156)) (node (lf 53330676293661) (lf 1630279) (lf 3244315) (lf 53330676293661)) (node (lf 11745419427) (lf 1810525) (lf 3391845) (lf 11745419427))) (node (node (lf 1155085) (lf 3557187619) (lf 9224444023324234498218) (lf 125359358771296)) (node (lf 10330573015638421454856) (lf 33538661785629) (lf 16980599003) (lf 10330573015638421454856)) (node (lf 123708011454609) (lf 1925325) (lf 3375413) (lf 123708011454609)) (node (lf 1044928033423917192) (lf 1135030266232520908) (lf 3219847) (lf 1044928033423917192))) (node (node (lf 2214731785) (lf 33538661720085) (lf 130307900350637) (lf 2214731785)) (node (lf 102814874558611) (lf 4228309023) (lf 7449862207) (lf 102814874558611)) (node (lf 24741763391493) (lf 6510223433) (lf 3408193) (lf 24741763391493)) (node (lf 97318390292645) (lf 141302345375905) (lf 98966247473176) (lf 97318390292645))) (node (node (lf 7748434236364146507923) (lf 1396149973036711958) (lf 7315726417) (lf 7748434236364146507923)) (node (lf 6375596059) (lf 1441187619047604256) (lf 3449251) (lf 6375596059)) (node (lf 125905424130181) (lf 6510288921) (lf 3342667) (lf 125905424130181)) (node (lf 11745452199) (lf 1044961022799544484) (lf 1376296) (lf 11745452199))))))
set_option maxRecDepth 524288 in
private def p2376014 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d9e32b80c08ec318942f285ff0c7a18742f986070ec218b43b2c4eb06120c2c0fd82f30ec7014c11a4761855e045c10a82f88ebf090c0c9827c8ebb01140f4475b85c20c1435a80b10e0d1ba611683048ba3073c28f83428b8b08ec2cc82650c8e152a2dfc25904ae00222dec23f048213da176c0dd05da0a5a2ddc229046216c22dcc44b0c0116c6359805901ba0a5a071c399098a038c2d7c257053d166611d827e8b1b08ec13e40e3898a00240718259053d038e07180088b1307441a1458587921d222bcc4b50dd1156e104875a89fb156c27e45238ab6148a000c58d0001149e2dc85268ae316e42b845698b7e15e2279c5bf09e501462de80508a6315a4298453d8ad214f22bac5bb0ae9155e2e285568aef16642c2450f8b6216ba285c5b10aed0e4e2e8858907250146285805089f7143c028400189f6000227ec4fd00011d6e21b84768db3094436c470784a20a1a37cc4610e0d1b5612886d48d83093436046dd84861b72076c0ed0df10a7614e80508eb3090411f816309ed13ce27980008ab315a42ac45558ba21552358c0690d611d5e24883f28eab08bc02c44958ba212523a9c1cf0531147e261829889eb036400084f50a3d0d5e1aa835703d91d46334826a8b4f094426181d10531015602a805305e5144625784ce853b169c2884297853a126c14b474f872e0e6414d474d8792189a2a1c4af0a851b9617482e700b11aae11986aa8a270d7c2434035806a144a2a1c5430dca133a3a5c1cf02a500ee01d81c08e9312bc2724747808a04cc07b44f18b7a13c4000456d8b7215b23a2c0f101de0e541ab83be8aff12d41d584ce867b15fc19e4273849609ca3a1c4ef094d1d060b2841303711cfe05f865706011506060854104c91cf611e82a104c91cee11d82808d5f0a2414382050d5d1ade15686b68e73168c1f942f98592090c17c865d8cba1cba39bc23b0df51cd605280a30ca91c0615387008e670594356c23b04cd199e15686668a5f1ab42974731899a1a1c243472f815209fa35ac231045201622d1c6b50b451c961c187248e330e0c38c451d8896133228cc5bb0a31140e281851c8a1b1434028472d8a820302324c10b01cd141628280a90c91128e20f84a28a031404297470f88d21c3a395c19d05091ca627584a4869b0d3c1a684da8e4f01d4137452d8b7614b2392c35f07b51c8e15287228af715ec19e4723822e0bf2390c0c10e3f14bc2d8851a8e3b0e24254471b831e06c2386c07b0e191c6608c8717805a030238ac387094d1c4e0af81b88e230a8c17d457d8b1613e619e84f90af91c3e02581f08e1b041c073470b862e0ffa384c289050a028416380bb05f2195e32b85188e070aa4381470783a207ba381c23d0cdd05fe0bf87028e0b09241444703837e0ff41ff8353002e0c6a199c41706be0cca365c4b505ae1b2c2664701896a0b2426686ff8cc60bea37ec3f30912133234dc48d0d351a3611d82b50d191a3e092868f099916062e885808df70b0413146f980ee0e6407246f7884e144e0bf81be811b000404684f10b7a144a37ac0b100b11bce0aa82628de30b3c17d45078a0e15522e7c5cf0ba214fa21dc43b093d1bbe03481fd00b11bb611e82a104c51bae25784cc8dd308f415682690dcf19a426646e58b76171a101c43708ee0824101829880c3018402f82fe8dc712ec14846e1891a139236fc20703fa070236ec2d704fd1b6e24684ce8db31b5402c86d781ba0bb414d46d5839a1b522bcc57906791b5617582988da7092413746d1839e0a7a359c2e30d651b3e1e484e48d9b157425d83c90a0a173c27246cb89ca1a0c2e046c98382052c0e146c7885612a2362c69d05fd1b0e1f583fa8d8305c413946bf88ca0ff235ec3010d3a09aa35dc19d037d1ae6257845909991ade25a84ce8a77077429d84cc8d6b16c42e446b385ca0162358c1fb0d5f041402c46ad8a021512255c389095514ee2e485b10a751aae11580588d53121c1fb85ab0b3f17142cf46a782de09b2352c24d04d91a8e12686a182e209b229cc5c50a711a7e127809104dd1a76323855e8b43092c13644ab89d612aa29ac5bb0b41148629085a70a691a6e2db82fa8d33106425146978d06163a34ac051067a14342df85788d270a14144810d016515262a485050aba0bf2348c41909491a3e33183008d1b0b3c32fc65f05f51a2e2b285978b32165a344c3d50b87170c2e285908d0f19842d546858d0616a22dbc4e30b6e173a2a9c5030aa51a0e2e885ce8d030924143467f8982127a33ec3c907a919ee08b83008cf317542a6c5bb0a9919de124819d050a1024205867587da082423b46738baa160e2dd85828b6f17442ae45478a06151a2a0c5410b8a145a283c5d10b8112562db8494805f0144017850b0b7a141a338c3ab07a919be0ae82628cdb0b040b482628cd70594131466989fe171a333c23d04c9075e0f881ed029a075a332c2fd0cc7157c330c5c50b850dbe1b7849e8cbf09f432ec55d0cb717442a446598006001c0c546578b76158232ac00100a213cc2df850c89ef000427ac4f709e9194e1f985450ca316c42d1464f847609922b3c5030acd1936000833d09ea16e42bd44ff89fe150a325c4b5099919262a4827e8c8f17142a042cd815a0f2c1668375092609fa322c35d07520f6a1e2c3a3078a0f52321c21b05f5) (q (ReplayFast.packedGroup 6 0x88413047ad88c60d0a3d5c3eb08111ea608a82fc8aaf0a9c2ab47a385721d9e13686108d7b198c266400d81161af4180800d0ecd07fe0ff87a28f4f05ac133475384ae1d4a3d2c25901be0a6a3d1c15103a91e8611d82cf04fd1e4e0bb85a08deb05dc2fa468784920a12342c6e5050a0a1c0d186f4889311243c94245848a091c279460f89c21a1424046038dd61a1c24145f18a32164a2abc2b905760af430786030be211940c081710aad1e7e124826f0bea05c43bb479d8862116432885c909991c862668687090118a62258165099a19a413142718b021a0c1b9872109c106be12480bf01820284040828904e2063c0aa81ae8a4719a435b443188b218a2103c409080a036610381a480e70a4c0398291052610c406c852306791e6e22982190e611e661378275049e09340c3800884e30924138467b844219ea164c2d705911e5e10a868e8f2b02e4140479387ce18a21f4c57b07d213da107c20f05a20bea3c8c3ef0342101a232c26d04ea093c12684648f1f0b5c271478d843e0484180457d88de138a1d6c57d075903f607e82928f1711442654789849e00220acc3e902b11c4e1f5841b07f9009601287128ebf09f43af827e8f0b048427d4783804a059c0dc477b8ef6101a3c0c12505f91dfe165822105420bea3bec2df05ba14320acc15907e51dee0c7815503610d76243835d06c614323bcc11f05f91dde04984658136002221ac46509b103ee07c80fb09c90d76243848306ba10d23b7c4bb05b211c4271403f807e17fa3b6c46d080d1d960c082748e470a843914761879e0e2a01fc03f0c791d361c283e08cbb0b1c3404443879213821fcc44307ce0fca18ac46f0886120a0ebc31508360fea023c04703ad0aa63428482807f00fc31285e50c3a0fe4308823d0cba12943ba8607055218443ba860702ba086413185450a02098420f86328cbb13ac274862d0c720a84110865c8c5f148431d43f98c4a1794317877507f118be27584e90c5a18e409282cb044218bc17f473d86160c2417486b48e471cf4323855f05960bf2390c31f08da101235fc15d0d791aa616882d309f519e639087408cbb0494317830087f3129412484db09ae17d413784bd097e0fe400d846b03160d64003814b013a0a2438680f288bb11741a1462f8aba1a0c315c4bb05961b3a314c16107e5189e12481b9036e05540c782710512020405080bc8c470a14144810d00ea02ca305c59f07e518161f5841907f917d6124826c8bd7060c13645e3880a102410384768bbf0a8411085de8bc30864227835f0d51177e37686470abe0b2c17d452187d6106435f44f588e213ea21ac46f0ad10f8620f84a8807f00fc31e404d803203da01fc03f04ee013431184eb0eea13d21e1c41f080d0e461e383cd0d290a8e01481230181098601684170371013601f82610099085e01281b48083085c02081dc84c30b5c13082a304ee1d92151c261059218bc151824309761cbc30282190a9e153428785d509ca0f0c1f083e3070a0d6c315878109b50a8e12182a30eed0b2612182a389761cbc2a685d50d9d09863ba81c989d618b20afc46908c20d0a027c19308e209f433c84e2809b09dc2f184eb0eea1d9201fc03f0c7a189411d82a10592013c0e4815f0c0e1c440ae855d04c2196c2aa86830112022c02641c98542177438880a58abe191c337404f854208ec0ec85e5014a057c2f9808904c2058c027415f8592141429f40a58bca076416482a1047603a43ba84e902be12ec2ae865b0aaa1a0c36e858d0dc60a4c27284e3014602940c98191086a0e4406c85210391071e11082fa807f00fc31486170546182c32e85ea809b1b7405181c7009a1de2151c2c9048617ac391876d0be900fe01f876f054617843ba84e90c4e049416782210f090a8e15185df0e471c8c024809b01ed1c8e35185578a6e0022151c2a30ee914de127809304dd0a8e27482c904861cbc164865b0aba057e3be863882170d7434a404f8592090c2f982a50e4612ec2ae865b0aaa1a0c36e877904fa1b8c27180a3009e0644073c4350003000429b81c8807f1d8401f86030bc2183c167821501ce13a431381250f09039e10a84d709b612b425e84bf06860d3c1ac80f701e6024c073810b07c6189c09282ff0aba1a0c3a684e4807f0b243bd85dd0e221574341803f09d21e2201fc2c90e22157434185550cb60a8c12180e909ae136c25684410aae1b7401f807301fa057c0e3477b85921dec27487828ef70b2426b84db095a12f425f877b0cb615342ae85d509ca0f0c1a1834f07c61dfa3c4c5e70f0f12ec367478585fe157432d86830e5e1d3437047838efe157432d877a8f03105c22084868eff1c44304877d824a034611082fe807f0854151855705f603442af80f30a7200fc0ee4557842a0a8c17d82930aae157a388c2150e211dee12182cf0e5d197612182a30592085432e476184ee1d823bcc2d704861b743af827c8edf18942f2876f0be50cce016838306651dd626b84db097a12fc23483428ebf064c3ba44f58c461d9431442d585aa1d7a17cc11705f1071e12184bb0dc60a4c27281c7072213d23bbc4eb09d218ba0e2c1c50ca91dd60c887348ee702a405e85150cb61b723b8c219090d197632e82fa8edf090c164876d8cba1c8a3b5c0a901751da620c83eb06a70ffc1fe83530635) (ReplayFast.packedGroup 6 0x57e00285bf07b6057c31e4477881a107c19141fd883e101c0fe8371093e130c23b43db87b618f2414c1fd08ed0f6e0e781e7098207bc12b814f000a16fc00383da904f191c3308733099602041cf80f68c030ae420981c70abe167c33086fc83cf00142df804b03ce05fa0b6c19702d90fc60f681e9088205541f9433b883e0cea0b9c17307e207ba22fc637082218021f8c45f104d082611d872e840b0c8c20641e7839e00142df8257009601141a186b307e216bc26181090db20bc4102820903ce10fa413c46706851d762d783428c6f104c20b8636833f112c1fb4151829605440cf875d0b6120961c483228d3b0bec34e866a904713541aa84d68db70b5c13e42658c8e198436d82648da3092c13745bf81c213142df86d0887b088c10883908457065c2118153037a101c115843d08ed1fe617182968fe30f243f8426989fe09a229dc45902c214ea3eac123005202fa2d7c4c30b5d147e21c851e8e970b3c31044f78f021f542ae445785721f82223c4af088e1bac267845707421a520abc16302ae13da0b6c25707de05b43a5476d831e1db22f0c1610bc11f0620a87f882170f24085472d87921f022f0c4170bc1174615b872c807f069c01f417f84ae174201ac03502fd20861f581d6903f12542ce481d83a20a7a40dc46109a91ec6054837f0f6115262a4858c8caf195c05d48198ac20bfa0eac2e3053e05340ea47ab833a1eaa214c2e104a20a1201ac42900691eae20e87aa8fa70d7c1c184af08961f4a3bac7750c0d205e1f584050bc60cfc21b8050833309440cc82eb0509204e2cb835c8fa70f243e647cf80f60a1a3c3c2bd06050d861b083d88eab037c07a4311861e0c44326472787921b3c2458372821b0a24086828487b70dc424f40b384aa02ca11bc38306be04641d587cf07b5019e0de8067046d1bde0de801503810d9e0bc81c2820f114c375407b80f6041a0bec34f06cd05be13a826f02de05f43c446bb8b42155a0f9c5f30c7204640f946a7849a1a9a344c2d70f0d190622586028c7f1e7c30346138982204a304c2bb0d7115fe3c386248af318b410d860685ef018c18242ef8c5a13ac31e42698b8e1ae20fdc77d0a1a0f3427241f38c7218f42f983c907561fc20dfc5e506fe18e20a3c12705ee0a440a381f30ca9041e08380b2831b094c0044067837a019c0df4053833a10843dd84a90d7606340fd82ef050a0a2c24e823904a6094420480090c4a0c8c19c83890e9a06fc0e086df016605540bc8053046e13ac37b85f30af2184415585e704d213fc2e3857f0c79179e04485e48af3179c30486410c7e184c044844f0af10bbe21084a903f61eec0ce82090fa610241918339071206fc0e082ef0d2507ee0ce84210fa2101c191849d07121a4a0c6c6bb084212a40ce8003000e09541448285021a1a243e8840706720fac0df81c1031a07ec3aa4689833a01f221dc11f07920af4257830387561a2203ec255050a0824144807d0fa610ec23b42ef84a60944181800905de05e402982368d771c9c0ce824905121084254869301921aec40ac17d02de002219cc33906451c9e124819d0e4e0a22409c24b0535204615c81c6901f122c27046a5805a0e0c0604205840208140a9417582ea1a92406c2af0525004e1208267002613c2120c16504820214133480b86be0f4a1f4c3e707d12026119822b0dca0164058828a8fd31ce435c456b874a1fa21d1c3a3078e0f4a278c4f10ad60c4a0adc15b09ed201e0b283f680c704dc096805880bf018c02f83d8900b140c05e48038476098a400c12506011ffe22586ea8ffb13b409d830a8b8b08ec25780a90e5e17142a5854d011219842ea86eb099e1d24271838f069610bc1d647fb8152140c2a980bf01f21cba3fcc0a9005a0e041af80bf0a2a146c28c865b0a1e164c397848109be0d723fbc193032219523fac2450ef91fce09286cf017e140c2ec41a5840a06923f8c4e50d2e0f52154c2a909c51fbe1228280835308ec2b385470aa606a417d47ed884e12a23f5c42109511fa625984ce8fcf133c266834b074215ea0d4c27d0352098a103c41907d61024103800502960d4a3f2c41909511f8e23684428e5b022408b872d04d51f861358263011616f23efc5bd010a09923abc75704c51f7621384a48fb7122426547d9882605940d844b1888a12c426647d788e211bc34a475984d61d6413246898d12133a3eac6830e911f4e1f684768ce3046433847d18842102a177c20905dd111e22386ea8f9f170c26847cd8996170c1e947bf879e13ba332c39f099d15de2128385095115461d585108a131bac167866487f70aec17d435d86be0f62085c5610b2616b42ea82ff09ce1b3c08a812708e211bc25c869506ba042c1a583d2863715442a685770baa1efa028c60506360fea021c0510a12010a3e5c4b908851f2625c86ce8f8f025c137444d889a1a523e2c3ed093d042e1b1810a8f8702a41bf872f09260dd238cc0890e311f061bf87810aba160434187bf86ea122c36747bd863e0de218dc01f06351eee21084a48d171a2c17f4483889e120a335c23b0cd51ee609282fe8f67121c3d985b48e3f02a438f81b9021e14a429583090cb6167c16383f309221cba3dbc4eb0d211ed627584a68a5f14bc13047b38a6209823d8c11901751c7e0dc871f017d165628585948f5f))) (q (ReplayFast.packedGroup 6 0x46c27d435185a61ea20a3c049001103160a382fa80ff031403f41a189821352062c24904de024404c80c500120684382407f83fe01fa143c40908160fb441441ff833a2094210843e80ff184403f862d0c720dec2ff838903a718cc2f983c9056e047c2d7407f8c72184431685ff00fe189407ec62b0bb2159c3bf407f80fe0ad415c80fc80ff01fc05780fd8c7a181c064c4c104a2001436c80b1008a04cc3a380ef076a0ef406f837109fa0d0a057c3c903b2085431e80af058e031e17d855d0abe1a0c32386e10cdd02be26082510f4a0a6c142829901c215cc0ff407f84a220941c484c7095e074c3038005016201fc05780090aba157c02486830cc2161426782c7073e0a1c06380f68163023c23a40af800a12bc263825100fe00240058049015e0b1c14382850162031c06481a300b203dc02d839f0e9e1aa426783bf0b7a17341a885470de60082057c4af0b0a0bf42e9810f0cc2199407b407f84a202bc06f807f01fa1d120e9c63303a618ec2dbc419102d16be2d785b1902615922d7c221060115ce1b884fc83a7057420a82b903a6116424880fa8ab7085435f454381ee00841de831881fb04cc357407381fa01ca27ec4bd0f890f6e00383da831b12740ce8035031912b600e83fe8933067440441c1833a20240e0447d8e72133223bc13d025e016223ac095001111561be8632828f04540a34035883a00d221fc4090816127433a8284885b047c39143f18c7a0ab431243e78c5a0ae431e4255833a1bdc0c6c255031903ee07d826287b7068434943698c720eec2f9436589ae11841abc3b506850d3e1f5817b07fd0d1e10d88008673194c131433789ae208c26a809f07620d0c23085ec8663169c1a1431b8a86098a176c2ad0c5102ee08780ba85d7104c1f942e387aa0d1c1ec429585960a8417e428d87920c6a123c4eb09a908ce15a8642845704d4374420b810a022c27e420388a613320eac1d5053507f6225814283df026413a41e98f72157432d85810f85079e04b86d283b70ad434d80a505f5054615a845502a1074e15d879c836b0574135417f856e1de20b9c24b0f8d05b612186da82bf05940da415385721baa0a8c21502ba076a0a1c6f10cc61baa051c24701460a0207ac0a91009027e27483bb09ad00e61f782570982127c2608257007101b603683ef032e1084204840704ae001c04f84c10952127c41286930073080c01c409f832e0fbc2108409013e12a4075c3850645027e036807b89de1eea036c42109520fbc0cb8409080e095c191833904561b2436f814d046616c201cc3ef04ae126426c8395077a0d0c0e985af087e11d414c80dd05e1004e15d83fb0cc61ae2002c25702da004c00286a10bed001600280f5039e079c002801304ae027c0f28766800b004c00285bf039e079c0b982570d421852009c03900260fbc0af80050b7e073c0f3817304ae01b4075815502ca18c431082b904761d2c03d40eb80da00e400285bf039e079c0b9815f01d60ae40a186210476098c27f85610e9620420a1c15f007201b407580f50882104c15c80fb0cd6187207dc54509fe19442e386fc81eb079c0e781ef02960f6a04fc09f03d103ae009862c81870e1419d409f8296004c1f8406d802605b401c80050b7e073c0f3817302be17ec2fc816d028616e4036407b83d2054c106818f0cbd01b611d82b9095e0b3c28486eb0b82173432d86830ace151c3d0827d09c603ec17d864f04c601c40fb82250022195201cc3ef000a16fc12b8007034200e40fe81cf04ae0fbc0d0815302e2004c0b680050b7e079c0b9806d0c2a0fc42fb406d839e00e412b83ef0342054c0f280050b7e079c0b9801302da057c2ff83db0c620a1419182c7081a11b425785b7102100e6036807b04ae073c1f781a102a605c417681e7000a16fc0038371093e00e4175829500b203d4099809e80f7073c00285bf06ae03ac3ae406d800a16fc0e781e703da01b41ab8343086e0fbc0d0847680db00140e7825707de06840a9817103ce07b4176800701e603dc04f803905d60a5402c82030f22103414480c306460cdc036403983420a12009c1cf0b761ff40af84af0026001400381cf03ce16ec0f481710b7e057c263807b01ee027c3ad80f304ae05b40b9815503da11040a883ef02fe0d3c18282c70d66156c203829500da103c01c849f06d218ec308861d07f20f9c11d881e82ff004c0028007039e079c2dd81e902e216fc0af84c700f603dc04f875b02da05540f6844102a20fbc0b9834302fe10b421b82c70d6600e403683c306c900e60118039080e1034207831f041617fc31c828d0ba615cc171847d0c660cc431d830f087a1392171c52b0371082e105828d8c7618442ff88270c39082e2e984e280f70d5c1df4013800a16fc0e785bb02da079c0f4817102aa05cc0f6844102a2095c0af8143021e04ec09a806305c6082c3a9817f052e11b4256834500f60a3430886390bfe18ec2f2861d082608ec3e084430bb2174c2a3859f0026067a1f8c1e702be05540b883db03ca1104308862d0826073c15c8601058e1d4c25684cd0c52171c248853507e10f6e0f3815f07b6073c0a781ed041a20ac41484769057104c22584c30b4e10fc163846d095e0aa223bc4770f210f6e0b881cf03ce07b42dd815f095e18441ed823b0c390f6e31482b90c59) (q (ReplayFast.packedGroup 6 0x1892022c6390bca130402282c7059e04ac30e40458be60adc044817f0abe191c135806700b60112033c5f302fe157c32382b701120494303855b008b17fc029864f0c3900360068045058e0b3c165861d023e1892022c6390042179409280450c4a1b3414a405b82aa059431740458c7200842f280450c3a06fc05480c8808b003426080d104a21b5436b8059008a016c2ff822f015a1364230834301c20a7c0f1811c80b7003401085e5037e088431c87b90982094436b86d500b2016c0748125098e0f242b285970aba1a0c17180c507a90036010800d058e0b3c16581710c39003601085e50c0e0ad431c83470aba1a0c2bf80210c0e18e4006861d0bca0ad41a3855d0cb60822006c4c1051e00842f2863904a21b5c05285ff0332016402d800d06f60e0c3638632801b181c15a8579024a0034033819d0e11019e30382b5068e157c323855d0d06019c12e86e1079a0422033c607056a098c0aa8066814b181c15a8639068e157c32385390af205740ed846f08e2029406387e1047e0f1c0a841718c4a1304095c2510f9e0a6a08fc4c101a2094414d80e106610476210819d0379019e210819d00cd042e2f3842c8213086c119855f0c8e098c2de84f50d3503461de846909b103163e483af0b1613e425b84e509c60f34239829c815b0ef41da83430b1211840f640ab8132061c13a409588420fbc0b8408f8d3e0022010c0210c7101fe134866c804300ac01080490c210086316807f0c3a0b3c010863d016a0ae411d80d10b0a17642a385530c9e098c13e81090f410086015802100db0dec3f54021839600ac03f87eb0c5a012430882cf071218cc1e480c9014202ac05680210be6047c15b817f0a9215742b286830b2e1b3c273811d096e07dc1b64021871218cc412862d0092184411d82cf0b6e18ec208808f00421894315817d0bb205ac2b385470ab20312010c38900da0082047c62d059e181c2bc82b502d2042c27f88028043023c00480950041031625d82a1052a031437640498d4e1a7c004881503dd00860bc80310092008409581d282fb1bb42e7862a825704ac18c82270e1d05c60cb8408829b08840fe402b805618e2093c44b0826132c2d18806822b0f241be880a82130514055843e81cb0a64072829e81a3047c068402b805618b2064c28d0b3100ae01585fe8067139c27284b90fad00ae0158033023e072c16780c90c7a034615e82fd0abe19842a840c987920b3c08f80d10aba157c2b085650d06191c2cf852d0b2e1b8427284890976189411080c90c22092c25487e504da103c20f863b02aa18cc1fa81b9065a0d72064c2cf056e19bc34e80c90c0e18ec0aa852081cb042407240cf829a0022048c0990ec900ce01985f280c3092c137826d01220264026c171001100ce0e582cf006618f42c2863d059e17642e985670aa619840d48611012e05cc31285570f320d4416a863a807309641b74033839600cc31280390bb218aa01cc2cf0ace1dfc308809706c100ce1e481cb02e6184411d82cf005601fc11080390c76059420980a50c0e001404780b10012002c0268033019e152c2a7865b0a9a167c280850f0aba175408583f90fb206e417f84e507a2064c03081150972113424340cf859e02d43d0858d014202ac0c880cf011a043c3628732809b088416784550c66042c166854d022a049a01cc1730c220b3c0e883eb0832013401c8407031e1a34303808f02f900e60b9861108da00e40ed8009011e181a0bec00507da0022035c41f0e39013620c83eb0d32025418b80330d860cec1ff84d302fa01ac02641d18646081a047c4c1011e096406f87a5053e07440e682f101de03c40258356824f049c10743fb84b2037c40e834287db130421a83b5077a01240c286f90685072e03f861c82a314cc2bd81cb02a10f163688624873b0f24166c2210d160d72015c6390c5a17fc015807f104a0e241bd85f3059a0c9e167861c859b187408f86330792081c31d841501a215742af85650cb61604341859f0b2e0b3436787270dc204741ec820f09120c9c0b383f481a3047c0684377849617aa16ac2a705aa1bc410f8446805700ac31c41a9857206a2015c5ff00fe00ac31643718da2155a015c61d059e20941c4802b012e0dc2015c2cf06f61844319823b0b6e18dc31d822102160594296854d0b0606e4166802b004e083a1b8c36104de157412586830c5618921b0c53704de09d4125824d0c4a002438883398302181a052c2b5014a0fb2178c10505e10c0610a83fa81b31024202814b01b109fe125867e841f09f413f80ab0fed074e0248542815f0b3c165861880ff01fc3f580af0c71046e2468489067102be03f84a709de18b403f84a9083e02bc08d8625059612ec22a83c90d9e175c2cb81d303ce17ca0e9c11f07b20d7c319411b84920d8426080070bea053c08d40af815e18b207ec1650bbd032617e855d0abe1a0c32386e104c502be03f87430bfe01fc057862501fa1842057c6110952107c22a81d3098e032430382b5015d046e0a6849f053e0e741b84111841e044417e811b060109961d5826486db0b8c1e2869482670db40388376825704cc095443f80220232095c12b00b104ce01b81330199031e10a80c687db0ad410a82fa877f0f2408f878686c31b4c04880990011047608e83608237087c35441118222) (ReplayFast.packedGroup 6 0x27e25780b50a3a112c2e085cd0cb6151c03e85ff0242187416785990a1202dc327407d8ace055c0e340798976034c1e686e110190186146872f02f21f0a015c0610056004c05a838b0fd50186015806109d21eea033c439053d00ae015805b864616da015c07d00c2004c02d802b0c4900fe0068610805717fc015861101fa18ea015c6330056028405785fe805713a41e7805b098e02d42ff863b0c6e0884016838100ce17cc1b4809f007e136c25e84bf021e0d0c17f84690056181a033c221054a05f40a4861c80b70bd403385ff0c2218cc00684e900b5019e05a80670bfe18743198381015200b403c80af8c7204941ce40798bfe130404f85f3022e08840714067849617d436986230036052c0c5807900ce12a4274838a80fb004c03082cb0c4a030405782cf016a0bd4308807d0c39030606280c080b718ec0b282f50bfe0034016838100b617442f940c5815e0bd430880c5001902be06780ae818318cc095838105ea17fc308802d018200342f984e900b504ae16780cf0bf2186c0ca838109d204ac09283c9044216c4400411382d2044a03dc64700f50186030863c822312bc30682cf01520f240b886ce81d70b3c15c85c481430e041bf863480f70ae4088406185ea03ac00680eb00c2004c03d80b507161fb203dc0eb00c2004c050862505960a9c03d86388143028431986110c7217fc0168125070606a430e84af028506a61bb8607042a0c042b085190a5a06ba050c2c7059e18cc30886390bfe18740168681024a0e0c1bb80a10c0e0aec10a873e81d703ac03041578572159c2a3878d0d52044622b8157010a1d62060c117011217442a080c102c604420ccc6110c3a0664110802083330aec1bb8606832f0ae403d41118a3216f42b0811081c7038c05f4171851a19cc3e1415182a20a340f481ab0505050e016815082170b3c054872c80f70f2427b4061802602d417a807b001a0f3c31e83e700c217fc085812185ea01f603e800c8217187416785c480c3018431d407b80f6004c08586110c6618f431d85ff0c7212bc0a186070242187431c802d0c7a12bc0a8c2cf015207da0a1c2bb08b21e5a090c0130c660e0c31e84af0f3e0efc2f9411388b21fa2085c11300f7069c00986110c7a18ec257844b00f6187416780990c0e05dc3c986bb0c4a078c0a185090b82084c085407b85ea01ea089c01302260554308863d0c7617fc25781610896088430381210c3a053438082bd0c4a17cc0a88272824309243cf87a30be61af433d4113879e1844319863d0c7617fc0b884af08961ebc294852b0d06167c33083f9033e1bac30484cb061e0af430383ad0be60e3c3cf83270e91007e00f8008804312bc16786f10aba1584341852d09c611b40a1844108f2074a009c5e500260bd40108113033218ea089c2f50042065c31e81a90bfe01860b280608027004c3084061895e0ae420986290896124439c81528057113c0b0855f0ac2158c2cf852d0a1e0fdc0dc832b090d004e2f2802b0026013602485fe80270bd40108013032e18f2009c61d05ea0084167825b033218ec110814d0026155c15e817300c100ae2f2802b03fe17fa015c5e5034e0bd402681970055013631e85e5034e0bd401585e5098e0bd40fe85e5009a0e1c254840f095e18ec110864108961d342368731099a18cc2fa85cd0b8e05542988535033e0bac19583e50366063c102410b8226196c2aa8120819f0b1c165810a815f0b1c0578613049613042d086d10532006c03b80ce841f12b41a941ff83fe1faa104c71d0c6d07f6348819909dd01ee0c9807a8243149c12184bb024205b20fbc37f0fe5013e16e804e83df094c1ed403587d600d20f6c41d069d079e260824682e30c9422f40998576086c37f8106809b092415e82bb02e21b4c0f3869f04da026402685ec83c7112c2ab84cc83b71414294407984920f6c36880790806188a0cac2c7015e130412586130532135c26a8823073210e41a141498442052417d40c58542031427482b7056a0cda02dc3bb00b505260a485608227044c3c241498a3214b43134121852205240ca40c78b82173432d85670a620bfc3c181130242031c28640eb8fca15dc07585b680c317bc03085ec8397037c0e580f083a710641f5877b0c09072e1d983b9037b0fec261834283530e1c3f54199870e1f920cbc4e90e29041e15d810680fb067421087eb01d61f44143807d04aa1a4a0c9c4210fd603ac33b407984fe16843688079003600220bfc65b0d0605b43b684e282fb0a9417c41798ce61b820b8c2bd0bb60aec2ab83710bba0546002877682570b1c16782cb0c3e042e31282490982184c085829880bf0ef402f411f8cae0bfa085c6d300ee17d400d80ce82130494151821f01c7146440c40c7848a1d7a062c4c10c4902b63bb85da80cf130426a84d71046078c23080e306850036006862c80bf118c26c405b8982135a022c05f017d003600680210bca18e41f3863d008a12bc277805b00ce02963dd85fe80cf08840b188010d1e157c22286470cc21f9c3ef815680b70b4416984af00b6088411285ff0d521f7422b863b09fe171c223405b90021a3c2af84450c8e198422b87e6808b12bc3c084f70aba157c1e386830c8e198427181530a2210bc1a5857b08ae0554220844b0c0a18ea006c639004200342f980450216)))) (q (q (ReplayFast.packedGroup 6 0x7623583410325000600084410d4601540478777008e18f403381830bd612741278401003a0272023c0130c5a1a8c02a87770be6023c2f280010882040431284db09aa12f425f839f09360d0c13684a702e2060408c80910012187403a873d008e08c4357400182021894009862d0d46023c2f28001045a1ad42ff80650e7a187425284a7083e0dec319802d00aa02043b940558d4609d402a826e80cb1ac409881030d020b2430e4001802618b4351808f0bca00040808625060e0c2c032810f030205dc00485ff049e14dc13785f3010201bc31e84db09aa0e7c1cb84bd094e0d0c0bc804701221872037c2b30dd6173428184a5094e107c1bd87170c6501960f881eb00ca01ba023c33f060e0b9c02386e480df04140d7405583021e22000c0010c7a01bc25285e508d211841a184bf09ae0e540be807b02021a8c04c8009049e09b413781e500ea004c316830b060e04140a080550512100c24f409980f617cc08c84d7073e040431281810bea1874253809186f612ec16b87f080df1a8c04740018d2218ec351806f0012002c0c085f504da119430e82390be6129420781010c4a0acc25a81d90ffe0b5c2e085c701f61554341853501aa0a4404c80c90f7611bc2ff8159000101be009862d0c760404312806f049e14dc13685f302aa05dc0f282b30bfe0c1c20982c70ffe171c2528535083e067c1f983f902b218cc248831101ae03ea047c091011d0406009862d01a61794009862d02020b1c17286b5002618b40a4861d004204fa080c0130c5a1684088830703be1ad4080829682930b84088830702921ad20d9c0130c5906c60ba8008835f080402c4023861a0d6c011832b0c660e2419d41ab8bce0bd40d881af035506c621284a4835f0bbc1618264835710942f2811905ea164425282ef075600aa061c2c3018502be16180ae827f0444183813f0d6506a60ab8322828f02c400280f101ee037c0a34197898613141a14121811204820c4c3130ada15ea003c05b097e12f41a18197092e075a001c003000e06220ccc3230f55065e25e84bf0f59015e02b8762832b14fc3418688824308640ae852f024100fe225803e81f712d407d40998976026204fc4bb013d044e1608112829304140a44141879e05020c9c3cf078105fe1f18638827f04fc31c4131826218e20bec3b10c7105e61ee863882e30edc31c416d877618e20b5c3870c71056e2768638827704ec31c4157870a18e2006c729001a12920a9c2c10dcd054616b817e829b112c209816501a10526081870680c30b84128872a802308f415684b50d6e018418d85c10cb615543418010828b1f9441285b680c716ec35a81e101ba018a0a1c2ad0c9504f611e82ab04c5031e10c80c68273107c252412f8e4a1654199412b85861542069c11101a604bc35a40e5800e073c00280e480e30abc038412587d610641ff4121857e06d208fc4a10bc5011609180448237022c3d340eb88da103203bc07701d503f625a80fc822f0d8c1118486807f172c2d2803e82230c2c18482310d65042e26084eb09ad042611e82ad04c502be057826281430b0c050410789660e8426540ff88a61dc207ec2b1040503b613a826d093a083a01ec24b0da2168417280ed007a075203cc2db00f103ee14985070999018e03180f281d70e6c32440e7875602da069c30b060e04f4359407189760a4c37180d301aa0712008c09900220b5c36e816d0dc6138c038814501cd038e22d81dd06920fda068c0fb0236124423e40cf844606da064c4bb0f1d031e0ae81b0818b08f425a82ec80ff08ec160807e8187193c057c4ff015d030611182110d2902de22982c509a102be2e38550814f0f241bc409f85b60a4c07f84e480c7018c0e687f8801b13a4006409985b20a440fa84e280fb1244175407b81a20d9426a4067889618ea030c6b70cd2199a029c16b02b5012e3ed83f2807f132c24482ea807b130c033403389862072015c37f0cf90086054837f007d004e0198013016a187416780a9007a18f4010863d006618740098611009603aa010c0330c3a00ac00980210d4e1fac3a6837b0c7202bc1b8810a80970b3c025861701520dfc064404b832e0dfc088403d807a18e40df803f87920182019c021002602d4029819d009600cc01f404b849214dc34940338042004c05a819302421842010c013004217fc02580b50c7200fc0df80330c3a0f24167822103d100ce09285ff016a17d406782490da602043118109029608843bb87b9023e0f242f9855d0aca029c34185970c8a00ca025c021007b00ac1c284e909450086010803f0042184431e8013079e03ac30e84af057217fc015809f00fa18ec2e685d9084a054c2588511020e1104228860700f617cc1d6838d071e1d2427082cb08da189438988210f2206140de80088043004c05a863d095e02dc2ff861d059e02a401081bf0c720f240a840218c3a17fc12d8221007a00840cc8556807b00ac1c285ff0946088416784af002602d431d80990896053420986070e020aa415e862508e217cc063800509961ddc1cf8273030200240e5875507be04e4025803d063a030a05bc63d095e00ac00980b50bea0924369801b0c46052c3a681bf0eee00240f980750cb902be3bb80ae807f0bd401f40af887617ca050c55101121d4203dc4b10cf615ac2af807b0af5) (q (ReplayFast.packedGroup 6 0x18940b2813c805f00bc05f40c78cc2167c21884590fb502f6063847705ce052418340ab82ae06a42db409d82b602aa034c3eb0fca1a4408f80690c09023e25781008103059406a402b858a040a000c001011e004c04081790c3a0bbc31f82490bea05b42f9816702aa17fc08c83ab005618ea040c081011f02f404785e48103020404e83390b4218941648178810305440408179012617cc0d982f505de0eac0be409d816a054404e80bd0eed05460a8817a807f1c942f886a4805700ac2cb803e82fb046401585f10f6105ee1378275049e0ce40044177897a05da0bcc00102b606ca00bc0170c0d00c60188606803b076400e400783b2001a002c0050c0d023e047860680c7018c30340d381a6181a072c0e50c0d000e0ec800282ef206c30341118222181a0b8c22b0c0d05b637a8606806700cc30341678bd6181a0b1c6b50c0d054e2d3860682a31b04303414f83c2181a0a4c2290c0d051e0ec846a8283073c303413f845a181a099c1d9031504c62338606825f061430340298faa00a207ac4b70af901e6000861080830d7c22782af020a183c2d485b50b6611bc23885550d0614f42cb8079008203d2094c21909050416227877081eb0d7c14e83910d2a14941ae83a3025103ae01d80ea81af061c20d870a817b1a8c3034073881e01cc0d980bd0c22129406b808102b60b241e240d7881e06cc254837b094a056c17a8073035a063c20980d701ea176206bc63b05de017425787e2817b06cc05e815b00e6103c13b81a70236035c18f8104817b01cc2078277034e04bc08d869901ae0dec18f80bc825f09dc0d380470237104c31d4047808e1a6205ec23b035a02a405385870a061fec05e410581520dfc01080a705be161c28180bc802302bc0084073881e069c2098073041217a2039c27700be179441284a88023042400883a100e5040e257811907920dfc18140af847602ba039c4ff0b8e14fc2aa865b047612bc16b82ad0d6e050c36e83a700e5040622981530df5036620b8632817b06b405e87d50116036207fc523021103f61f7800881f3058420a821906be03fa075c18d0e5503a61e580f907b102361e486830b02110c3e584e7091a122c046837281c70e9c3c540c78e7a181a034c4370809017e20c80d6802f109c11681ed02f6070c00b876880af0b7c3be87f70fdd00a63fb82830fea0a02013c44b0a25008e13d802900d21cd2003c007039204e43194007820217fc31684c705de001c011837b0f69008e3038219082e017c308815d01d218ec22780230b5216d42d585810a8e14c42cf82610e820bac07e8159004e1244194805704cd008e303863b089e017c10c84170c22008c2a287030c4a042c289816c8047113c10c841702ba0c942808651018e09843a082eb01fa063c2f2802307ca121419180ea80bf13ac0004007800e038c02f84d5076a1172080c4c705de1eea006c421001903fe22787b281fb05a41fb40fb89760542038c65b0b0201c414040e3800e135a01dc19d084600ea06ac44b01a9036604287f681af0fac20285e301b210dc30240d58482104c2cf80d505d60fdc0ac84f10922046a06ac44b082e191c2cf86610482056440383f9020e0c42067c4190d85032e0ad84a68193056c3dd401d8216079c1aa801c8157055c251400f85621ffc2e085cd0b8e14f429a800e81330ab418282e10c4900ee17486e50d5600ea018c03106cd00de24c811d0932026401b81bb04aa1a1204cc421038102461a284f0811b1a0c0468321088615bc25b8568811b13740468494800b00140a3408d88660c842b8857a80f7063c13d87bd081501d61f583fc80e3124c13c837480cb1164032406f82c6022c356406982ce085a032c16901a1017620c83eb080d00a601480ce80af04cc04640558a6e06c2021c1750085011e0d48157040d010e34f80ab001100063488000807b1b4c0ba8776803705f40b88342800318ec00087bb0bfe00f43128047058e010c136826f0036062c25280570bca107c319805503de187202ac0010c0e08640b0824300a9015e021826d00021eec137801b0316053c0a58047058e00f4312863b0bfe104c3038219089e01ac191840d08da12ec1544043808e0b1c3dd85ff008618f431d8001093a08e424d8249049a129c26a88230c3a11ac21b80570bca20940d2840c80af129400086070432058420f863300ab076c13040478f7617fc00080130c5a010c31e83070612015c08780690dde08d40fc8047093a126c25384d709aa208c1cf817908d60d040c9840d078604d418f8633025e1792023c0130c5a0c1c00087bb00ae0c243778069046a07e408785ff04da09bc32c80810036062c0a784a70d0e0dec065861d0bca02743b5813b081a0f0c28d831f0c66142c199403d802618b4021863d0002092c0f384c1007a208c28f846a808718ec000860700aa189407e85c10b9a171c29e8535014a003e3418555056212bc22781610432104c3cd879d0a7611240ac80e307ee180c248848f00ba1dbc007809f0fae010c0388047074a137c1c940558f760004303863b002618b4252841f0c66103c253837b0b42092c137801b02aa12bc22785ff031608640a584290c3a01541af816b0bca00b438f405584321cc407f82c50b6a17cc298817304c2179201ec0010c7a13040d0803d09ad011e06a80d70c99) (ReplayFast.packedGroup 6 0x1dd40bb80148057003400dc00f0366056c015863d0eea05dc00d402b8366056c052800f000218440d9815b0c76069c034814d0c4a0b0c0544029895e18ec22584cb0b9a171c2a3853500fa099a013c06702c5008631d864d09e603d418a82230ef900362ff800d098e00140d9800f0c7604fc00086110896008430e80270822018408e862507e205540518142804f003c09f86330856009a010c00f000200140d9800d0c22179431d844b027e12bc010841106be10843e983a1074e00a4045808507d200ac237857b00a60fcc01f859c8057112c24087210b56097c3054029870600a2010c277001e000400281b30c22179409f8633085601b4018802900420f2401f808b058e0b7c16e85150b1e0c14022810f005d00a613b8031004200fc1638515014d00362ff800f00021844006863c804f067401d8255021a025a00ac0710081003e0d9801502b601e4007863b0162009a00ac63b001e104c01380550c2212bc0d381b300b60d7c015879b0bca0b1400a4027815a184402d863d004e003c0148121009500ae07c863a804f026c007863b08260584227805b06be017c31e85ad027a01ea007c1b30bfe03242ff81b3001e009c01b87610fd5009e31d802b00b60d7c20880270bfe113c02685e50fa60eac1d083a7016a12bc15886cb0e621c841e6821d0fad0136026802680b7003c319402b815a009e31d80270c2205a4007807f0056104402a402b8c2206cc2fe861b00c204ec31240298366056c0818369010e042c26b84bd028e0d3403b400f836602740398005001e006601585e4801f06cc04e8073064a18ec01481a7000a020c30885e5001e18941e285a100ea024c09980fd02960f0c236801900b5020e058863a805301cc0d980b3000a17fc35380830052187416480b58c4a0f142d08075102902ce257863b0c2205a4160851d0b9a151c2ff81b302761cdc31280610c3902c6160814c80ff18ec03f861080ef0d6403b40ad84b6026e0098078810702b40b74073802604e2025c0050bc90096225841302ca16d42d58547003a0e9c040401d8cc2167c02540198432104c22781610b6a16ac298859f0cc2031c01283f907ee041c1d38188802b020c039826f0da209d41268133002a0064066801d01360e6438640378bfe00dc30e4097850a02cc145407786d2007403b809680d30ab40a685fe80cf019c03440a982060442024c2570091021e1b484da805300ec0144059810e0162020c0410685029e05d830480f713fc03d40a38b9a171c2a3807b8a6a1d5a034c097029e0a5a024c141009201a414f403f8d06160405483c906fe00fc1ba846d101d00fe2c0865b01520f24010807b0e7500b61c1802d02ca104c04481190e3219e401f85170a320ea42cf859307f210f41ae4065823200fa019c0650065026e07785f2812f03cc2f94095825a17ca049c09b0be5021e09b85f2810704d42f94075812617ca039c0970be501c61de85f280d303842f9406781ba17ca032c0df0be5018e20c806880bf104c082405b882604a202ac2c100c900e626280388093095c072404387d6035a014c2490e55004e00982ee803b03dc2f9400b8236016c0d9800507d6103c04e85e507920dfc394863d095e002c0148611035617cc00e80430b1e16443418661088611e40244043895e0dfc1e483eb081e010c29f85c101c60124220847f088a01d41e981550742132419e826304d608fc10540498286132c312839f08520b8403181a305ed010e257837f0792103c3418271088616141b5847908f603a41ec87cd02460e9c3eb401d895e114c160801d007b1bac24980430b8100a6000803d0be6039c2e186708017103c394863d000a17941bf83c9034e187402f803100e60084024831f05be01c42f980a70a2a161c2a9873b014600a4308800b00a901261d583c906fe02a40be80210ce2021c04182df0b1e166c32d85030051010e1e4837f04e101061da85f2806302a430e401d82ba0402003c15d011d001600280130c7a18b4003841f0955001e00280130c5a0bbc03c863d006202d431980d9028a129c31d837b02d605941e480070eea034c05e839f0c4a187408a86970d11001e31d80130c5a001c2f085f3003a0c3c31284bb008100c6002802780260bbc0524005802612bc021837b071220940b586330c5a0d7c1e481450c76019c20887cd0c1e0e7c1d5846d0be604d401385ff006e108404a87d1080a02c40cd83e500921844089813f02e200c400280f105e6036c07e4027808605ac1bd84af071218cc0a283c906be019c3e683ab0be618ec01386110002025c00783c4804f004c021862d02d60dec25783890c6605141e4835f00ce1f341d585f3026a0e7c31d84c7004e0fc41608004804f009c3ff4043802618b406584a70fd6131c3df81570c4a17fc02187e50c76019c05b802707c218ca05bc4af0a3a04ac26582c10be60e7c09a8004804f0d7c20981650b82171c2e485cb0d0614d4287859707f2201c013830f041a10f43a482c7060a043c09a814907ad010e3088001008605cc31d85f300920eac05b85ff0b9201ac10c84130a1e009c319415782ce184400080490bfe003c0ab41678fd617fc06281578fca18ea0a8c0990582058a0a4c3ab0be504f615a82bf000e17ca03bc07702fd04ee11e84b50201040e09d85f281ab114c1628236817f))) (q (ReplayFast.packedGroup 5 0x114c2ff82370191002600b80078c22027400180050bce1874061863c8007001c00185f5003a0022001c029006212942548003001e004e4128405023e0cfc21b8022801f000c0d98029094a056c3b084a8800706cc0038029094a056c0068611000a07bc0088155001e000c00f8043088200a4018863d0bca12bc160803d011d003e0d980310052004c00780070022055419284a906f612940ad800d0c2218f42ff801b0c4a0fc411e80ff02120e841d3853f0a8a13fc04685550d0614042e3846d08de027c375803b018211e438d401180520092003c007004200a400e802f0013004400a80088043001c01f801d00120046127807504dd001e0d98005000e056c3dd8040800f00440158611005200c430e863d0c66179411d82c108a60d7c1c18007011e1bac2ff81550b8217342e38027008e008432d85470aea0c3418f80350c9e0cbc0c78794805700440d98017802e00aa008c0110c2200a430e863d0476023c0aa8025804e011c19a84a88023184401880290026003c30e863d00361894025801108820554016401b8062065c024800904b200cc01c83428027004c022801a801f003c012404b805200c40a180fb0b81002e055800a808f018c0054045825e002a00bc0170015010e067800a8083011c005403f8086002a01dc05d001500de3db800a806b00d4005403187d6002a017c0ed001500b6302800a8057074400540298832002a013c12500150096410800a80470144005402186a6002a00ec1750015006e1ff800a802b061c0054013862e002a007c1310015003600580eb0331002e00a81b3001e0004308801b001a002c31d801d0c7a004c39480bd083e17940168632803b003c000861100360034025863b02ca002c050801a802b187400a801d0bc90056005800f0002184400d800d0c76059405780130366034c00a401d8016003c00086110c3a006c006863b02ca02bc31e80130eea0e7c044817c802b02fc0ca8624801706cc00a863d0056006c257863b003a012c007800b0fa60004308844b0826031409381650996008431280290b8e09441708085011614d43a7815302b202441a1400b803a00ac1cf800b0043003c31d80010c22112c062816501a2189417084290346008404a80270131008602c81508017002c015401d8096006c007863b0c3a18f400684af000218442258165082608ec012804f022e00741d083a70046020403787330482152c29585d300421d7c02b81910172057a011c01b0c7614fc2a286830ca207ec1fc8568803b12bc11d804f0c76104c0b2844b0052132c00e80850116171c2a5852b0a6a1d7c02b815900450056263800f0026) (q (ReplayFast.packedGroup 2 0x14254800b0002000c31e863301aa1792003c00500d600a4254800b0002000c00c863c800b00a401884a50952001400980050052001c254800b001a184400185e70c7a18cc2f285ff07560192002c0290952002c308800500220554001863d01421792003c611000a001c0048003057e18f431985e50242) (ReplayFast.packedGroup 0 0xd98037036600a401884a50952001c00980070052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376014 : (runProg 6 (evenMask 217) (s2376014,get4 s2376014 0) p2376014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  intro h28 h42 h43 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u115 := (R (R (R Z4135 u42 42) u51 51) u106 106)
  have u124 := (R (R (R Z4137 u42 42) u60 60) u106 106)
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have good : Claims4 f s2376014 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1169 71),(R Z2592 u122 122),Z3993⟩,⟨Z440,(R (R Z1365 u28 28) u59 59),(R (R u56 Z2880 56) u64 64),Z440⟩,⟨(R u71 Z733 71),(R (R Z1632 u28 28) u64 64),Z3335,(R u71 Z733 71)⟩,⟨Z907,(R u43 Z2232 43),Z3716,Z907⟩⟩,⟨⟨Z87,(R u56 Z1200 56),(R u124 (R u115 Z2682 115) 124),Z4044⟩,⟨Z493,Z1501,(R u124 Z3095 124),Z493⟩,⟨Z775,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z3446,Z775⟩,⟨(R u115 Z958 115),Z2332,Z3778,(R u115 Z958 115)⟩⟩,⟨⟨Z261,(R u57 Z1245 57),Z2753,Z4151⟩,⟨(R Z572 u28 28),Z1518,(R u121 Z3138 121),(R Z572 u28 28)⟩,⟨Z806,(R u101 Z1901 101),Z3564,Z806⟩,⟨(R Z1021 u92 92),(R Z2377 u106 106),Z3873,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1309 u28 28),Z2788,(R u7 Z340 7)⟩,⟨Z635,Z1580,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z635⟩,⟨Z877,Z2029,Z3616,Z877⟩,⟨Z1105,Z2484,Z3944,Z1105⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1175 71),(R (R u115 Z2644 115) u123 123),Z4010⟩,⟨Z452,(R (R Z1391 u92 92) u123 123),(R u57 Z2923 57),Z452⟩,⟨(R u71 Z745 71),(R (R Z1655 u92 92) u94 94),Z3372,(R u71 Z745 71)⟩,⟨Z911,(R u124 Z2269 124),Z3733,Z911⟩⟩,⟨⟨Z158,Z1210,Z2689,Z4063⟩,⟨(R u43 Z503 43),Z1505,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u43 Z503 43)⟩,⟨Z779,Z1822,Z3508,Z779⟩,⟨Z971,Z2344,Z3826,Z971⟩⟩,⟨⟨Z290,(R u121 Z1265 121),Z2760,Z290⟩,⟨Z581,Z1554,Z3178,Z581⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),Z3572,(R u1 Z823 1)⟩,⟨(R Z1046 u5 5),(R u63 (R u43 Z2388 43) 63),Z3877,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1313 u58 58),Z2799,(R u71 Z368 71)⟩,⟨Z652,Z1585,(R u124 Z3302 124),Z652⟩,⟨Z882,Z2064,Z3620,Z882⟩,⟨(R Z1123 u94 94),(R u57 Z2497 57),Z3954,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1189 56),(R u56 Z2659 56),(R (R Z4025 u42 42) u106 106)⟩,⟨Z469,Z1469,(R u57 Z2927 57),Z469⟩,⟨Z761,Z1728,Z3386,Z761⟩,⟨Z919,(R u37 Z2291 37),Z3759,Z919⟩⟩,⟨⟨Z181,Z1222,(R u37 Z2710 37),Z4073⟩,⟨Z525,Z1509,(R u57 Z3110 57),Z525⟩,⟨Z794,Z1841,Z3515,Z794⟩,⟨(R Z992 u28 28),Z2358,Z3830,(R Z992 u28 28)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1274 121),(R u56 Z2767 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z599,(R u63 Z1562 63),(R (R Z3184 u58 58) u64 64),Z599⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),Z3578,(R u65 Z849 65)⟩,⟨Z1058,Z2453,Z3881,Z1058⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1338 u92 92) u122 122),(R u63 (R u56 Z2815 56) 63),(R u1 Z389 1)⟩,⟨(R Z701 u94 94),(R Z1604 u127 127),Z3317,(R Z701 u94 94)⟩,⟨Z895,(R (R (R Z2112 u97 97) u106 106) u107 107),Z3645,Z895⟩,⟨(R Z1128 u94 94),(R u121 Z2532 121),Z3964,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z1195 56),(R u124 (R u115 Z2675 115) 124),Z4034⟩,⟨Z480,(R Z1495 u94 94),(R u121 Z2940 121),Z480⟩,⟨Z771,(R (R Z1759 u97 97) u106 106),Z3434,Z771⟩,⟨Z948,(R u101 Z2311 101),Z3763,Z948⟩⟩,⟨⟨Z185,Z1235,(R u101 Z2736 101),(R (R Z4133 u42 42) u106 106)⟩,⟨Z548,Z1513,(R u63 (R u57 Z3117 57) 63),Z548⟩,⟨Z799,Z1853,Z3528,Z799⟩,⟨(R Z996 u28 28),Z2370,Z3854,(R Z996 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1280 121),Z2771,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z621 u5 5),(R u63 Z1568 63),(R (R Z3209 u94 94) u122 122),(R Z621 u5 5)⟩,⟨Z868,(R u101 Z1941 101),Z3596,Z868⟩,⟨Z1076,(R Z2460 u64 64),Z3886,Z1076⟩⟩,⟨⟨(R u65 Z422 65),Z1353,(R u56 Z2860 56),(R u65 Z422 65)⟩,⟨(R u7 Z713 7),(R Z1627 u28 28),Z3324,(R u7 Z713 7)⟩,⟨Z902,(R (R u43 Z2195 43) u59 59),Z3663,Z902⟩,⟨(R u71 Z1161 71),Z2580,Z3982,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1171 71),(R u115 Z2624 115),Z4001⟩,⟨Z441,(R (R Z1366 u28 28) u59 59),(R (R u56 Z2881 56) u64 64),Z441⟩,⟨(R u71 Z736 71),Z1641,Z3339,(R u71 Z736 71)⟩,⟨Z908,Z2241,Z3719,Z908⟩⟩,⟨⟨Z141,(R u56 Z1201 56),(R u115 Z2683 115),Z4050⟩,⟨Z496,Z1502,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z496⟩,⟨Z776,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3449,Z776⟩,⟨(R u115 Z961 115),Z2333,Z3780,(R u115 Z961 115)⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1248 57),(R u56 Z2754 56),(R Z269 u5 5)⟩,⟨Z574,Z1519,(R u121 Z3149 121),Z574⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3566,Z811⟩,⟨(R Z1022 u92 92),Z2382,Z3874,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1310 u28 28) u58 58),Z2796,(R u7 Z341 7)⟩,⟨Z644,Z1581,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z644⟩,⟨Z878,(R u56 Z2031 56),Z3617,Z878⟩,⟨Z1109,Z2485,Z3945,Z1109⟩⟩⟩,⟨⟨⟨Z35,Z1177,(R (R u115 Z2645 115) u123 123),Z4015⟩,⟨Z454,(R (R Z1392 u92 92) u123 123),(R u57 Z2924 57),Z454⟩,⟨(R u71 Z746 71),(R (R Z1658 u92 92) u94 94),Z3382,(R u71 Z746 71)⟩,⟨Z913,(R (R Z2271 u106 106) u107 107),Z3746,Z913⟩⟩,⟨⟨Z160,Z1213,(R u124 Z2693 124),Z4067⟩,⟨(R u43 Z509 43),Z1506,(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u43 Z509 43)⟩,⟨Z785,Z1831,Z3509,Z785⟩,⟨Z976,Z2345,Z3827,Z976⟩⟩,⟨⟨Z293,(R u121 Z1268 121),(R u56 Z2764 56),Z293⟩,⟨Z585,(R u63 Z1557 63),(R (R Z3179 u58 58) u64 64),Z585⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),Z3574,(R u65 Z840 65)⟩,⟨(R Z1049 u5 5),(R u43 Z2389 43),Z3878,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1314 u28 28) u58 58),(R Z2802 u120 120),(R u71 Z369 71)⟩,⟨Z682,Z1590,(R u124 Z3303 124),Z682⟩,⟨Z884,(R u57 (R u43 Z2076 43) 57),Z3632,Z884⟩,⟨(R Z1124 u94 94),(R u121 (R u115 Z2516 115) 121),Z3958,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z1191 56),(R u56 Z2660 56),Z4027⟩,⟨Z472,Z1470,(R u57 Z2928 57),Z472⟩,⟨Z764,(R (R Z1734 u33 33) u42 42),Z3412,Z764⟩,⟨Z922,Z2299,Z3760,Z922⟩⟩,⟨⟨Z182,Z1225,(R u37 Z2712 37),(R (R Z4105 u42 42) u106 106)⟩,⟨(R (R Z541 u67 67) u107 107),Z1510,(R u57 Z3111 57),(R (R Z541 u67 67) u107 107)⟩,⟨Z795,Z1843,Z3521,Z795⟩,⟨Z993,Z2359,Z3831,Z993⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1276 121),(R u56 Z2768 56),(R u71 Z320 71)⟩,⟨Z602,(R u63 Z1563 63),Z3198,Z602⟩,⟨Z859,(R u101 Z1937 101),Z3579,Z859⟩,⟨Z1067,(R Z2456 u64 64),Z3882,Z1067⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1339 u94 94) u122 122),(R u63 Z2821 63),(R u1 Z398 1)⟩,⟨(R Z702 u94 94),(R Z1605 u127 127),Z3319,(R Z702 u94 94)⟩,⟨Z897,(R (R u43 Z2191 43) u59 59),Z3653,Z897⟩,⟨(R u7 Z1132 7),(R Z2563 u58 58),(R (R Z3971 u42 42) u106 106),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u56 Z1197 56),(R u115 Z2676 115),Z4038⟩,⟨Z483,(R Z1496 u94 94),(R u121 Z2941 121),Z483⟩,⟨Z772,(R (R Z1760 u97 97) u106 106),Z3436,Z772⟩,⟨(R u115 Z950 115),(R u101 Z2317 101),Z3764,(R u115 Z950 115)⟩⟩,⟨⟨Z186,(R u57 Z1239 57),(R u101 Z2740 101),(R (R Z4134 u42 42) u106 106)⟩,⟨(R Z569 u28 28),Z1515,(R u63 (R u57 Z3118 57) 63),(R Z569 u28 28)⟩,⟨Z800,Z1870,Z3531,Z800⟩,⟨Z1012,Z2371,Z3861,Z1012⟩⟩,⟨⟨Z334,Z1288,Z2772,Z334⟩,⟨Z626,(R u63 Z1569 63),(R (R Z3210 u94 94) u122 122),Z626⟩,⟨Z873,Z2011,Z3613,Z873⟩,⟨Z1098,(R Z2461 u64 64),Z3939,Z1098⟩⟩,⟨⟨(R u65 Z424 65),Z1358,(R u56 Z2865 56),(R u65 Z424 65)⟩,⟨(R u7 Z714 7),(R (R Z1628 u28 28) u64 64),Z3325,(R u7 Z714 7)⟩,⟨Z903,Z2223,Z3665,Z903⟩,⟨(R u71 Z1163 71),(R Z2588 u122 122),Z3984,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1172 71),(R (R u115 Z2641 115) u123 123),Z4002⟩,⟨Z443,(R (R Z1389 u92 92) u123 123),(R u56 Z2882 56),Z443⟩,⟨(R u71 Z739 71),(R (R Z1653 u92 92) u94 94),Z3341,(R u71 Z739 71)⟩,⟨Z909,(R u124 Z2266 124),Z3722,Z909⟩⟩,⟨⟨Z155,(R u56 Z1202 56),(R u124 Z2687 124),(R (R Z4056 u42 42) u106 106)⟩,⟨Z499,Z1503,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z499⟩,⟨Z777,Z1818,Z3472,Z777⟩,⟨(R Z964 u67 67),Z2339,Z3782,(R Z964 u67 67)⟩⟩,⟨⟨Z287,(R u57 Z1250 57),(R u56 Z2755 56),Z287⟩,⟨Z576,Z1520,(R u121 Z3150 121),Z576⟩,⟨(R u1 Z814 1),Z1905,Z3568,(R u1 Z814 1)⟩,⟨Z1025,(R u43 Z2383 43),Z3875,Z1025⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1311 u28 28) u58 58),Z2797,(R u71 Z362 71)⟩,⟨(R Z647 u69 69),Z1582,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z647 u69 69)⟩,⟨Z879,(R (R Z2058 u103 103) u120 120),Z3618,Z879⟩,⟨Z1115,Z2488,(R (R Z3951 u42 42) u106 106),Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R (R u115 Z2646 115) u123 123),Z4017⟩,⟨(R Z462 u42 42),(R Z1393 u123 123),(R u57 Z2925 57),(R Z462 u42 42)⟩,⟨(R u71 Z748 71),Z1712,Z3384,(R u71 Z748 71)⟩,⟨Z915,Z2276,Z3756,Z915⟩⟩,⟨⟨Z161,Z1219,Z2700,(R (R Z4070 u42 42) u106 106)⟩,⟨(R u43 Z512 43),Z1507,Z3105,(R u43 Z512 43)⟩,⟨Z787,Z1833,Z3510,Z787⟩,⟨Z980,(R Z2351 u42 42),Z3828,Z980⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1270 121),(R u56 Z2765 56),(R u7 Z304 7)⟩,⟨(R Z593 u92 92),Z1559,(R (R Z3180 u58 58) u64 64),(R Z593 u92 92)⟩,⟨(R u65 Z843 65),(R u101 Z1933 101),Z3575,(R u65 Z843 65)⟩,⟨Z1051,(R u63 Z2392 63),Z3879,Z1051⟩⟩,⟨⟨Z386,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2806,Z386⟩,⟨Z685,Z1591,(R u124 Z3309 124),Z685⟩,⟨Z891,(R u57 (R u43 Z2080 43) 57),Z3635,Z891⟩,⟨(R Z1126 u94 94),(R u121 (R u115 Z2525 115) 121),Z3961,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1193,Z2663,Z4028⟩,⟨Z477,Z1489,(R (R (R u57 Z2929 57) u58 58) u59 59),Z477⟩,⟨Z768,Z1750,Z3432,Z768⟩,⟨(R (R Z940 u3 3) u51 51),(R u101 Z2307 101),Z3761,(R (R Z940 u3 3) u51 51)⟩⟩,⟨⟨Z183,(R Z1231 u120 120),(R u37 Z2716 37),Z4107⟩,⟨Z546,Z1511,(R u57 Z3112 57),Z546⟩,⟨Z796,Z1846,Z3522,Z796⟩,⟨(R Z994 u28 28),Z2365,Z3832,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1277 121),(R u56 Z2769 56),(R u71 Z321 71)⟩,⟨Z605,Z1564,(R (R Z3206 u94 94) u122 122),Z605⟩,⟨Z864,(R u101 Z1939 101),Z3589,Z864⟩,⟨(R Z1072 u69 69),(R Z2458 u64 64),Z3883,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u115 Z2845 115),(R u65 Z415 65)⟩,⟨(R Z703 u94 94),Z1606,Z3321,(R Z703 u94 94)⟩,⟨Z899,(R (R u43 Z2193 43) u59 59),Z3654,Z899⟩,⟨(R u7 Z1145 7),(R Z2565 u58 58),Z3978,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u56 Z1198 56),(R u115 Z2677 115),(R (R Z4041 u42 42) u106 106)⟩,⟨(R Z488 u106 106),(R Z1497 u94 94),(R u121 Z2943 121),(R Z488 u106 106)⟩,⟨Z773,(R (R Z1763 u97 97) u106 106),Z3439,Z773⟩,⟨(R u115 Z952 115),(R u101 Z2320 101),Z3775,(R u115 Z952 115)⟩⟩,⟨⟨(R Z188 u67 67),(R u57 Z1242 57),(R u101 Z2742 101),(R (R Z4138 u42 42) u106 106)⟩,⟨(R Z570 u28 28),Z1516,(R u121 Z3136 121),(R Z570 u28 28)⟩,⟨Z801,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3534,Z801⟩,⟨(R Z1018 u92 92),Z2375,Z3866,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z338 7),Z1296,Z2784,(R u7 Z338 7)⟩,⟨Z628,(R u63 Z1571 63),(R u63 Z3226 63),Z628⟩,⟨Z875,(R u56 Z2025 56),Z3614,Z875⟩,⟨Z1102,Z2474,Z3941,Z1102⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z1363 u28 28) u59 59),(R u56 Z2869 56),(R u65 Z428 65)⟩,⟨(R u7 Z716 7),(R (R Z1629 u28 28) u64 64),Z3327,(R u7 Z716 7)⟩,⟨Z904,(R u43 Z2228 43),Z3666,Z904⟩,⟨(R u71 Z1165 71),(R Z2589 u122 122),Z3987,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),(R (R u115 Z2642 115) u123 123),(R (R Z4008 u42 42) u106 106)⟩,⟨Z451,(R (R Z1390 u92 92) u123 123),(R (R u56 Z2885 56) u64 64),Z451⟩,⟨(R u71 Z742 71),(R (R Z1654 u92 92) u94 94),Z3351,(R u71 Z742 71)⟩,⟨Z910,(R u124 Z2268 124),Z3724,Z910⟩⟩,⟨⟨Z157,Z1209,(R u124 Z2688 124),Z4058⟩,⟨(R u43 Z500 43),Z1504,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u43 Z500 43)⟩,⟨Z778,Z1819,Z3501,Z778⟩,⟨Z970,Z2343,Z3823,Z970⟩⟩,⟨⟨Z289,(R u57 Z1251 57),Z2758,Z289⟩,⟨Z579,Z1553,Z3158,Z579⟩,⟨(R u1 Z817 1),(R u37 Z1907 37),Z3570,(R u1 Z817 1)⟩,⟨Z1028,(R u63 Z2385 63),Z3876,Z1028⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1312 u28 28) u58 58),Z2798,(R u71 Z366 71)⟩,⟨(R Z651 u69 69),Z1584,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z651 u69 69)⟩,⟨Z880,(R (R Z2061 u103 103) u120 120),Z3619,Z880⟩,⟨Z1121,(R u57 Z2493 57),Z3953,Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1187,Z2647,Z4018⟩,⟨Z467,Z1447,(R u57 Z2926 57),Z467⟩,⟨Z758,Z1724,Z3385,Z758⟩,⟨Z917,(R u37 Z2278 37),Z3758,Z917⟩⟩,⟨⟨(R Z164 u3 3),Z1220,(R u37 Z2703 37),Z4072⟩,⟨Z522,Z1508,(R u63 (R u57 Z3106 57) 63),Z522⟩,⟨Z790,Z1840,Z3512,Z790⟩,⟨(R Z991 u28 28),(R Z2354 u42 42),Z3829,(R Z991 u28 28)⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1271 121),(R u56 Z2766 56),(R u7 Z305 7)⟩,⟨Z594,(R u63 Z1560 63),(R (R Z3181 u58 58) u64 64),Z594⟩,⟨(R u65 Z847 65),(R u101 Z1934 101),Z3577,(R u65 Z847 65)⟩,⟨Z1054,Z2435,Z3880,Z1054⟩⟩,⟨⟨Z387,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u63 (R u56 Z2808 56) 63),Z387⟩,⟨(R Z699 u94 94),(R Z1603 u127 127),(R (R Z3314 u120 120) u127 127),(R Z699 u94 94)⟩,⟨Z892,(R u121 Z2109 121),Z3644,Z892⟩,⟨(R Z1127 u94 94),(R u121 (R u115 Z2529 115) 121),Z3962,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1194,(R u56 Z2666 56),Z4032⟩,⟨Z478,(R Z1494 u94 94),(R u121 Z2939 121),Z478⟩,⟨Z770,Z1754,Z3433,Z770⟩,⟨(R u115 Z947 115),(R u101 Z2310 101),Z3762,(R u115 Z947 115)⟩⟩,⟨⟨Z184,(R Z1232 u120 120),(R u101 Z2729 101),Z4108⟩,⟨Z547,Z1512,(R u63 (R u57 Z3116 57) 63),Z547⟩,⟨Z798,Z1850,Z3524,Z798⟩,⟨(R Z995 u28 28),Z2369,Z3833,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1279 121),Z2770,(R u71 Z330 71)⟩,⟨Z609,(R u63 Z1566 63),(R (R Z3207 u94 94) u122 122),Z609⟩,⟨Z866,(R u101 Z1940 101),Z3591,Z866⟩,⟨(R Z1075 u69 69),(R Z2459 u64 64),Z3885,(R Z1075 u69 69)⟩⟩,⟨⟨(R u65 Z418 65),Z1341,(R (R (R Z2856 u103 103) u120 120) u127 127),(R u65 Z418 65)⟩,⟨(R Z704 u94 94),Z1614,Z3322,(R Z704 u94 94)⟩,⟨Z901,(R (R u43 Z2194 43) u59 59),Z3656,Z901⟩,⟨(R u7 Z1148 7),(R Z2567 u58 58),Z3981,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1199,(R u124 (R u115 Z2681 115) 124),Z4043⟩,⟨(R Z490 u106 106),(R Z1498 u94 94),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z490 u106 106)⟩,⟨Z774,Z1765,Z3445,Z774⟩,⟨(R u115 Z956 115),Z2329,Z3776,(R u115 Z956 115)⟩⟩,⟨⟨Z247,(R u57 Z1244 57),Z2748,Z4147⟩,⟨(R Z571 u28 28),Z1517,(R u121 Z3137 121),(R Z571 u28 28)⟩,⟨Z804,(R u101 Z1892 101),Z3563,Z804⟩,⟨(R Z1020 u92 92),(R Z2376 u106 106),Z3868,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),Z1305,Z2786,(R u7 Z339 7)⟩,⟨Z631,(R u63 Z1572 63),(R u63 Z3231 63),Z631⟩,⟨Z876,(R u56 Z2028 56),Z3615,Z876⟩,⟨Z1103,Z2481,Z3942,Z1103⟩⟩,⟨⟨Z436,(R (R Z1364 u28 28) u59 59),(R u56 Z2871 56),Z436⟩,⟨(R u7 Z720 7),(R (R Z1631 u28 28) u64 64),Z3333,(R u7 Z720 7)⟩,⟨Z906,(R u43 Z2230 43),Z3670,Z906⟩,⟨(R u71 Z1167 71),(R Z2591 u122 122),(R (R Z3990 u42 42) u106 106),(R u71 Z1167 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376014 ok2376014)
