import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2404066 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 140200686117051) (lf 132507192058031) (lf 125358553464916)) (node (lf 7969822190145161576584) (lf 132505178579089) (lf 2072701) (lf 7969822190145161576584)) (node (lf 10847144907794660253730) (lf 68725987057693) (lf 3277119) (lf 10847144907794660253730)) (node (lf 12550856883) (lf 1603340847750594628) (lf 3359103) (lf 12550856883))) (node (node (lf 1187857) (lf 1441187619047604256) (lf 1007715) (lf 136355548954736)) (node (lf 4228112407) (lf 1744981) (lf 140204511707326) (lf 4228112407)) (node (lf 12416589993) (lf 139103053717709) (lf 3195219) (lf 12416589993)) (node (lf 855784546461073558) (lf 991335) (lf 131951865233436) (lf 855784546461073558))) (node (node (lf 14161240211) (lf 5436399685) (lf 16712114389) (lf 14161240211)) (node (lf 53328528777241) (lf 122609976533143) (lf 3162383) (lf 53328528777241)) (node (lf 7449468967) (lf 123710025195679) (lf 3408225) (lf 7449468967)) (node (lf 11585104751532957909018) (lf 7181459499) (lf 102266124582956) (lf 11585104751532957909018))) (node (node (lf 100615985504407) (lf 5167947789) (lf 8389615707) (lf 100615985504407)) (node (lf 123708011454609) (lf 1117012018962530456) (lf 3522845) (lf 123708011454609)) (node (lf 62126769446953) (lf 123710025212113) (lf 3539315) (lf 62126769446953)) (node (lf 35738356244535) (lf 132507057873125) (lf 102266795671606) (lf 35738356244535)))) (node (node (node (lf 4630618117) (lf 140200686117039) (lf 1080995317913796782) (lf 123159664394326)) (node (lf 120409073885339) (lf 1728595) (lf 16980599021) (lf 120409073885339)) (node (lf 127005338443943) (lf 105181121531399715726917660) (lf 3440961) (lf 127005338443943)) (node (lf 12550824083) (lf 61029808136231) (lf 3506559) (lf 12550824083))) (node (node (lf 5436219409) (lf 1613893) (lf 1666398938913718322) (lf 5436219409)) (node (lf 12819112095) (lf 186923151433796) (lf 3187075) (lf 12819112095)) (node (lf 129205167038635) (lf 1826911) (lf 3539285) (lf 129205167038635)) (node (lf 101717107875993) (lf 925797) (lf 1376296) (lf 101717107875993))) (node (node (lf 14295474329) (lf 5436383241) (lf 2039929) (lf 14295474329)) (node (lf 53330676293657) (lf 999917878962077846) (lf 3326223) (lf 53330676293657)) (node (lf 12819226795) (lf 140202699612375) (lf 3539297) (lf 12819226795)) (node (lf 16980123835) (lf 16040943787) (lf 1490998) (lf 16980123835))) (node (node (lf 819742003801809042) (lf 14832771277) (lf 8523833403) (lf 819742003801809042)) (node (lf 1400995) (lf 14967070931) (lf 3424553) (lf 1400995)) (node (lf 132503030849705) (lf 1013431976714698912) (lf 3424633) (lf 132503030849705)) (node (lf 35738356211759) (lf 139104396091621) (lf 126456051843126) (lf 35738356211759)))) (node (node (node (lf 92919001391241) (lf 140200551866527) (lf 62129856946225) (lf 131956428636256)) (node (lf 1810589) (lf 6107619411) (lf 1720444884832075870) (lf 1810589)) (node (lf 819750800968704162) (lf 139103053766869) (lf 3547567) (lf 819750800968704162)) (node (lf 1396149973036613654) (lf 130857387475110) (lf 92369446043676) (lf 1396149973036613654))) (node (node (lf 7674638256168252833928) (lf 125908377247941) (lf 2007219) (lf 7674638256168252833928)) (node (lf 12819095703) (lf 1761367) (lf 3285391) (lf 12819095703)) (node (lf 1351139265060642828) (lf 53332690001951) (lf 3490135) (lf 1351139265060642828)) (node (lf 136902151184553) (lf 827433) (lf 116559507521576) (lf 136902151184553))) (node (node (lf 30238247673875) (lf 1794253) (lf 16712106168) (lf 30238247673875)) (node (lf 106113677910169) (lf 119311441764505) (lf 3408153) (lf 106113677910169)) (node (lf 1450033) (lf 53332690051153) (lf 3359083) (lf 1450033)) (node (lf 12953428125) (lf 68726792478821) (lf 1753174) (lf 12953428125))) (node (node (lf 153933775577110) (lf 14832738445) (lf 16980599019) (lf 153933775577110)) (node (lf 15369314467) (lf 68725987057755) (lf 3359031) (lf 15369314467)) (node (lf 106114751733905) (lf 7181475939) (lf 3187075) (lf 106114751733905)) (node (lf 69823350956063) (lf 132507057627309) (lf 131953878499386) (lf 69823350956063)))) (node (node (node (lf 148437157003280) (lf 1581121) (lf 132507124990128) (lf 138553766936676)) (node (lf 6375612447) (lf 14295916691) (lf 140204578824415) (lf 6375612447)) (node (lf 1333091880732508168) (lf 123709890928797) (lf 3195211) (lf 1333091880732508168)) (node (lf 855785096552530086) (lf 843877) (lf 102265050841116) (lf 855785096552530086))) (node (node (lf 1269907) (lf 6912925767) (lf 1859763) (lf 1269907)) (node (lf 18144022470681) (lf 1540282755446259734) (lf 3547567) (lf 18144022470681)) (node (lf 3288719399) (lf 12913288357932669026334) (lf 3211615) (lf 3288719399)) (node (lf 1116994424628641944) (lf 991273) (lf 126455112319016) (lf 1116994424628641944))) (node (node (lf 10256777031044749778962) (lf 5436448837) (lf 136905573990584) (lf 10256777031044749778962)) (node (lf 123708011454621) (lf 123709622493337) (lf 3195163) (lf 123708011454621)) (node (lf 35737416605737) (lf 1585320401457348640) (lf 3342703) (lf 35737416605737)) (node (lf 138551351525532) (lf 68727060930605) (lf 1966192) (lf 138551351525532))) (node (node (lf 10268893321) (lf 7584096337) (lf 17114816731) (lf 10268893321)) (node (lf 1368103) (lf 53332555767885) (lf 3522871) (lf 1368103)) (node (lf 3959873587) (lf 15369789603) (lf 3416479) (lf 3959873587)) (node (lf 69823216705567) (lf 13503521126143666995246) (lf 125357211287616) (lf 69823216705567))))) (node (node (node (node (lf 1335443) (lf 106115691372719) (lf 140203907735727) (lf 126458065109076)) (node (lf 32437673631771) (lf 132506252353681) (lf 208915598884972) (lf 32437673631771)) (node (lf 100616656707747) (lf 68725718556749) (lf 3350935) (lf 100616656707747)) (node (lf 12282388643) (lf 1099008066820260036) (lf 3383707) (lf 12282388643))) (node (node (lf 3288473613) (lf 1441187619047604256) (lf 1007699) (lf 138554572243056)) (node (lf 6375596055) (lf 1531274456545771588) (lf 140204511576254) (lf 6375596055)) (node (lf 828759099802173576) (lf 139103053717661) (lf 3375445) (lf 828759099802173576)) (node (lf 106115288719529) (lf 8121016361) (lf 136349911810076) (lf 106115288719529))) (node (node (lf 10537345171) (lf 4765294601) (lf 16980549861) (lf 10537345171)) (node (lf 53328528777233) (lf 999917878962176198) (lf 3211535) (lf 53328528777233)) (node (lf 11879702695) (lf 140202833862871) (lf 3440993) (lf 11879702695)) (node (lf 12819325083) (lf 109412288176133265261609002) (lf 123156845821996) (lf 12819325083))) (node (node (lf 118209782161559) (lf 7315628109) (lf 8389615675) (lf 118209782161559)) (node (lf 7084274890716363292816) (lf 6376104027) (lf 3178785) (lf 7084274890716363292816)) (node (lf 62126769446929) (lf 123709890961617) (lf 3252619) (lf 62126769446929)) (node (lf 35738356244527) (lf 139104396091627) (lf 116560447045686) (lf 35738356244527)))) (node (node (node (lf 22541666164741) (lf 140200686117023) (lf 1144046262788374702) (lf 136353804124246)) (node (lf 1286173) (lf 5839167571) (lf 16980484317) (lf 1286173)) (node (lf 127005875314855) (lf 123709890978005) (lf 3473729) (lf 127005875314855)) (node (lf 1499191) (lf 130857387704518) (lf 3539327) (lf 1499191))) (node (node (lf 11879587985) (lf 5704884293) (lf 2056437) (lf 11879587985)) (node (lf 14966595743) (lf 121510599237843) (lf 3195139) (lf 14966595743)) (node (lf 1417261) (lf 53332690034775) (lf 3359063) (lf 1417261)) (node (lf 136901614297257) (lf 7584129065) (lf 100066832859176) (lf 136901614297257))) (node (node (lf 10470228114) (lf 663561) (lf 3080313) (lf 10470228114)) (node (lf 53330676293649) (lf 999917328870719638) (lf 3227927) (lf 53330676293649)) (node (lf 12819226791) (lf 140202699579551) (lf 3228003) (lf 12819226791)) (node (lf 12550774941) (lf 9224444023324234498218) (lf 1523770) (lf 12550774941))) (node (node (lf 963857191877664914) (lf 15906513101) (lf 8255266875) (lf 963857191877664914)) (node (lf 1466531) (lf 9224371956933029675162) (lf 3391789) (lf 1466531)) (node (lf 132504104607919) (lf 1013431976446263456) (lf 3449251) (lf 132504104607919)) (node (lf 35738356211743) (lf 132507057823949) (lf 131953610063926) (lf 35738356211743)))) (node (node (node (lf 9887797112474236461060) (lf 140200551833775) (lf 13577312605488510795824) (lf 138553498501216)) (node (lf 2214846491) (lf 12470404365078758055954) (lf 1720444884832075838) (lf 2214846491)) (node (lf 1035923583082487970) (lf 139103053766813) (lf 3211591) (lf 1035923583082487970)) (node (lf 11437260579116744491030) (lf 1071983720075411622) (lf 94568469331996) (lf 11437260579116744491030))) (node (node (lf 1812127763) (lf 14228750533) (lf 2056419) (lf 1812127763)) (node (lf 14966579351) (lf 1540282755446358086) (lf 3350935) (lf 14966579351)) (node (lf 1417387) (lf 69825364451415) (lf 3539287) (lf 1417387)) (node (lf 136902151184537) (lf 991345) (lf 117659019165736) (lf 136902151184537))) (node (node (lf 30238650343447) (lf 1925325) (lf 136905573990584) (lf 30238650343447)) (node (lf 123705863954585) (lf 136904298930391) (lf 3424537) (lf 123705863954585)) (node (lf 35737416622125) (lf 53332690051105) (lf 3211631) (lf 35737416622125)) (node (lf 16980123805) (lf 68726792478765) (lf 1835104) (lf 16980123805))) (node (node (lf 153933305790472) (lf 1712209) (lf 16980599003) (lf 153933305790472)) (node (lf 15369347235) (lf 68725718605909) (lf 3408183) (lf 15369347235)) (node (lf 132504104607913) (lf 13060772241828668530722) (lf 3219847) (lf 132504104607913)) (node (lf 34638576148511) (lf 139104127590605) (lf 138550948364346) (lf 34638576148511)))) (node (node (node (lf 1302673) (lf 1441187619047604256) (lf 1085498367919390896) (lf 139653278580836)) (node (lf 2080595991) (lf 14698602707) (lf 140204578824383) (lf 2080595991)) (node (lf 12416524455) (lf 139103322218701) (lf 3244363) (lf 12416524455)) (node (lf 855785096552530070) (lf 6913040425) (lf 105563585773596) (lf 855785096552530070))) (node (node (lf 1466515) (lf 179227241136199) (lf 1126034062429536434) (lf 1466515)) (node (lf 35736342749209) (lf 122610110881991) (lf 3383707) (lf 35736342749209)) (node (lf 4228259887) (lf 12913288357382577635358) (lf 3277151) (lf 4228259887)) (node (lf 1116998273120665752) (lf 7449976939) (lf 136350717116456) (lf 1116998273120665752))) (node (node (lf 10256777044239291965458) (lf 6241787981) (lf 2056315) (lf 10256777044239291965458)) (node (lf 106113677861009) (lf 136903762026649) (lf 3277083) (lf 106113677861009)) (node (lf 35737416605713) (lf 1585320401457250336) (lf 3457393) (lf 35737416605713)) (node (lf 138550948757660) (lf 68726792429645) (lf 2031736) (lf 138550948757660))) (node (node (lf 14563877015) (lf 6510223377) (lf 17114816699) (lf 14563877015)) (node (lf 30239321546787) (lf 68725987057749) (lf 3359035) (lf 30239321546787)) (node (lf 3691405347) (lf 15772475619) (lf 3441021) (lf 3691405347)) (node (lf 96114251522628260181950494) (lf 132507192090855) (lf 126456722931776) (lf 96114251522628260181950494))))) (node (node (node (node (lf 1327250) (lf 106115691372703) (lf 140203773485287) (lf 136353669906516)) (node (lf 10404368998033204142098) (lf 123159329734800) (lf 208915598884956) (lf 10404368998033204142098)) (node (lf 127004935774371) (lf 68725718556701) (lf 3375425) (lf 127004935774371)) (node (lf 12282388627) (lf 1892455) (lf 3408255) (lf 12282388627))) (node (node (lf 3288473609) (lf 175926222913568) (lf 1007667) (lf 138555109113976)) (node (lf 6375858207) (lf 186923151433810) (lf 140203706269886) (lf 6375858207)) (node (lf 32438613270563) (lf 139103053652125) (lf 3391829) (lf 32438613270563)) (node (lf 106115288719513) (lf 843817) (lf 138548935098396) (lf 106115288719513))) (node (node (lf 14295441555) (lf 581641) (lf 16980549845) (lf 14295441555)) (node (lf 53330676293661) (lf 999917878962176150) (lf 3244303) (lf 53330676293661)) (node (lf 12819243183) (lf 123710025162911) (lf 3490145) (lf 12819243183)) (node (lf 9224227823600260169882) (lf 16040960235) (lf 131952938975276) (lf 9224227823600260169882))) (node (node (lf 118209782145171) (lf 7315496973) (lf 8523833451) (lf 118209782145171)) (node (lf 2886000675) (lf 6241869851) (lf 3277089) (lf 2886000675)) (node (lf 91882494582086001678942224) (lf 1013431976714764496) (lf 3375481) (lf 91882494582086001678942224)) (node (lf 35738356244511) (lf 132507057873069) (lf 117659958689846) (lf 35738356244511)))) (node (node (node (lf 1677795333) (lf 140200551866551) (lf 1144045712696983726) (lf 138552827412566)) (node (lf 1279072873855819802) (lf 6107603027) (lf 1139548161054703836) (lf 1279072873855819802)) (node (lf 127005875298467) (lf 139103322218715) (lf 3506497) (lf 127005875298467)) (node (lf 1396149973036711974) (lf 130857387704486) (lf 1245208) (lf 1396149973036711974))) (node (node (lf 14027071633) (lf 6778691653) (lf 2007267) (lf 14027071633)) (node (lf 10671579287) (lf 14564368581) (lf 3227907) (lf 10671579287)) (node (lf 59926672416811) (lf 69825498701915) (lf 3408215) (lf 59926672416811)) (node (lf 136901614297241) (lf 991333) (lf 102265856147496) (lf 136901614297241))) (node (node (lf 14228357266) (lf 1477224662940811272) (lf 136905641107641) (lf 14228357266)) (node (lf 87046200935750735069642768) (lf 123709622509781) (lf 3277079) (lf 87046200935750735069642768)) (node (lf 16040452263) (lf 1144037465621479582) (lf 3391845) (lf 16040452263)) (node (lf 16980074669) (lf 1941613) (lf 1572928) (lf 16980074669))) (node (node (lf 1253401) (lf 14832738501) (lf 8255135803) (lf 1253401)) (node (lf 15235080355) (lf 1810525) (lf 3178801) (lf 15235080355)) (node (lf 132503030833321) (lf 1013430876934635680) (lf 3506553) (lf 132503030833321)) (node (lf 69823350956087) (lf 139104396091597) (lf 136351656640566) (lf 69823350956087)))) (node (node (node (lf 9887797121270329483268) (lf 140200551833759) (lf 132507192107217) (lf 131956697071716)) (node (lf 2214846487) (lf 14430150867) (lf 1720444884831944766) (lf 2214846487)) (node (lf 1384489) (lf 123709890928845) (lf 3375433) (lf 1384489)) (node (lf 105015777091751) (lf 7584145509) (lf 1277980) (lf 105015777091751))) (node (node (lf 5570256915) (lf 15302492357) (lf 2056403) (lf 5570256915)) (node (lf 14966841503) (lf 1540282755446358038) (lf 3416479) (lf 14966841503)) (node (lf 1450157) (lf 69825364418591) (lf 3178845) (lf 1450157)) (node (lf 136901614182553) (lf 8121098281) (lf 123156577386536) (lf 136901614182553))) (node (node (lf 47832447000599) (lf 15705260236) (lf 136905573990584) (lf 47832447000599)) (node (lf 123708011454623) (lf 136903762043033) (lf 3490073) (lf 123708011454623)) (node (lf 35737416622121) (lf 1585320401457348688) (lf 3244399) (lf 35737416622121)) (node (lf 16979959965) (lf 68727060930661) (lf 1867876) (lf 16979959965))) (node (node (lf 1261025489527685128) (lf 6510223437) (lf 16980598971) (lf 1261025489527685128)) (node (lf 15369347241) (lf 51133398294557) (lf 3424567) (lf 15369347241)) (node (lf 132503030800529) (lf 15504023779) (lf 3375485) (lf 132503030800529)) (node (lf 69823216705591) (lf 1957999) (lf 116561118134336) (lf 69823216705591)))) (node (node (node (lf 1433745) (lf 175926223028272) (lf 132507124760752) (lf 136354877866086)) (node (lf 4228112411) (lf 14430134419) (lf 140203773386943) (lf 4228112411)) (node (lf 11342766217) (lf 123709890863261) (lf 3260747) (lf 11342766217)) (node (lf 828762948696850582) (lf 8121098343) (lf 116558702215196) (lf 828762948696850582))) (node (node (lf 1728659) (lf 1753287) (lf 16980582645) (lf 1728659)) (node (lf 53330676293663) (lf 122610110881943) (lf 3178765) (lf 53330676293663)) (node (lf 7449485359) (lf 123710025195735) (lf 3342687) (lf 7449485359)) (node (lf 1531963) (lf 7315742763) (lf 138549740404776) (lf 1531963))) (node (node (lf 100615582834835) (lf 6241755205) (lf 8523849851) (lf 100615582834835)) (node (lf 123705863905425) (lf 136904298930329) (lf 3326235) (lf 123705863905425)) (node (lf 62126769446957) (lf 1585320401323032608) (lf 3482023) (lf 62126769446957)) (node (lf 138551351410844) (lf 68726792429613) (lf 2064508) (lf 138551351410844))) (node (node (lf 119307280507017) (lf 62128917192721) (lf 16846250171) (lf 119307280507017)) (node (lf 30239724216359) (lf 53332555767837) (lf 3391803) (lf 30239724216359)) (node (lf 3691405331) (lf 15504007331) (lf 3506557) (lf 3691405331)) (node (lf 106115691405487) (lf 140203907735787) (lf 136352327729216) (lf 106115691405487))))) (node (node (node (node (lf 872488965) (lf 140200686117047) (lf 140203773452463) (lf 138552693194836)) (node (lf 10404369013426501148690) (lf 131955422757008) (lf 208915598770268) (lf 10404369013426501148690)) (node (lf 100617059377319) (lf 68725718491165) (lf 3408193) (lf 100617059377319)) (node (lf 12550824099) (lf 6912794663) (lf 3441023) (lf 12550824099))) (node (node (lf 3288604689) (lf 869299194036617376) (lf 679987) (lf 3288604689)) (node (lf 10805829783) (lf 186922681647172) (lf 1148555359906676926) (lf 10805829783)) (node (lf 58827831877675) (lf 8265136760400524181660) (lf 3424597) (lf 58827831877675)) (node (lf 136902151184567) (lf 8121098341) (lf 94569274638376) (lf 136902151184567))) (node (node (lf 14295474323) (lf 663621) (lf 16443547861) (lf 14295474323)) (node (lf 35736342700049) (lf 972895731106496662) (lf 3260687) (lf 35736342700049)) (node (lf 16040468655) (lf 140202833862815) (lf 3514795) (lf 16040468655)) (node (lf 12953542813) (lf 16846282987) (lf 138550008840236) (lf 12953542813))) (node (node (lf 118209782210711) (lf 14027432133) (lf 8523833435) (lf 118209782210711)) (node (lf 1368227) (lf 6376087579) (lf 3227943) (lf 1368227)) (node (lf 106114751783081) (lf 1013431976714764448) (lf 3408249) (lf 106114751783081)) (node (lf 69823350956091) (lf 139104127639781) (lf 125356540198966) (lf 69823350956091)))) (node (node (node (lf 2751668233) (lf 140200551866543) (lf 1974385) (lf 126458870415456)) (node (lf 1279072873855819788) (lf 5704933395) (lf 2089087) (lf 1279072873855819788)) (node (lf 127005875364007) (lf 123709890977949) (lf 3522881) (lf 127005875364007)) (node (lf 1396149973036711958) (lf 127008761233574) (lf 116558433779736) (lf 1396149973036711958))) (node (node (lf 14027202705) (lf 55531042021381) (lf 2007251) (lf 14027202705)) (node (lf 12819095707) (lf 9003002018649834406084) (lf 3252619) (lf 12819095707)) (node (lf 1351139265060642858) (lf 69825498701911) (lf 3424599) (lf 1351139265060642858)) (node (lf 106115288604825) (lf 8120999977) (lf 105564391079976) (lf 106115288604825))) (node (node (lf 1237015) (lf 181426532859980) (lf 16712106200) (lf 1237015)) (node (lf 123705863954589) (lf 136903762043093) (lf 3375385) (lf 123705863954589)) (node (lf 16040583343) (lf 1843297) (lf 3424613) (lf 16040583343)) (node (lf 16980074653) (lf 68727060930667) (lf 1736788) (lf 16980074653))) (node (node (lf 18143619768329) (lf 15906480325) (lf 17114833147) (lf 18143619768329)) (node (lf 11611218083) (lf 53332555817045) (lf 3260721) (lf 11611218083)) (node (lf 132503030833297) (lf 6913040483) (lf 3539321) (lf 132503030833297)) (node (lf 69823350956079) (lf 139104396091565) (lf 138550679928886) (lf 69823350956079)))) (node (node (node (lf 112161730035853) (lf 7084410014100092207262) (lf 132507124990160) (lf 136354743648356)) (node (lf 4228128799) (lf 14698586323) (lf 1720444884026638398) (lf 4228128799)) (node (lf 3288670247) (lf 139103322218709) (lf 3162443) (lf 3288670247)) (node (lf 105015777091735) (lf 8121016421) (lf 100066027552796) (lf 105015777091735))) (node (node (lf 1237139) (lf 1630279) (lf 2056371) (lf 1237139)) (node (lf 1318945) (lf 1540278906820018198) (lf 3449251) (lf 1318945)) (node (lf 3288719403) (lf 12913153249393756520478) (lf 3277149) (lf 3288719403)) (node (lf 864792845495894168) (lf 925737) (lf 125355600674856) (lf 864792845495894168))) (node (node (lf 47832447049751) (lf 1679437) (lf 16711876792) (lf 47832447049751)) (node (lf 123705863938193) (lf 136904298930389) (lf 3522841) (lf 123705863938193)) (node (lf 62126769446959) (lf 12986944728738600452128) (lf 3285391) (lf 62126769446959)) (node (lf 105565599924380) (lf 68727060930637) (lf 1884262) (lf 105565599924380))) (node (node (lf 153933775577096) (lf 62128917192781) (lf 17114816747) (lf 153933775577096)) (node (lf 11544101026) (lf 68725718605853) (lf 3506487) (lf 11544101026)) (node (lf 132504104607889) (lf 15772459235) (lf 3391869) (lf 132504104607889)) (node (lf 69823216705583) (lf 69826438291503) (lf 117660629778496) (lf 69823216705583)))) (node (node (node (lf 11678236816) (lf 175926223028256) (lf 132506990543024) (lf 138553901154406)) (node (lf 6375596059) (lf 981902380739747986) (lf 140204511707358) (lf 6375596059)) (node (lf 101716705222823) (lf 139103322218653) (lf 3342667) (lf 101716705222823)) (node (lf 855785096552431766) (lf 925799) (lf 123155772080156) (lf 855785096552431766))) (node (node (lf 10403111059) (lf 1884359) (lf 16712114405) (lf 10403111059)) (node (lf 35736342732825) (lf 119311441649815) (lf 3195149) (lf 35736342732825)) (node (lf 7449468971) (lf 140202833862875) (lf 3375457) (lf 7449468971)) (node (lf 11585104751532957909034) (lf 7449960547) (lf 1409068) (lf 11585104751532957909034))) (node (node (lf 118207768879251) (lf 7315497029) (lf 8389615723) (lf 118207768879251)) (node (lf 123708011454617) (lf 1008925627905638552) (lf 3391773) (lf 123708011454617)) (node (lf 35737416572945) (lf 123710025212121) (lf 3359091) (lf 35737416572945)) (node (lf 1564735) (lf 68726792233005) (lf 2080894) (lf 1564735))) (node (node (lf 14564139161) (lf 132506252353741) (lf 16846119099) (lf 14564139161)) (node (lf 56628540153895) (lf 68725987057741) (lf 3522875) (lf 56628540153895)) (node (lf 3959840803) (lf 1876069) (lf 3539325) (lf 3959840803)) (node (lf 106115691405471) (lf 140203907735783) (lf 123159530176596) (lf 106115691405471))))))
set_option maxRecDepth 524288 in
private def p2404066 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17342e781d300e61aaa39ac1d30b291cce3348492848f176c12385dc88a710cc24f424788a60754123427784ee19e2229c5790b9616340f0817908a616fc35e85050a12190c26984d70ba20b4c2e9870f81921ba207ec509019203f2229c219031606dc22946bd82b20872123c58d0b9616540f080bf0dee142407ec4d30dd103ee07e80fa80e7172c2ca85dd00e6091a2c1c3290945091e2e882d30ba6003c06082fd00ee1344269863b0a860aa4123835c895f032438540fb81f612ba2bcc43d0bb901ce02a8579099e003c039457980aa05e4321852b09ae1afc28881df0de20ca42b9c4a30bbd15c631e80768ac70a0c1b6456182ae0f3c33c455d8506107a2adc4b30a79154623f82ea8a97111c1bb843a8a8f06240c380048a070dc4264429788e60a5a26ec50309b90dce2b1837289cf158c27344cb8ac6132a149c573052514c62b986bc800315cc00044bf8ae612fa00cc571003113f62bc84fc8a43151c29844c18aba156a1e1c583078510a62b08428878715441e143738a960dca149c521052500662608018898b131400c4031835200c214bc2970e1d1afe0bc86be8d1f10fc227455786860d9a288c28b098f015415a44ab898e0062253c3f5094d0006255800089ff144427f44fb8b0613ea015c02b0d1d1466219838c8993160c264424f849e0fe428c85730aa513be336856489cb13bc2ab84e4878f0f1c2518107086e0662398c0210cf11b3e19a83330cf1138e1ff841886ab138c00c424186aa090415944e3898215c42714405880a1282263c557098d197e1ff86cf0e2d15ae32f85988ad31174242452580be0b12138c5690ace15ac2bc857b0a4a145c24240318336066403086ac802f00c413880168e0f1c1c242420585160a92101c2050406007a2dcc3b9074216e2346c1710d190f1e25284a3086e0f1c0cc810b081108561098215003d1cbe295856480630044018472d8ad2159c2b585790af61494395c48508460a8a394c28b056d1c9e1ba838a8e4b1174391c4b509091c861ba87168e3f013c19482c48e3b10b4084840107191b4621686d086570a4419582b28e37117424a471980aa01ca38bc3ff071514be1be843a896f0d6425b852e8d27068c34947158a1e087a389c3010909147e28f824e8c8b135c322821e8e2306dc22b470f86220baa320c64108951b0638686c109091c3617d82a48e1707840bc821b0e13191426b44af80a6014425747078d820a92348c2d308a5135e02a818e89ab1a4426a43d587aa120a269c56b09a512e625c84d68987130c00c467b8cf6063a382c267083d1c0e0da86488e03042c0cc46ff88561142274c56b09d11bf613c835c8df703e411b838e8df301940ce451b8a36093a37bc0bf043d196632c85248deb032403846f385fa1bb2378c46f0bbd1bbe11686868ddb08b415446eb81821ba600780768a3b040c0cc44b1849e12c428e4639888610cc1bb863909191b9e038821b0c7b18f426946e5887e0b5422746e380c6067207fc0ff03191b8621286608dbf10fc228452b8b0614aa36ec01903f6131c2ab8500815702ac015801e846308c415746db8462095236cc3fd07c6105a36bc33d05360b0a36ac061003d1b4e0f6821c82d305a400f46d182160e3a367c43309411a9623786a48d9b05dc0b5801e8a2f108c15244a98952145c12746cb88ba120a364c28b05691b1e21382a68d8b11a40df46c3884a1252360c57b0a4f15ac29346bf83ea063a35ec519049d1a7e34f844a8d77083c108801e8d730d0c25141ff839616fa0fec1fd03fd1ade19784948d6b08340cd46b388e211cc12a46b18412082c00f46af81ce048a356c107003d1aae21e844e8d530dd41c144df8af2137a137c26f04da1232353c46f09191a961ff84a08d4707342f846a1887e115234fc63f04491a7622e83dd09051a6e23184848d33108c24246978206060c0ce4695840e12820ffc1ff003d116621e84588d27041c101819e8d23151c2be468f828a02a400f44e189721382346c167003d15362bc854c8d170114344c0f1000912de25b85428d0f0a2c15344d98ae61362275c57909d51a1631d85668d0703d42df4681836a176a2a7c56b0a9d19fe0b984188cc3198410e467d83ea125233dc07109e313c42c184ce8cf3006412784c30ae6146233bc64f044919d628685458a8e1512339c3590aef15dc2bc85408ce30a54163466189261606330858089770ad429584bb099e01c227cc4b909f119be17e80c506b119b62c18580815b15ac2b4403f815a00fc034466b86ea0e32334c58709eb15ac27a4667856a19962c386638ad614ba330c5830a09197e18e865d861e095232dc295058519662bc84d08abf0c1424244c98abe10a2259c0190966132232bc0c9043d1956185831504a9194e327821e8ca3032410f84850c9f141c326c5790aed192e0d6864985b61104229464785060da2322c5050c87160c2784641843e18fe2b4863d8ad61422257c001003212ac2b984c2895b000425784ac8a1f12e4287463b8af2149231cc30d0636095200dc01b003a085a31bc001049e12b42b1851a896b15dc25a8567089518d623184828c670a0c0ba841c8c6315dc2bc85668c5f00640b284c10ae213b2316c47708f20952315c0d7019e007a198c10b0245015e02b833103d618a615a8427031d189e0f0815d0439) (q (ReplayFast.packedGroup 6 0xb5411e451b83ea0632256c4ad0a35205e20e826b0831205611f82ca8a4b0a7429246958956133402d4407860a0a2c383411187220e2c219837d0d2a101c088481387d60f8412a435586aa0332278c4f1031d1d560ef81e1094611ec2e543e581f21d52094c12907ca0fec1e5455185ba06d422b4089811215423a4c43f0e912046378844506221232206c3eb0819090617d845d090a15d4295828b065e15ec29382a30afa151412047b982c61ee2206c43f08191e0e23087828fcf06ac3f342bf83560afa407c3e90fbd203623e87c49017135c214c4f908511e6618287988c370e6430d4809808e1a223cac0550f291fe61ec87f880cb0194002480782161e4a402c103000903be07780049007011c002480182ba1a0a3ffc5bf0ffb03cc00247fb87b21a0a3fcc64d090d09ee13d80cb06b901ae0c2806a8fef1c5c1ff823d0f6f0aec24f472b861e0baa109c63b0c9a1caa060c0c106021edc1ae4107820e084c0cc451d830614723fac1cf0b290fde0f783f709251e7e06282fd0f3d1fce21e84508fe308243f7c40309411e7e3cf83588efb19343be47ed8882173a3f5c33f08f2128a3f4c183021a0672368c30504090afe228843102161b4422b819d057e08f23d2c0c508ba0c0431e471388ba1c4a37cc32f0f49102e0c286f887930df4002404183020dd421f838f08160e2c086847d079210ec0e2804100091f9e36884548eff112c0f6877e8fcb0fb41f182548f8b11fc12a417188be0f442414167835e05c40b38203003e01840cf42f785ee1f123f1c425090518c631886ca880f101c10484a08fc3139c26247df86ea1f7622183828fb70d0c24f456187fe127c05a84a089db07a40f584b3003213b42b082f105fe1ee428f81650fb3117c1e984828ac300642768485090e117c23085610cf20f7c0b247d781920892386c53b06751a66326863b05f61a6438647d58e3616062c086568fa7058c2b0c3d70ac11f4611c82b880d30d0c16182c9086a0a7403480b109451f3e06487cd85f60d623e5c3ff0cbe1c5c1c8837d029604423e4c427056d19a6249866903211efe02a82390e51096612c86788657118419587bf09091f1e17d84848f8b1184242451b890a120c13182f10a351f0e31d82a28f83087411286d503d2032c33c47bf8c9a14b23dec43f0f7706ac228467387b2121a15ec4a3057a066a1e7c3cf0ce51ee60ab85610cf219ce22f84828c7b19cc2424075843e18f403a45778aee12123cfc79f0a811ede2bb84868d830a2c17d86c08f47151412082a289ef1b2c0f6865281670b1c16180b3006e01a227ac4f709ea14842c387a28ccf06640ce81df009e199c24b43e786ea10f412983e70f6b08cc1c147b384f20d6a3d8c163044905d6111817508251ebe14582b28f5b03d42e047ab852a0aba3d4c745033909de13e82768f4f015426b8427056910361c18267028f107c20b814708191e9632b85050a5619b43d1c2b508461ada39dc3750e760e3a3d0c49f09420ca40ef835b0cea088a3cfc63b05491e7617e828b054a0acc3cdc63b0a591e6605f82a50f2f19640384795818201c23c9c375071d1e46378876a8dab07ac25fc0bd043d05d6260850a829b052c0a684a08173135c05c851082d305d40b4409d811a023c04e8015097e130a005c00b00ed06962128492821f069410181990336043c36a478f830a0012000c17b02fa000232dc3430cb512de25b85108cef19dc243478d865e12423c5c2fb090a15ec29386ec8f13069c3a4843103351e1e169844e877b070401981bf03820ef404284dd0a3d1ba605f86e88f070a341798783090902e629084f68107020c05c808c8ca30bec3284785860a1c92277c4ef08951e0e2bd852705451e0617d87228eff13bc24a40a3812a028c1ac409383ca024c10f477d88c6157a049c09303811dee09e824e83e705e402981f28ef30ff423b849e8eef05540f7821c8eeb0eec33c41d18b7e07442ca477382f203fa3b8c15f0edf031c112446d81360702039c0730b5103ee0c680fb031d0976211846b08da097428f463f8c7e112a0f9c1f3031d1db60b0821c80e70ee4039476b88860fa424646158ece18523b4c27f06d11d9e1f982548c2b18541f682548ecb17641f485d48ec714d42df476183c217223acc5110ba114de062821e86130974184453583ce1af2153c2ef06b10976152825d054d0c26258853706110cde3ac8019095614d429d833705161a1c152825d06111d7e05d81e5043d1d762ca875b83aa16fa3acc28d05c60a923abc09701321252039c0730b511d561fa838c84570a9c115853080e701cc2ee44a982c2032407e822480e701cc2ed4131851a0bbc152412f83ce1bda009c131025e004c09384a909790d361a682c68e9708dc1fa838a8cc307bc0f884c480e701cc21e83b70b961724330874a8ea70b4c2e94661887a17643a883e9091a10cc22d847108e61bc41c1825503ce099c20b841f07ea05443304751876217523a7c2fd0dd613443a6c63b0dd91d2e2e68749834e11423a3c3f307ce09523a2c185030600123a1c46903ce1ada1d5c3ab0ba91d0606480bf0b3d1cfe31d82a8869b019c1a682c28e7b0bf4152440b87160e3c0a6840a8e770e2c0a6873981ce044239bc2ef05f2147a039c5dd00e6176a123c4430c2d01ce12380730b19074e14782a480e7) (ReplayFast.packedGroup 6 0x190c336863b0b2a073c2e5846902f21dfc1a9818d099a063a302c0cb044617ee014835c8a4319d433744cd854a108c2fb8493099a05042554407880e174a02cc4cb00b1101e2e685fb0a42010c2e481ed0bba101c2ca45fb8c0a17ea38ac469104a1afa333c6430cda063c38f871a880f0314203461386221b6a290c0490b9a14842d446018e2a15222fbc28b051e0162292c4cb03a6081402c45218b9e17dc2d78601065e174429085dd03da0ca4292845d05f61d443fe85bf0c261212300c5af0bee07b430085dc8bef17dc302c5210d55180e11e873a8c030bec38d884b0b0917de2e685db0bee16bc0f680c50c8117de2ca85db0bee16a42d781ed03aa176c225856f0a1e08742f1c1590b7d14862e985cd0bc60b6c15085210086180406286030b5616ec0f686408c07178c16d83b90bb5180645083b90b21178e2e985cd0b521484021860510320b542ca860103da178c42185e48c03199c1d286030e760ec430046678a6e14342a2866f065e1742324c0bd1079188632985688c0b14842ed85af03da17d22d7c0430b91148602485d30c0a0b5403f80430c4216bc2d585b10b6607b429087a28c43181402185cd05aa172431086488c27184c2bf46498ba2173c0f685210bb918862e482d503da073c2e585d10e86162c28786bd0eb5184e28786bc8c0b17342e785db0ec6222a2dcc5b9074a18722ffc1d50b85148619782fb0a42207203ec02700f917861fa83c981f20e420ccc1ed03ce1782021c5df008617fc0cc83c90fd21f9a2d1c1a90c910f262ff8199008606a430941998332174a198c565089506662ff81990bfa22bc085889e83330f242ff864b0fd218142d180c50c160cbc08587a9009e06a40cc853f02161ea403081a900f20cc43d9862083330cbc295866d056a108c0cc4605913a17fa1e4c5ff0c961fa4085888f0f52182c027805d0c0a0cbc08581a905160ad433185870e86172c0c0866707ea0f2440d488f809206a42e885cf065e0a2c44d810b0e8a19ac1fa866690eb110c2ea412382d2048a3d2c1a900c61d140cd464b900a176a2ffc5d30bf6192c2ff479d80921652357c8b30bad17fe2e786af0bfe229a357c5fb035a21d2309c6a10c0d184612085d08c0f22942eb45ff8bf606b402184588bf722342ed45f79116173a2fac44b0ade1654287853686fb0df42eb45a582b217022cec1cd0b7d101e3298712873f0e5c2ea42a788ea111421d407d80520d6a03dc32d054d010e2ef888f035222b403d86070c1e01f434b82d50c120b6c2ff80430b3e101c3f9861280fb06a402e806100fa166c0b4839f0c21166e357800480f722b416d82d5111e06a4303807b0d2e16742fd85f70bea0cbc02182390f3a166a2cec2db05aa22dc1978043116a16743d285a4916f0b542e848b5848216963f985a491670e7c2ec48b1843e0874013815306a922be1d085fa915b176c3038804914f229c2e848ab8d921cbe397844a8d5b1ab40cf48058742175a0cec745100a0672454c6df1149229e12085dc914b0e642ea48a388c61b02450c5a305b616721d1c3a30b51227e3f4823d075a1e4c2fc46078c0e223c44ec10b113a1fa60d4810b00c6102c3f48004913b08f43c9889b875a175244cc3a70ba90666197810b0d6e12440ef83f5033210e440d489786b2096c1778530912b07c425f489383ce172a448c26d0c19223e303888d877216a2445c7810bb91d8e0ea81cf0bbe112c2b7850f0b521d8c2e5478188ba1e02306c233101d181e236888b0bb508864118220880f117420345a58c1a181c42185a491170b6c0d685d30bbe17442e782410fe61772444c3b70bb11e8e3f985bc8b1304ac07b4521851616142c4863b0a421e8a443c10d01ed11b616a85da877b11b41de410d86fa0432202c4770809059e08581670245036e022800481a3036c068801e910b127c15d838a910711e41a4849e91030c94119487f8212007a43ec1b510e9055e0f48157043921ee23784a090f3042c3d4433182d20cc23d4c1a90f5121de20b802f805e1062302c0490c09129e2538412821b04341c74031842a00c23bdc3bb0ef5010e021800490eb0b5422b48738fd60952438c46f093d14661ff851890df0ffc1c845198a321f6a436c3750e8a10ea435c2cd0db61eaa434c44306360fcc353486787fa0952432c3ff0fb51ad60c086b48e1f12e438742bd885610c415e486389721bd242ac2d310a9218610a84a309420d2c42fc403003d21761698343047e0b0a42dc23d0e2d21660ae87d690af0ffc1c6411b82361e4a42ac3430585169e32f83ff032a0e42297c5a703aa16420c3c47b030e14ba11ac2af04de08d2429c43d0f0d1f9e11e87e682530dec23e812881130c3c14d808890a310fc3c3484f86f604a212dc35904b60d6a27ac32f09e921360f0821c8f63032c3d8484b8c9a15a2424c23905650f5e1eb84868efb1df42b34307860e121a423c3d909052116176856890870a2c197879e908301740ce483f82b21f5a41ec0cb096520ee18087248a3705e428d4839879a1b2a41bc0ad089520d60ad8678906714c40a9815b098520c6369864f0d9520be16b844e905b0b4c11e482b843a193c34e43af8baa16a41d785da9053028403848278c860642412c71f0929208e2ec81610b5120862ec881f876e16a240ec45d0d6d206e11e83929033))) (q (ReplayFast.packedGroup 6 0x19943d345158852110428a82cf089d145628a842909e204342a7c5d10b92174c0f680550df1146e220844e8a2b0ec421484410f7616a2289c7d50e3e01d207ec0fd0cad13c6220882e88cf07fc2ec44298002173a1b7c06310f208fa086c10d0bb50abe21a847d08fe1b6c157410d821a16342208219091e0dbc227410d821a173a1b7c2dd008503fe1b7842901fd0bd608581a08137026c0198694810f0bd4043446589e2058a0d2c6430cda069426b43bb8d0a1a1a19ac44b0bb50cce10f821d004e153a195c1530bc10ade223886c8233117408c424d85e20caa0b3c1a302cd08d622282348477111c435422f822a16e2111c82d089d07fe00081938766176a0b6c3b50b51019e033801e82c702fc0384121818e058c111411b83fe165208cc46508ce108c08c410d8002176a032c121083d000602d800100ca04342eb86df0d1e20b408d415f81ea171a086c38500ca0dfc02d848f054222cc207810d0eca15dc31c83ba821b016c00080650bba15442c6843f0f761724428810c80cb175402d8065087a00042a887bb10a616342e485d100aa01bc2ca81cf0b961afc0a0c5af09e501be05f87970ddd01962ea85dd06a6146c00083990b1217242eb814102be016c0008589045a146c16982b10b9207b42cf85950bae050438e862b085e10ac22e840f022a064c2df816d00ca19b433384930e3605e41fa83290b96205c1b3884f0cb90196116878303da016c28285150aea087c2b4817101760bb4181853100ca0db4289806f04e608ec126419383da1a742ba857b0cce149c363415f83da11742e8823d00aa10b41c5819307ea1ccc15b414180b600042c485d70b9207b428d845d081e04543c385d1047a015411681930a220ccc19a815f00cb07b422e80650a0a141c321866d0c9a084c0c8849302e20c0c0a0406583da1174369821f00ca08ba2c4c2bf0bad043608685d08a37000402d85510b1913de1d485d4856f10b4145805503221bec15b430981760c2226ec1ed0b9110360da858c87a30c7c03940018b52016c000848f05421d444448135887a0fa44288639047a0e0c119825304fe103420f8603026a221a000c0010bb90eee1198253081908be063862e800300042d4415f80aa07b422e882b0d3a01940ad8575098a190c27384d7032205ec080410d83da11743df85330a5a198c287864d0b0e087410f86cb0ad21c6c24983f7004e0eec26e4001904213dc2ff838500da117402d840f043204340db87110b921b7c228882d05a607b42ea842d0ba20004117828b00aa0f6c1e8815502be064c36782b4821b016c08682d30d1e1d42086c10d09d310fc3a8410d847a043422e805b05421d441ba838b07ea13a4249858b0b0a143c326821d0d9605441e6841f0a361aa2274c4e90b2a079c2e5858903fd064e299866309f2161c0c98190828305041274621817e13542af44f780b61d4421f87870bfe13dc30145ff874a175a2a7c09906a913de2c682dd077f06b422b422f843a1414295864300aa135c394874b0dc100060f6845d090613dc41885750af602ec06381550c8619b42a784b3098600042498559045e0fe41df838089d302fc18284e881cb039408044d589aa01c22cfc0bf0b3d17d6327855e8bdf0c6c24645af8c761bba2bbc44307d218e41c1451b84fe08ca26ec3030d9d136e1458848838b0bcc2424039807207121f2c3d90b41016e02d85d28613031c261407b8c8619b428d83e50925016e247821900f6016c1844065827204f4334405b89b6079c2e581ed0b9206040ef85dd0086163402d81ab0336147402784dd0f9e0cbc03285d089bb218c2a4405b8bba0bec22e85770b52177417d85690afe15ec25c852703a6016c287877080b71f3c19781f103da1984265805b0de9136e2ee845d008619442c6430980f616ba08cc3090a2d03ee31d85168003000407d407b8bde174c08c85a90bea01ec0f6827b8b9209260d587f280f701ec2ca82fd0192087c28385090a1a18ec2698545049101ee2d4808b039e1d6c2e58469087a032410f87bb0a0a14342e4864309f619b42a2817903e61afc28d8051092601ec0e086c50282021409384db09ba1cdc13d84aa8beb17bc2e980c90bb6112c2b785670ada12e431d85450c82079c2e581cf0b2a0bf412441198bde174c06481190b2a0bf4274c6e909a2134c26f863b0a12023c1548225043e1ddc3b8800904c2056404e4119839e1d6c2e5815908d2079c35e85050a1219b4274849307ea003c1d88119074a175407c866b0bad17be021858c84930aa41ae824900ed17863ec88348b3f0c1431044cd8ed62244407428f851a0a3c04244558bfe167a196c467065a1252021c0430bbd101e36a88330f810a8e36a87d9106a1f02021c0430ba5064e2f08492817b03d40eb40498ed60fa426640438b9a02f42038703008617242ed81ed0bea012405ec5cf0b9a1bb405e85ef03da229c20381b505aa1a842ee845d05f615a42ba857b0c8619b4293871b09260ca41fa8455085a10bc16282c30baa013c11f822d071a0a8c07c8427032517be02185ef0482179416a86748ddb02f42d746758086101c17d85690af6149c0da86a10dda179a2d7c5dd0f02176a266c881070502f620380bd036a1fca1a9c5d501970ea42ec40bd8b9e17342d781ed00da176c22586410aca159c05e80cb018a) (q (ReplayFast.packedGroup 6 0x128c02a83290d92071429980870f72143c29881d883e3026c2e585c903be07a40f5847b0d72128c19481c5079e021c02d84830ba21444299850f0a621f4c0ecc3090449026e2e5847b0136117c23085d903be12843f583fd0b9207c40ef81e903d6076433c41f184ae095208cc169083d026e2e5847b03be0864036809b03d217b42f584a10fd60ff41ff82550bd20e642f386df07d607ec0db409b8b9611ec0ef84a30652026c0f580970142046414584ba8137172c23d85d9043201b40ef803303fe07c40db84a107fe051c01082330dbe026c2ea42338c3a0e942dd41ff83be172c23d803303e2120c1e681fb89460d1c0a381690ab907c60ef86b909460ca40e286dd03b300840a341c58aea14ac3ac41998efa112a066c62d068605fc25280cd0b31059623b847904aa0d0c0bf84a50b2e03361ff80cd009e05920bfc34302e309fc18e817080d30b4c0344171894a0da4201862a82cb0d0c21a881482bf03240b2813b02be02943e688370a850596064869e82bf0bec06480330dba07ec280808d0a0e15042fd87d6828f128c250834710bd04f606482fb0ada15141ae85670c9a15bc28787d700b61214396802908be096209ac6790f721dba097c72f0f5d0496181809c82331ae42f2409d87be121a003c305000e0894283863b0c9a145c2af4007860a04642bf857b097213842938077011e0aa4012800704c2027208cc3050abe121c28b85290972138403b808f004a001c132809c819b18842118798817b1a642a087cc8137016c0b8867906060f6c243408d8c9a016c24284870426117c12f84b0810f0c0c1eb405b88c20712019c037089615942b785670cda143c326805b043a087c01380bb010e00ca02dc893006600dc225856f0a1e016c10f80bb043a009c2b2866d0ace1934043c45d0e4a1b2c24982f3060604f43ba405b806e00cc3c2805b006700cc2ee405b83de07c401b844b0ace193439282f30606046c3ec805b018e19e202dc0370e4a0c0c179844b0ace19342b7850f06560892019c0370896159c31d856f0a1e1594336805b069e120401980870b96079c234875f043a087c2498027027a02f2043c033019901260bf81250d8900ce3fa8475037a012401b844b0ace18ec2b784e10972143c05f8163043e089403b804f03be07b40f881ef004a119c26e818105ea023401984c3013613640438204811b0234176876b0baa0e5c2eb40bd82320cdc24a4049806e112c2b7850f00b60a8402480bd02561d74066c037089615bc287812f0b9502f6240806d017a03341e88590819b1204066853507a2164a066c48107a2166205ec0bf025e08942d285ac80931fd40e685a9006e112c2b780bf0a1e178c112404383fe1764024803701fa04d41f48043019a172a024c893008703f409a8043006e112423a84cd045d010e0ff85d90092022c09a803701fa010c10c83e902ca02f42d681e7019b11a422585650ade19b42878493043a0fd40a884188093057c09a858d006e07fc07e8043069e112c0a3852f00920334234819902ca1eb20ccc6a30b89051e01b844b0ace18ec2b7850f0aca19b409a858d03fe03f4021834f009208740a9833302321252024c48f03be079c0f680490bd605940cc4049809216840e785f08093110c1f4863902ca16b42cc857703520124119843708e209fc380814682cb11d43b5831b046615da09ac1350b52057e1dc8036826b03f40b2815f02ca04d408a8043069e117401b81ff08961e1406641658bba04d4021834f08ba00dc22587850aca15bc336850f043a087c0ad81530eae0d5209ac1e70b9607b42c685c903be06040d48701100a00da066c5650ade19b42878493043a087c09e80270eae059427280cc821b1e142ee4043891e0864021805b0b1d03f62ea83ad006d03d610c81d8806f176c07a8429008200dc07a810d0b7210f43dd854e806f00dc07a842900830b3c3554037806e03d408685130082172c07e85b3000216c42a582a681fb08f409a80fd04f611a415585050cda0e94249860f07ea1c9a155c12f0d7a115207ec0fd0c1104d621e848f111220bc09a40418b5210a4155800f039e1d0402042ab88ea0c5c3b58888854f16d413dc5810e8508ee06485d2808315c410f403781ea07b413d810d01ea079c2e5851500da123c10c804108520b3c2e38295059e11d40c082a706ea08fc01b83170475010607a81e70b96077c0f68515085211d421e85c903020104227876b06420c44155834c808308f424780410d5d152e21e882e8a2b07b413d85138ea216a201fc2cb007e0baa131c6cb0ad2098c171877a89eb0bc41e9c3df07a6147a256c47d0a950a36179828d0e0d03d62ed80f50bb90d3612a880d0a9503d628a810d085216e41a687bd09ea0b3c14a80f50ba611742e485bf03da195c28985050a0e0034333864d02f605f43ec84ac89eb1ef42e9845d0b9217440f68055065e13d435b437987d60e0a1a6c5150b161a3a01bc295030210fc11f8671069a00dc23f843b06f200122c5c5b90852145408682cf047a17841ba838b07ea0b3c22e85d30b5217443c6870f0b1517862ff85a883bb08640ee423b852a1b5c2a5823a8aa301542a845c7836e1a822a8c6430a5615422dcc4290a2a10fc41743f187e2107a2cfc66d0c861c5228ac5150ba9144e06485128aa31f2426b44f589ea) (ReplayFast.packedGroup 6 0xcc2ba857f0c86143c0c8821f043a02ec09c84b30a7a0a3419c405182f2001c22585650ade159c32184fb0a1e18ec0c7818d03e6087c10e80510272031c18484b309b209740e08085051e0b94152402b80ee09fc015841a812f0a6c3954053800e00cc029408d893e0ff412a8077863a1da2029c0c905f6194410f842508c21414283850d0c8602342a2818f0a761f3c029833a80d703243204025810e016c3dc4007800e00cc2ef401384de0fcc3ef400b8376066a003c03300da00941458097017a001c2ed800b0ba60324225869f0ace18ec39e85950bb6112c2b685450aca14ac09d80a10b921bc40ef82190946128419483f5115601f41ac804f0dba130c1768897002610c40cd81a10376042c26d85d6802711ac246875b079a0574093876506e20f0a005c025012e001c2ed80330de2077c25183290016165405f844b0ade159c09784b90c7601dc121868680171bc425087eb0bb6004c22185d5075e002c25087eb07fa09541f681fa80270c7c378848d078a1d1c12a85d507da002e1d385d8800f009404b80bd0b9200cc378828b0562077c150806d09460ca403585d30192041c00585950026001c02784ba8027208c29087d6800f009404b806d05420ac405e85c900d6041c0ef80330de2001c2bc809a8017009404b806d05420ac405e85c900d6041c2d485d30192077c01980070af2002c0098161044a142426986f4802721ec37885d90d4a0ff408985d704aa0c4c246839b0ec9002e0458025012e01b415082b1017a172403581070b52174c06481df00661bc42518329000e15e408c8161044a141c284850d09d6134c2a2800b04b60d641ad82ed05de09f40e7848d0b961d6c1e680128233013c0ef82b10bb2026e352809a82270fb419286a6820f06ac16f845880d7009404b80bd0b92077c01986f109460ca4003857905160ac4083806b0b2a02fc25d809703be02f42e480070af2041c08985a90bb21fac08c840504aa21a41d54119804a025c0ef80bd0b92001c2bc80330de20ac402781130542026e3a284a301360682089c2bf0f7a181a035c5d900661bc4251834710f601b418f848d078a207c15f806b0811041e35280ed8f76178205ec025012e077c0f085cb00aa00cc37884a30652144429984b902c61fd204dc14d0226000c076843b05d20a7a012c5d1012e009404d819303be00cc04b86f10d7200942e9809b03c2172400385790f76029625485a88137077c01986f10d72174c06481e10b9206f400382190bb21a9443084a30942175c194834907fa095404d85db089615b42a2835905da1e441cf409b87da15e43538325017a075a04bc0070bb900960128007013617442e581df000e177435c85d309460ca40e7859d0b2a148442c402583be001c08380250bb2001c04d81df0ba2025c25080a507fe178204bc033000e026c0c585db0ba60324430802108961a7c2b7813b0972025a012c5d903be001c083809b0432174401285cb094612841a4834b08060ff403685dd0ba6095400f83ed0502073c08c85950b5206dc3a786df0ba900960ef8007020e17240f581e90bb600942e941318e7e159a012c0c900661a7c225856f0ace15b425c863b0a8a01dc0988025095614ec19d824b06b5041e04d86b90ba1026e237847b0be5001e01980070bbd00a616f844e800f001c23d845b02d2026c0c585d30b96032417d81e303ca12142bf857b0afa143c25c85270a8a074c1ae86c101920894014869500e1001e00381690ba6228c083411b8d32141a083c09b0b9606040b485d3000e0a2c0ef81070bb6128c19487cf0f3e14fc2a4852b0a1e1b24027819b035616a441f811a812f025c36e40bd850205bc1f840a583561eec15e8456800f05a42e982fb0ba2026c0c5815f0bb2001c23181e303ca12142bf857b0a1e12e429387b103a61a5437a40078b9605a42e8815f0ba60bec0648033017a029400382250a0e1934046805b0e1902f606480bc82bf026c0ef84a3094221841a483fd04aa0a040ef84a3065205a42e987cf0a8219342a4850f05f61f5c2438151079a107a083c1690ba6026c0c5815e80d700740d5810700d61ab204bc097105105c6377879b09b505a604d81df043201b40ec81ff08f6172c0cc823308f211dc12a8437089205fc0b885d106520d1c24c88ab009e066c0dd8169102d06660cc85948143028405288aa83ff07fc2ec83b303b108ce1d985d883ff07640ef86b9094612842e8832907fe04bc11c85d683b3026c0ef85db03b210dc0ff881f03561ef4380860683ff10ac21985d904461eec2d487170bfd07c638b85d683b307642ec85db0136077c0f8881e800f176409d815d000e17640ae811a83e306ac3de851d0baa1e3c38083950bad07660ef813d89421fac1fe83ff04aa175c09e83eb114904f625083ff0bae07ec09ac3a50b51026e04d81350b9207a40f5844b027a174a09ac5c90136077c0f085cb08f61ae42e880550b0622aa04dc761013617240f581e90b9611ec0ef81d908c2117c0f885d908c2117c2e980c905f609dc1ae85490a82143c3268087026907c625184a108060ca42e980c905f61f3c25b85410ba21934109834b090e007c12f873083b3026c2e5847b03be174c06482fb0b0618f204dc09b0b9611ec0f885c908c2117c0ef81e903d6076209ac46108be04d20ecc6b90ba2)))) (q (q (ReplayFast.packedGroup 6 0xa60118015001210ac43285dd0bae110c1cf4023802a002400dc5790bb5005600d84490112006c22480bd005601ac1a180090856005443280188037006c00485db087e0d4a00dc077001210bc215886510ba176a00cc42f10290056004842b0d7208343ed840306861de403380bd014a112c05b85670c8e1934176869b0ad5003628285070c8619340c7842507a90026014801b0106003405f80070f76174c03b85dd0012086c28484d30119002617e80bf007e137c31d808f055216a4011800904c205640aa80150b7e12f40e68018807f134404640298036003405f80070052174c10f850909a617443ca85c8805300a400d80330106003405f800700a21bc402985d305fa00fa029c44f00ea0ffc3f98119023e220c442881706f60952014c029003600342e982fd017e001c01fc5d90c021bf2014c03f00da006c1508029010500fe041801b001a0864036803f036e1b7c2d485d30e9e175201fc03301060144228823f0036003404582a10bae17242e9803f114a1e4419383e904d2019201fc349053600fc165873d009e046a028c01b0b92174c02985dc8037020c00682a100a201bc15f809b00d20ac400d823d01420f9c1ba86df10d20e3c0ca88728137088c04d401b817e001c00d83b70dd2188c268863b0da101be357806900a2020c00687bb00de02862d486e909a218ec37785d4811b1ba42d4406f80d20144150806f07d221a4097406f81061eec00685a90dd2134431d86d1074a187a034c0510106088c04685d080a3020c00680510f0e08f42e885c9000e015403781630f26133c07c882680a301b40418051001a02fc11f8069016202842d583b70bd5028600380a1044102c62e885c9017e001c050806f043620042ec405180660144378800d0542086405880b901f60fa4097c6390f6903ee2e885c900df015403785d480a301b4041800d044601a42ee85d100a2172200dc5bd060a087c00d80fb0a0d020e00680bf029900662e580830031046e32c816281db08540a340bd817e0292058c6b9068621c40a7877910ca02e405e8217016208fc165829b04a902f605c83430ef21ae412a830d0536070c17540b987da17ba052c0070c81014614580550f3100fe0038289084e0b2c0278464803717d410f400d80a2174c00d800d03260ea42ea87bd0149003600d80510ba603242ca800d000e1764089813b0f761d742d48159043614342a2803f05da0c4c12a877906520d5c13986d8807f1eec2d486a707621d9200dc0510ba603242ca8033001a1bc4003801b043e142c28684c10a8a00fc17686fc807f0324353875b079a057413c841307ea1e8200dc00d0b2a176408980510ba600cc3788219039e172c01f8313091609541fe8779094202d400d8217028a0a1420d403f8b9205e401985d901921bc4003806d0d4e0f8c12a80b907fe08fc01f86450ba102e6441849f0ba20ca405c403f85360d2401f40518b2a003402880bd0bb2064c07680bd863e02f43534051801a16540e785cb063e1a9c019875b0de2172408d840f02ba04bc02885da825f172c2e48179000e08643c385d101721c2c19480b709460da400d826b050d046e18f86a70bb202f608983e304aa0cfc4388403082a18ac1b440a98152085a006c5dd001a01de00385d30192046c10f400d801a01dc05e80ed8bb203b4084c5d7057e207a076c5d9103e1ef445240bd80ee088c076809b8b4e1142046c69105a60d0c42a82c9086a065c35c40778112192c2ca85db000e19042ed80b700ee08f42e887210baa021e225822d077501de1ff834310ca220c03b847704a9021619484da801b00ac046800d013501d622783ff07220e3415d8452801b086405e85c9069e001c2ec87870ba2015404280bb043e01d42828507001a190c32684d7079e021c02d812e810b00cc08480c7004a1414283852b0c9a14441e7808700b612c429d8338804b001c0198157043a12cc012853d038a0ce4230808482130154003821f00ea14141228550817b088c3e583ff0e2e197c1c886330866042435d8561042d0236046809b047e01b403485c90142001c2eb85d90ba21efc10f821d0a5a02ec3268024811b023404dc5c90ba6014e04d8052811b01b411f8069000e00cc2e4834f0b2a175c2e883a5017a16a42e5847b027a083c35d862b011a127431940a18a0a14ac2eb87bf0ba100ae050802b0113001c2ed844b0ade143c10f80bb011102862ed806b80d6174a044c007043a176c22585670c9a00942ec402b869e001c019802b0ba2176c22585650ade159c287864d043e087402d80bb018e02842e4402b8b2a0d0c0a680b700ee022401585da81130d0c23d808910ce1f6a0a6c007027719042ed412f82fa05ec31b4119889e0ffc3db87ca817b118c145805502f2063c05c880b09e613f431d81bf017a0702066c7e309ad025e31f86bc80570d0c00380cd012e116c23c8477093609540158077079a02dc3298482812f03341a182190fb60ff420182170c5602bc03b809704a9033635c816500a20332046c08d061e191a035c00700d5041e02a8007089622ac2b2856f0ace190c287863b0322087c10e81390176031c0648336817b0b9c04f83c1067208ac29c40a18a56190c02a851103220ce409c855a810b026c003857f010a143c090409b800e0324328821f084a1c22042c055000e) (q (ReplayFast.packedGroup 6 0x174a0bdc3410ba505d619f85d282e30d0c2e9416f84fe174a0b4c3150ba5059e18d85d282cb0c642e940d781ae174a0b1c35f0ba5058616c85d282bf0c5c2e9415985ba174a06cc0d90ba5055e0ab881908ad00e62208039089d053613a82ff06b9040622587250ade159c17882ff0a1e193444a832a81cb0404072407b83ea01ea0a1c09b085a10ac05280ed0942033422b8195042d04960c2884081770df405d811a817f053405f81430e71016e22585670c9a159427d864308ba05e40fa87850d7e1b2c02d81250779019611e806482af114421681f082ab1fc400f414d8126046a0a4c09b0941051e049843a827f0454004413d8136127a09dc05503da112c2b286430aa206940c8823707ea03e409cc389014d041608282990d1104de0b983e3016e106205ac4a1093e106443b80b50d76051410a82168267015435f412f83621b7a096c631089504a614a843a824302cc050411f88060824252406f80de175a08dc8570bad00661c2801880cb01942eb40138026175a03dc07b0bad046617a85d6822f201c2eb4111899a175a087c385045d042e30185d6821318342eb41078d52175a082c2b70bad04062d385d681f7059c2eb40f590f2175a077c1290bad03b63fb85d681cb1f2c2eb40e3901e175a066c5610bad031e08785d6817f138c2eb40bd8e3a175a05dc1050bad02e620085d6816f0fec2eb40b38216175a058c3930bad029e1c885d6814b0e342eb40a1871e175a04fc38b0bad026e1ff85d681270dd42eb408f870a08fa046c1b108a102262318846810f06d436f408388d219f203ec4630ade07840bc850f09f213fc426821f031a06fc0498139004e045c3f080e48087001c0214077890a13d4241407584e2112a02fc29d00be0b1a038c3010ce501be1ff811080d707d42cf4057894205241e5405383ce012e22e85650ade159c336850f0c9a1c6c249821d0d961044131404783f2070404f8494808307dc0df813f092500e6167823c805707843b9402588c615942b7856709f6143c32681bf012608742418137025a18ba00ac5dd0b92005401580250b8500ae004844b005615bc28786570ba500ae004823b0896159c326869f02b613b42e940258012112c2b685450ace19342b7850f0cae1f5c0ef81e109da170403e847b0b0500562ee802b001200542df85c9069e123c01c80bb018e174402a844b0aca15bc2b3852b0a1e1934010802480730d3c24785d100aa112c34f85650ade159c0ad81530a56143c326821f03d6009625584b30a760094242848307a60a4417182b4804b108c2308339056900860f481530439005600a85bf00da12d401080b7017e01ac176831907ca121a010c219068617640ae83d90cee120c176845b00d6008435c849f029e18aa010c2cd06860a54162806b06ca029c0124015859a0d0c14a82c500a61de432a806b06ca029c11f828310fe1462004c5a90bb6002400a802b039a172c12481d50b2a01042e485d102f2078426b86430a0a1bda004c5a90bb600ac22087bb0056005401c804703be176c003820f0422172400f802100de1744004805501921b9c03884cf0c8614ac2a884d700ae06440bd8139098a139c1c38100807300ac00a8039008f03d402380ee8073005403681cb009611ec0998189007101be167851a80d70b342ab40158b52176c01584410f760052034c6db06f10196085886e804b00b4071401580d2176c00a8025005617242df80bf087a11bc0ae86ab00ce2164286854504f21bf43d987a105da0ca41fa848d0eaa0192033c2d70ba500960128594802b01a42ed80250b2a172403580150bb2174403384cf0f29019e02a823d0c8614ac037806703220ffc1e4406f83be1d5435283290fa2175a035c041005501a60ee80258b5200942ed802b0356110422840258b7e172401285db0056073c2e5846f064601a40bc81e10a96174c064806b0ba2015433d406b859e0a5411a406988de10f4246837f0eca057435584f1059e174c25785d080cb0f340ba403388de1daa012c5c90b7e00942ed85dd0192019410f85050a0e190c326802b00d200cc2ea85d107ba0332019c2cf0a0e1934220854d0baa0f74243848305da108401987aa80d320242d440678ba2175c11c855080cb07842e5802b00ce110403682cf00c9019e2e8805503c2172c23d81df00d6019c2ec80690a0a141c28583d902ba14ac32684c10906108c15a832906a2129a035c05503c2172c23d81df01921d54250832907fe01ac3ec85d70472093415c85330a56143c29f825b080d01ae06484d480d3019c2ec87f90a0d019e42c85d880cb0a5440180b3030e08fa029c2cd0cb500ce11483808057001c2e740258bb6005600380098b9e1fb441785d2800f00cc2ef80070056002400a8087089202240144015800e01ac00a80070056002422585670c76029405b8025089210ac150806d040a0bb4170856301d900ae00a85d0804b001c00a80250ba2172405e8106805321d42ee4025800e112405e802a801b0ca40b840078012006c03b8053002a00241a785d10bb6176421f85d5000e17240148108800f001c02a800d043e048405d802480a70054004842d10b6175c014c0090bb6008e21f88a4802b00a40118009002a17642ee844311310146028843d048d0146312843f0c3100fe00f86bb0fdd00a6014806b0045) (ReplayFast.packedGroup 6 0xe64058408782f2050426b4085889200242ef80370b9a10fc2ea81b1011d006600485df089200dc00c85cc807310fc22480090bbe00dc2e680190169002601c858d0012176404284f7010e1b7c0d681c4810b002445940398012176401c803f887e13da01cc44f007202ec2e481a70dbe00fa033c1c70112172a01fc0390176172410381a7007e1d4c2e880670b9e00242ea85af0a5a023c2c48085078d02ee01f87530ba200e400485d909ee062c097807f80ba16a201fc039003200fc037c08d0b5100fe0048888807300242ec84490b9a04fc40f40098012115c004868f007e16342ea80c700721fb400c80070b9900e62278009801222a4228842d085603b2004c00900fe1632004c06f0b9a113422480bb000e002401c85ce817f001c2c6406f889a02340d385a90762175403780cb013602fc441881281971134046813480df113404685a9007206cc226808d0b5206ec03740c78b1a031c2268111017604d407240c78b1a11241d885a90012017c2e6406f822a04441d2806e81771124046813f0b9900e61d28038816b056401f408f876216a2041c7190ba100fe1df85d50b92113c01f85cd0366115a01fc7ed0892006c2178219006e177c041803f0b96118c0bc81e101761764063808f03ca174414580ff0169031e215842d0292050c0a5811a81770784231844907aa15fc287876d016b16a43408456807f020c22480370bbe1fb411680cb0fda10ac21680b5065205c40bf85d1047a00fc14581f1030e0374424819b0a5a0bb43e140b58856128c10786bb01a606d2041c449006e177c21583a90bb202d40418329073204f205ac44900361fb42e584630f15020e224801b0fda00dc2ef83a90bb20bec116842b00da084c28385410cde16540e585bf0732055c0a4840d03be1af42d4404f828a1282011c753003310fc2ea83a90bb210ac21684e90b52017c00c802301d9006621f85d500320e642c440198882112400d87ed087e175402f80b50376177c22e82fb045a10b42e48569042615d42bd84f30b0a149c3798595038e172c041807b0d7e0ca40278018816b112400d85df0fda21f4308406b852a01aa059c0cd0136106436680b4816316242e4406b832601aa051c0cf01ad00be01781b6812311a403d4081877a1afa03cc46105e21c8a032c0070c0a028c29284c480571594321802b00f90186039806080c7047c06a81aa80c3110c0a3403988a200e4072405f8362115a02ec11505620e94085404581aa089a018c1a3022e1a2200bc175032e06aa002c3ad0bb5000600080fd0bbe017c2ea82b1000a17641cc80648023037400b400589ee000600081a903d2176c00283a1016500160d481250d11000603185a3008a017400280f1008a017400281030352018403185cf0002177c0c180310022048c1a94063808a017400280450bb6078c07e85df0baa0e9c2ec8399017501160d487a900c601142e7805f0d6a172c05983a10bb61fcc45185dc80c7010c022c0450101017e0d485d100c61a5c02f808f0166102c002405f8ba2017c16a80790bb5010e2e780430bbd01e62e8805f05a201e42e740818352067203cc0790ba2017c168804300c6024416580810352177c24e83a1016602c421c86e2812317440d480630d2e0a74002405f8352174403186970122017c002409186de1742040c7a50ba101e62e680790742031a03cc1a900f2018c349811d01a211b40404079812201e407d4091835203ec030868d00ba166a00bc19b0122005a07dc1a90d26034408e80810bb60b6c07d8158823b06a408e80110406067a07dc0fb0352031c3a485cf0fe6186c2e883990482186207dc2070f11031e07d80110e8a031a069c0dd01a6007a0a7c6f100e603f2054c49f0946085435d814f015107de0ad8153098907260f6804a814f1ce405341398392177409c81ed0b9a07d42e581f7089507e60e3859483ef159c32681c70e2616520f9c1c70b99072609c81f503da172c0e485cc82730cc419786430a5619b435b84970d86108c1fa818d056603e411b813881bf037c11341eb896a18d20f4c1590d41079e222815f09190426009815f021107960b88753058503d607a81e380ba1a220ebc12b03ad035e06b801e83bb0e0c133841681c3079425f40d581aa038400f41d983b21daa0dac187036904463a9823c81df065c0b3825481d301cc0884003812602dc1f0847d079603bc00180e9000906f607080d5037907360ba8254838b1b9408540738de207642248037039a11d40ec84490de200dc24481c508e611c4219848104aa17343ee86ff04da06cc03941d583aa17320ecc1d901ee17320ecc6f1038a075602185ce81ef176c1dc80f683a705bc0cd40f783a616a2001c00301ed074e35985db0466122421981730e0a1f7208bc1170166102c11e41cd8b9a04bc2ed41c588e211cc36d847308e210cc3b387dc8343061c358402d834a00b40d041bd803e1b3405c841c808311a4020404788d2011a00ac115002901a6128806883770d3c16f41b7869e0a120dac36b0ba506ae1b485d2834b0d9c2e941a186ca174a0cdc36d0ba5037606e85d281c303842e940cf819e174a069c0d30ba5035606a85d283330cf42e94197861a174a0cac30b0ba5037e06f85d283270b342e9418986c6174a0c3c2830ba506161b085d283030d142e9417f868e))) (q (ReplayFast.packedGroup 6 0x1722012c03f00560104012406583c2172a022c09f008a08f2028c05700d100460fe81870021012602485ce809f0e8401f4045807201ba00fc06700ca007a017c051009e0952009c033001a01cc02283e9002602dc01740718a8e04a2026c08b009901be24f85de80d312842ef40678416177a032c2090bbd018e1a485de80bb08042ef40578136177a028c4790bbd013e23b85de808f11ec2ef404580120112009c443002500de3bf80368087111c1574033913600fa014c08b00cd009e223825300d1001e00385cf008e17740218027004615bc28781df0a6e1d72013c0230ada15140a784a3065219bc3ae4007809e172c2e780230ade143c003858d004e189c2e4800102d9009e2e780230ade143c02785cb01c2010c2b28643008e1774003858d0892176401382ed05de0be401985d5075e00042e4884d02f2078420381f7031e01bc26585f6804f17742e5814f000e163410c802703ae00a402883fd000212842d481df012d009e013802280a3008c2b685450ace18ec2b7850f0aca190c2e4884d02f207840a9805c809f173c0118567009e165417e80510e9a1752028c5cf004615b42a2804f0b2a0bf4062835d04e615bc28780470bba0dfc2ce822502a205742ec8765083d013e02381cf0bb9011e2e782fb00e900e60b885de805f00bc20b4021888e041c05c80b701aa1b6c0ca8021030e007c0bd82ad034900b622381690461003601f8009001a065c0ec889a80170464005400d801a177c004802d00f600e4023800903b2110c1f4809302ce057c3da40398bbe0eb401c4047805a00342ef8009074201ea01cc0fd0bf100b600480470fca00e40b9841f02de0954359813703ce0e6401686168073002402385bb009e00e400481d9088603dc084404f8012043a023c0470746011c02880e9008e013a028c00902be0764027c3b9075a16da023c40f074204dc02383a1026e05cc20f816f04a900b61f1825306ee110c3da401780e2037a006c057002e0fb40e6802d001a018c0d08064808f0eb430a4017802e015c077800d00c605fc366841e805b015c0774017801a061c358846f00ca05fc0aa400d88de0034023802d02ce05bc0e98017009e02ac20f404f8806013c20d4017801a11bc00b404787da00b6006805708de09540ba8197002f069401680a8801b005c0ba87e508de02cc00b81630d4e120400683a100a1003623781e70b9e002400b8171001a0e84305401780ae11bc00b816f030e0624032849f082a100c353801f085e02bc023406588de128a00bc46f002e128a023c2eb04a9005e2e6807d00ae005c003858d01ba03bc0d5401780ae005c02385ce802f01f400e805707da019412a80170146075c2e781c3052d01f6237805701de02a40d5405788de015c1fe849e80af0ff436c817f07c611bc0c281870d4e007c2168056802b172400a85dc80f700dc2fe407982ca165203bc0d90b2901c60d785a880df11ac2814047891e20440238254802304ac00840678256076a032c3ef0b7d009e1168130804b05e40f0863f043e213401380250895017e1f581dc80bb01940c7404b806e112c02585670c9a15bc287845d020201dc324822480971594336845d07ee07bc02540598c9a01c43414049832a0952014c481091e175401487910626044c12a4047888a0c843534041873a01f201ac13903ea05e423185690aea15f41d083b309f619b42a28049037e0704023832d09260104093824f07f205342aa85530ab20dcc26c84b30992030c14780350525015602a82ff0e4901560fa817908c6112c2b281eb00f2190c27d8080808b0764071861301d100fe00485da80730ec430b4021837a107c0d5817b0d99006e07985be8033165403381d0802b00242ed818b025612042e680390036112c2b2856f0ace190c295850f0c9a008400c86bd043e16a4022803f002a04ec2ef404581320254314403f843a056c3ec88b109660bdc1e983070a3d006600485db0b9a0ecc2ec81df03c207b42e585df08f6006201cc0090bb60e8400285d500461734004818b025612042ed81c90bbe00e42c68015111900160048004807301b42e680230012176c03e85cb0392177c23d856f0a1e1594321803903be0ecc0a485d88073024c10e821f02ba176408d80f90322063404a817d00b207da011c0090669006e22580790ade159c287864d00420a8c17f809c80330e840a440098032112400485df006e173400d85d5011a023a00dc0090bbe112401b85cd003606c400c8450803700242ef8449006e173400d858d03661b7a00dc5a9074a1a3c01f85d1059e173c2d484490012177c01b85cd004617643a480390b92024c07485dd008a172c02a857f09721bac00d40558012177c01185d90d1e00fc2e882cf01d2177422e85cf0f8e00e2022c4690f8e01ec2ba403f889200242ef80370b9a1d2403f40398d1e112400485df006e17343a480190ea6174402e806e804700242ef8019089200dc2e6808d103d006e2ca84490012177c01b81f2803300e42c680090bbe112400d843f0baa1fb421680370b9a006404284e90b5200fc2ec805f02e6008c08885d1010e165436885230c860e6405880bd0142015402280f903be0642043c7ed089200242ef80370b9a13a42d48019007e176402f80230ba200e40b980850b1a10fc2ea81c701b2172c11381df010e) (q (ReplayFast.packedGroup 5 0x177400880170b9a00040074017806600fc2e6858d0056008c2b3864d002e006400d85d907b20ed424185a908b6041200dc0330126111c0138057005e027c094823c803300cc00b85cd0046159c326858d0056024c029804b0b962114021800f047a048200bc049002d00460018005001f01242d44005806200ca001c5dd000616340028015001d001601f8005002216a400e804080231a2c0194005801e00fc2e4888d007e00140b0879d002201442ec4005800a00cc01f80930272174414a879d060200d41d985cb0bb2009c014400f803600ca001c5dd000600cc04984470b9a172400a802b004600942e5800f008e10ec14c87fe801f17342e481c90045002e3418032800700fc00c80030082172408a801d089615942b784b91076003c39282ed0015000e03681150372000c020400b810601ac2e585470085000e01985c90126009c00e844b0aca190c336800300f201dc032800b044e08f4010816b014d00760198093004e015c00f80a5003a1ce2001c0330126009c22381390ba202442e5800304aa11fc0384019807e00b400c805500b200cc04984470b9216a43fd844b0aca159c295864d0c6a172c023805d0a8e00e42b9843b0ba20ca414484c680b300cc2d4844b00b2159a02ac0330b521fec0964019805a112c2b3864d003101461ec812c808700cc04984470326010c094402d807e00cc2ec8093004e01540288057003e05dc43b802d083a0f3413980c080a300cc2ec8093004e20ec22585670c9a014202ac0330bb2024c01385c900aa015c00f802f013e21dc037823d07c2018c12a40558066176404980270896159c326805500a316a40108050801700cc03c81930016069202ac0330bb2024c013813900aa17442e58295005300cc2238547095a1f1421d401780ce00ca008c00d022a05cc0148011002d01261dc803e80830ed42ec403782e600b602b841d102e061c00f400b801a17741948181033201241fa80230aca19b438d81df052a064c22e8009005a024c12a80a5013e0f8407382c100d2173401b80410b92036c00540698d9a1062024c329001a177422e84910b0e02b4011402187ea00342ee803f08ba008419484ef09210086150804f017202dc06a804903561054010803280cf1a0c2d4406583be1c6c19481a50356064c0b081870ba2163410181fd0b9204cc2e54051907219fa00dc01b01b5007e00f802f00a100e601c8572805703ac2a380230ade143c01586f700ca1e3c2e4402b80561d74033402b8a8e019c011856f0a1e01a42ec800d0192087c032802a80d3151c2e580230ade143c313802a80cf008c2ee80418a8e172c012802b8e8a) (ReplayFast.packedGroup 3 0x4f007e000c000800f1119000600080050026173a002c003000a2232001c03f000e00240058007000608ca005c00b000204342e7400b911a00340054003802a10ac0018057002200ba00ac00300ae0112009c0bf0b990036003800d006e08ca006c00d00020752006c1f90002173c2e485dd0b96016c0e8400b802a002a003c03f001a0004003400d801a1cd4000804d007600f400b400d801a112c2b386990bb9001e00385cc801b173c000c001007d0026006823280030004009823280030024000401780c200ca008c05f0065003e07a80328007024c01940018006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2404066 : (runProg 6 (evenMask 217) (s2404066,get4 s2404066 0) p2404066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h36 h44 h52 h58 h59 h64 h74 h82 h94 h100 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2404066 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1583,Z2839,Z4134⟩,⟨Z597,Z2053,Z3158,Z597⟩,⟨(R Z940 u3 3),Z2345,Z3610,(R Z940 u3 3)⟩,⟨(R u121 Z1274 121),(R (R Z2566 u18 18) u58 58),Z3880,(R u121 Z1274 121)⟩⟩,⟨⟨Z334,(R (R Z1630 u30 30) u64 64),(R u57 Z2923 57),Z4162⟩,⟨(R u7 Z722 7),Z2117,(R (R Z3259 u123 123) u128 128),(R u7 Z722 7)⟩,⟨(R u82 Z1007 82),Z2372,Z3699,(R u82 Z1007 82)⟩,⟨(R Z1393 u123 123),(R u52 (R u36 Z2655 36) 52),Z3976,(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R u36 Z1819 36),(R u121 Z2975 121),(R u65 Z431 65)⟩,⟨Z771,Z2214,Z3382,Z771⟩,⟨(R u7 Z1148 7),Z2412,Z3759,(R u7 Z1148 7)⟩,⟨(R Z1470 u30 30),(R u37 Z2719 37),Z4001,(R Z1470 u30 30)⟩⟩,⟨⟨Z525,(R u37 Z1912 37),(R u57 Z3111 57),Z525⟩,⟨Z804,(R Z2273 u100 100),Z3458,Z804⟩,⟨Z1200,Z2463,Z3841,Z1200⟩,⟨Z1554,Z2780,Z4034,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1588,(R Z2855 u103 103),Z4140⟩,⟨Z635,Z2064,(R u94 Z3193 94),Z635⟩,⟨Z950,Z2353,Z3616,Z950⟩,⟨(R u121 Z1280 121),Z2613,Z3885,(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z344 7),Z1712,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 Z344 7)⟩,⟨(R u71 Z739 71),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3318,(R u71 Z739 71)⟩,⟨Z1058,Z2382,Z3715,Z1058⟩,⟨Z1428,(R u52 (R u36 Z2659 36) 52),(R (R Z3981 u26 26) u90 90),Z1428⟩⟩,⟨⟨(R u74 Z479 74),(R u36 Z1831 36),Z3052,(R u74 Z479 74)⟩,⟨Z777,(R Z2221 u123 123),Z3390,Z777⟩,⟨(R u71 Z1169 71),Z2420,Z3764,(R u71 Z1169 71)⟩,⟨(R u94 Z1530 94),(R u101 Z2742 101),(R (R Z4017 u26 26) u90 90),(R u94 Z1530 94)⟩⟩,⟨⟨(R Z540 u67 67),(R u101 Z1933 101),(R u57 Z3118 57),(R Z540 u67 67)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z2313 101),Z3510,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1215,(R Z2485 u128 128),Z3860,Z1215⟩,⟨Z1558,Z2790,Z4045,Z1558⟩⟩⟩,⟨⟨⟨Z184,Z1595,Z2863,Z4149⟩,⟨(R u94 (R u74 Z697 74) 94),(R u57 Z2076 57),(R (R Z3232 u59 59) u64 64),(R u94 (R u74 Z697 74) 94)⟩,⟨(R Z964 u67 67),Z2361,Z3620,(R Z964 u67 67)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2645 u116 116) u123 123),Z3960,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z386,Z1755,(R u121 Z2934 121),Z386⟩,⟨(R u71 Z748 71),Z2170,Z3324,(R u71 Z748 71)⟩,⟨(R (R Z1102 u18 18) u30 30),Z2389,Z3722,(R (R Z1102 u18 18) u30 30)⟩,⟨Z1438,(R u52 (R u36 Z2663 36) 52),Z3990,Z1438⟩⟩,⟨⟨Z496,(R u101 Z1891 101),(R (R (R Z3100 u116 116) u123 123) u128 128),Z496⟩,⟨Z790,Z2253,Z3433,Z790⟩,⟨Z1182,Z2437,Z3801,Z1182⟩,⟨(R u94 Z1540 94),Z2758,(R (R Z4026 u26 26) u90 90),(R u94 Z1540 94)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u101 Z1940 101),(R u121 Z3136 121),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u82 Z894 82),Z2332,Z3572,(R u82 Z894 82)⟩,⟨Z1225,(R u57 Z2493 57),Z3866,Z1225⟩,⟨Z1563,Z2795,Z4061,Z1563⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1606,(R (R Z2907 u116 116) u128 128),Z4156⟩,⟨(R u7 Z714 7),(R u121 Z2100 121),Z3251,(R u7 Z714 7)⟩,⟨(R (R Z991 u18 18) u28 28),Z2368,Z3663,(R (R Z991 u18 18) u28 28)⟩,⟨(R Z1389 u123 123),(R u52 (R u36 Z2650 36) 52),Z3964,(R Z1389 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u36 Z1773 36),(R u121 Z2943 121),(R u74 (R u65 Z418 65) 74)⟩,⟨Z759,(R (R Z2195 u44 44) u59 59),Z3339,Z759⟩,⟨(R u7 Z1135 7),(R Z2406 u39 39),Z3752,(R u7 Z1135 7)⟩,⟨(R Z1444 u90 90),(R u52 (R u36 Z2667 36) 52),Z3994,(R Z1444 u90 90)⟩⟩,⟨⟨(R Z515 u3 3),(R u37 Z1906 37),(R (R Z3104 u116 116) u128 128),(R Z515 u3 3)⟩,⟨Z800,Z2262,Z3443,Z800⟩,⟨Z1193,(R (R Z2458 u44 44) u64 64),Z3825,Z1193⟩,⟨(R u94 (R Z1549 u90 90) 94),Z2768,(R (R Z4030 u26 26) u90 90),(R u94 (R Z1549 u90 90) 94)⟩⟩,⟨⟨(R u74 Z574 74),(R u36 Z2028 36),(R u121 Z3143 121),(R u74 Z574 74)⟩,⟨Z917,Z2340,Z3579,Z917⟩,⟨(R u57 Z1248 57),(R u121 Z2523 121),Z3875,(R u57 Z1248 57)⟩,⟨Z1569,(R Z2829 u39 39),Z4073,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1584,Z2841,Z4135⟩,⟨Z602,Z2057,(R (R (R Z3180 u30 30) u58 58) u64 64),Z602⟩,⟨Z945,Z2346,Z3613,Z945⟩,⟨(R u121 Z1276 121),(R Z2588 u116 116),Z3881,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1631 u28 28) u64 64),(R u57 Z2924 57),Z4163⟩,⟨(R u7 Z723 7),(R (R Z2138 u44 44) u58 58),(R (R Z3260 u123 123) u128 128),(R u7 Z723 7)⟩,⟨(R Z1021 u116 116),Z2374,Z3707,(R Z1021 u116 116)⟩,⟨Z1425,(R u52 Z2656 52),Z3977,Z1425⟩⟩,⟨⟨(R u74 Z467 74),(R u36 Z1822 36),(R u121 Z2977 121),(R u74 Z467 74)⟩,⟨Z773,(R Z2217 u123 123),Z3384,Z773⟩,⟨(R u71 Z1161 71),Z2414,Z3760,(R u71 Z1161 71)⟩,⟨(R u94 Z1476 94),Z2722,Z4010,(R u94 Z1476 94)⟩⟩,⟨⟨Z529,(R u37 Z1913 37),(R u57 Z3112 57),Z529⟩,⟨Z805,(R u37 Z2278 37),Z3469,Z805⟩,⟨Z1202,Z2472,Z3854,Z1202⟩,⟨Z1555,Z2781,Z4041,Z1555⟩⟩⟩,⟨⟨⟨Z155,Z1589,(R Z2856 u103 103),Z4144⟩,⟨Z652,(R u57 Z2067 57),(R u94 Z3204 94),Z652⟩,⟨Z952,Z2356,Z3617,Z952⟩,⟨Z1341,(R (R Z2641 u116 116) u123 123),Z3886,Z1341⟩⟩,⟨⟨(R u71 Z368 71),(R u36 Z1723 36),(R u121 Z2931 121),(R u71 Z368 71)⟩,⟨(R u71 Z740 71),Z2144,Z3319,(R u71 Z740 71)⟩,⟨Z1076,Z2383,Z3716,Z1076⟩,⟨Z1429,(R u52 Z2660 52),Z3982,Z1429⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u52 (R u36 Z1837 36) 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z778,(R Z2222 u123 123),Z3425,Z778⟩,⟨(R u71 Z1172 71),Z2427,Z3769,(R u71 Z1172 71)⟩,⟨(R u94 Z1534 94),Z2748,(R (R Z4018 u26 26) u90 90),(R u94 Z1534 94)⟩⟩,⟨⟨(R Z541 u67 67),(R u101 Z1934 101),(R u57 Z3123 57),(R Z541 u67 67)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2325,Z3528,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1217,(R Z2486 u128 128),Z3861,Z1217⟩,⟨Z1559,Z2791,Z4046,Z1559⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z1597,(R Z2883 u64 64),Z4151⟩,⟨(R u7 Z707 7),(R Z2086 u33 33),(R (R Z3233 u59 59) u64 64),(R u7 Z707 7)⟩,⟨(R Z966 u67 67),Z2365,Z3644,(R Z966 u67 67)⟩,⟨(R Z1367 u59 59),(R Z2646 u123 123),Z3961,(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1760 u66 66) u97 97) u100 100),(R u121 Z2939 121),(R u1 Z398 1)⟩,⟨(R u71 Z749 71),(R (R Z2191 u44 44) u59 59),Z3328,(R u71 Z749 71)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2394,Z3724,(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1439,(R u52 (R u36 Z2664 36) 52),Z3991,Z1439⟩⟩,⟨⟨Z499,(R u101 Z1892 101),(R (R Z3101 u123 123) u128 128),Z499⟩,⟨Z791,Z2255,Z3434,Z791⟩,⟨Z1184,Z2439,Z3820,Z1184⟩,⟨(R u94 Z1542 94),Z2762,(R (R Z4027 u26 26) u90 90),(R u94 Z1542 94)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z2011,(R u121 Z3137 121),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u82 Z897 82),Z2335,Z3574,(R u82 Z897 82)⟩,⟨Z1226,(R Z2511 u33 33),Z3868,Z1226⟩,⟨Z1565,Z2796,Z4063,Z1565⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z1627 u28 28) u30 30),(R Z2909 u128 128),Z4157⟩,⟨(R u7 Z716 7),(R u121 Z2102 121),Z3252,(R u7 Z716 7)⟩,⟨(R u82 Z998 82),Z2369,Z3665,(R u82 Z998 82)⟩,⟨(R Z1390 u123 123),(R u52 Z2651 52),Z3965,(R Z1390 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R u121 Z2945 121) u123 123),(R u74 (R u65 Z421 65) 74)⟩,⟨Z764,Z2201,Z3341,Z764⟩,⟨(R u7 Z1137 7),(R Z2408 u39 39),Z3754,(R u7 Z1137 7)⟩,⟨(R Z1446 u90 90),(R u37 Z2703 37),Z3996,(R Z1446 u90 90)⟩⟩,⟨⟨(R Z519 u3 3),(R u37 Z1907 37),Z3105,(R Z519 u3 3)⟩,⟨Z801,Z2265,Z3446,Z801⟩,⟨Z1196,(R (R Z2460 u44 44) u64 64),Z3829,Z1196⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2770,(R (R Z4031 u26 26) u90 90),(R u94 (R Z1551 u90 90) 94)⟩⟩,⟨⟨(R u74 Z576 74),(R u36 Z2029 36),(R u121 Z3144 121),(R u74 Z576 74)⟩,⟨Z919,Z2341,Z3589,Z919⟩,⟨(R u57 Z1250 57),(R u121 Z2525 121),Z3876,(R u57 Z1250 57)⟩,⟨Z1579,Z2833,Z4074,Z1579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1585,Z2843,Z4137⟩,⟨(R Z621 u5 5),(R (R Z2059 u100 100) u103 103),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z621 u5 5)⟩,⟨Z947,Z2348,Z3614,Z947⟩,⟨(R u121 Z1277 121),Z2594,Z3882,(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2925 57),Z4165⟩,⟨(R u7 Z725 7),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3262 u123 123) u128 128),(R u7 Z725 7)⟩,⟨Z1028,Z2375,Z3708,Z1028⟩,⟨Z1426,(R u52 (R u36 Z2657 36) 52),Z3978,Z1426⟩⟩,⟨⟨(R u74 Z470 74),(R u52 (R u36 Z1828 36) 52),(R u121 Z2978 121),(R u74 Z470 74)⟩,⟨Z774,(R Z2219 u123 123),Z3385,Z774⟩,⟨(R u71 Z1163 71),Z2415,Z3762,(R u71 Z1163 71)⟩,⟨Z1499,(R u101 Z2729 101),Z4013,Z1499⟩⟩,⟨⟨Z535,(R u37 Z1915 37),(R u57 Z3116 57),Z535⟩,⟨(R u1 Z823 1),(R u37 Z2285 37),Z3472,(R u1 Z823 1)⟩,⟨Z1205,(R Z2482 u128 128),Z3858,Z1205⟩,⟨Z1556,Z2783,Z4042,Z1556⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1592,(R Z2858 u103 103),Z4145⟩,⟨(R (R Z675 u10 10) u30 30),(R u57 Z2070 57),(R Z3205 u128 128),(R (R Z675 u10 10) u30 30)⟩,⟨Z958,Z2358,Z3618,Z958⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2642 u116 116) u123 123),(R (R Z3942 u26 26) u90 90),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z369 71),(R u36 Z1726 36),(R u121 Z2932 121),(R u71 Z369 71)⟩,⟨(R u71 Z742 71),(R u74 Z2158 74),Z3321,(R u71 Z742 71)⟩,⟨Z1080,Z2385,Z3718,Z1080⟩,⟨Z1430,(R u52 (R u36 Z2661 36) 52),Z3983,Z1430⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u36 Z1840 36) u44 44),Z3094,(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z780,Z2250,Z3427,Z780⟩,⟨(R u71 Z1174 71),(R Z2432 u103 103),Z3776,(R u71 Z1174 71)⟩,⟨(R u94 Z1535 94),Z2753,(R (R Z4019 u26 26) u90 90),(R u94 Z1535 94)⟩⟩,⟨⟨Z546,(R u101 Z1936 101),(R u57 Z3124 57),Z546⟩,⟨(R u65 Z853 65),Z2329,Z3545,(R u65 Z853 65)⟩,⟨Z1221,(R Z2487 u128 128),Z3863,Z1221⟩,⟨Z1560,Z2793,Z4047,Z1560⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z1598,Z2888,Z4154⟩,⟨(R u7 Z710 7),(R u121 Z2093 121),(R (R Z3234 u59 59) u64 64),(R u7 Z710 7)⟩,⟨Z970,Z2366,Z3652,Z970⟩,⟨Z1372,(R u52 Z2648 52),(R (R Z3962 u26 26) u90 90),Z1372⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z1761 u66 66) u97 97) u100 100),(R u121 Z2940 121),(R u1 Z405 1)⟩,⟨(R u71 Z751 71),(R (R Z2193 u44 44) u59 59),Z3331,(R u71 Z751 71)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2401,Z3742,(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1440,(R u52 Z2665 52),Z3992,Z1440⟩⟩,⟨⟨Z503,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3102 u116 116) u123 123),Z503⟩,⟨Z794,Z2259,Z3437,Z794⟩,⟨Z1187,(R (R Z2456 u44 44) u64 64),Z3821,Z1187⟩,⟨(R u94 Z1546 94),Z2764,(R (R Z4028 u26 26) u90 90),(R u94 Z1546 94)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u36 Z2022 36),(R u121 Z3138 121),(R (R Z571 u28 28) u44 44)⟩,⟨(R u82 Z903 82),Z2336,Z3575,(R u82 Z903 82)⟩,⟨Z1227,(R u121 Z2516 121),Z3873,Z1227⟩,⟨Z1566,Z2806,Z4070,Z1566⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2910 u116 116) u128 128),Z4159⟩,⟨(R u7 Z719 7),(R u121 Z2106 121),Z3257,(R u7 Z719 7)⟩,⟨(R u82 Z999 82),Z2370,Z3666,(R u82 Z999 82)⟩,⟨(R Z1391 u123 123),(R u52 Z2652 52),Z3971,(R Z1391 u123 123)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u121 Z2973 121),(R u74 (R u65 Z422 65) 74)⟩,⟨Z768,Z2203,Z3372,Z768⟩,⟨(R u7 Z1139 7),Z2409,Z3757,(R u7 Z1139 7)⟩,⟨Z1447,(R u37 Z2710 37),Z3997,Z1447⟩⟩,⟨⟨Z522,(R u37 Z1910 37),(R u57 Z3106 57),Z522⟩,⟨Z802,Z2268,Z3449,Z802⟩,⟨Z1197,(R (R Z2461 u44 44) u64 64),Z3830,Z1197⟩,⟨(R u94 (R Z1552 u90 90) 94),Z2771,(R (R Z4032 u26 26) u90 90),(R u94 (R Z1552 u90 90) 94)⟩⟩,⟨⟨Z581,Z2031,(R u121 Z3149 121),Z581⟩,⟨Z922,Z2342,Z3591,Z922⟩,⟨(R u57 Z1251 57),(R u121 Z2529 121),Z3878,(R u57 Z1251 57)⟩,⟨Z1581,Z2834,Z4076,Z1581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1586,Z2850,Z4138⟩,⟨(R Z625 u5 5),(R (R Z2060 u100 100) u103 103),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z625 u5 5)⟩,⟨Z948,Z2349,Z3615,Z948⟩,⟨(R u121 Z1279 121),(R u52 Z2604 52),Z3883,(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1657 u128 128),(R u57 Z2928 57),(R u7 Z342 7)⟩,⟨(R u71 Z736 71),(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z3263 u123 123),(R u71 Z736 71)⟩,⟨Z1032,Z2377,Z3710,Z1032⟩,⟨Z1427,(R u52 Z2658 52),Z3980,Z1427⟩⟩,⟨⟨(R u74 Z473 74),(R u52 (R u36 Z1830 36) 52),(R u121 Z2980 121),(R u74 Z473 74)⟩,⟨Z775,(R Z2220 u123 123),Z3386,Z775⟩,⟨(R u71 Z1165 71),Z2418,Z3763,(R u71 Z1165 71)⟩,⟨(R u94 Z1529 94),(R u101 Z2740 101),Z4015,(R u94 Z1529 94)⟩⟩,⟨⟨Z538,(R u101 Z1932 101),(R u57 Z3117 57),Z538⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z2291 37),Z3501,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1213,(R Z2484 u128 128),Z3859,Z1213⟩,⟨Z1557,Z2784,Z4044,Z1557⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z1594,Z2859,Z4148⟩,⟨(R (R Z678 u10 10) u30 30),(R u57 Z2074 57),Z3211,(R (R Z678 u10 10) u30 30)⟩,⟨Z961,Z2359,Z3619,Z961⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z2644 u116 116) u123 123),Z3951,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z370 71),Z1732,(R u121 Z2933 121),(R u71 Z370 71)⟩,⟨(R u71 Z745 71),Z2164,Z3322,(R u71 Z745 71)⟩,⟨(R (R Z1098 u18 18) u30 30),Z2388,Z3719,(R (R Z1098 u18 18) u30 30)⟩,⟨Z1437,(R u52 Z2662 52),Z3984,Z1437⟩⟩,⟨⟨Z493,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3099 u116 116) u123 123) u128 128),Z493⟩,⟨Z788,Z2252,Z3432,Z788⟩,⟨(R u71 Z1175 71),Z2435,Z3778,(R u71 Z1175 71)⟩,⟨(R u94 Z1536 94),Z2755,(R (R Z4025 u26 26) u90 90),(R u94 Z1536 94)⟩⟩,⟨⟨Z551,(R u101 Z1937 101),(R u121 Z3132 121),Z551⟩,⟨(R u82 Z891 82),Z2330,Z3548,(R u82 Z891 82)⟩,⟨Z1224,(R u57 Z2490 57),Z3864,Z1224⟩,⟨Z1562,Z2794,Z4048,Z1562⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1600,(R (R Z2906 u116 116) u128 128),Z4155⟩,⟨(R u7 Z713 7),(R u121 Z2096 121),(R (R Z3236 u59 59) u64 64),(R u7 Z713 7)⟩,⟨(R u52 Z977 52),Z2367,Z3661,(R u52 Z977 52)⟩,⟨Z1373,(R u52 Z2649 52),Z3963,Z1373⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1765,(R u121 Z2941 121),(R u74 (R u65 Z415 65) 74)⟩,⟨Z758,(R (R Z2194 u44 44) u59 59),Z3333,Z758⟩,⟨(R u7 Z1132 7),(R Z2404 u39 39),Z3746,(R u7 Z1132 7)⟩,⟨(R Z1441 u90 90),(R u52 (R u36 Z2666 36) 52),Z3993,(R Z1441 u90 90)⟩⟩,⟨⟨Z512,Z1905,(R (R (R Z3103 u116 116) u123 123) u128 128),Z512⟩,⟨Z799,Z2261,Z3439,Z799⟩,⟨Z1191,(R Z2457 u44 44),Z3823,Z1191⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2767,(R (R Z4029 u26 26) u90 90),(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z2025,(R u121 Z3142 121),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2339,Z3578,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨Z1228,(R u121 Z2519 121),Z3874,Z1228⟩,⟨Z1568,Z2824,Z4071,Z1568⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2911 u116 116) u128 128),Z4160⟩,⟨(R u7 Z720 7),(R Z2112 u97 97),(R (R Z3258 u123 123) u128 128),(R u7 Z720 7)⟩,⟨Z1001,Z2371,Z3670,Z1001⟩,⟨(R Z1392 u123 123),(R u52 (R u36 Z2653 36) 52),Z3973,(R Z1392 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z2974 121),(R u65 Z424 65)⟩,⟨Z770,Z2205,Z3373,Z770⟩,⟨(R u7 Z1145 7),Z2411,Z3758,(R u7 Z1145 7)⟩,⟨(R Z1469 u30 30),(R u37 Z2712 37),(R (R Z3999 u26 26) u90 90),(R Z1469 u30 30)⟩⟩,⟨⟨Z523,(R u37 Z1911 37),(R u57 Z3110 57),Z523⟩,⟨Z803,(R Z2271 u100 100),Z3452,Z803⟩,⟨Z1199,Z2462,Z3833,Z1199⟩,⟨Z1553,Z2773,(R (R Z4033 u26 26) u90 90),Z1553⟩⟩,⟨⟨(R u74 Z588 74),Z2051,(R u121 Z3150 121),(R u74 Z588 74)⟩,⟨Z926,Z2343,Z3596,Z926⟩,⟨(R u57 Z1253 57),Z2541,Z3879,(R u57 Z1253 57)⟩,⟨Z1582,Z2837,Z4133,Z1582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2404066 ok2404066)
