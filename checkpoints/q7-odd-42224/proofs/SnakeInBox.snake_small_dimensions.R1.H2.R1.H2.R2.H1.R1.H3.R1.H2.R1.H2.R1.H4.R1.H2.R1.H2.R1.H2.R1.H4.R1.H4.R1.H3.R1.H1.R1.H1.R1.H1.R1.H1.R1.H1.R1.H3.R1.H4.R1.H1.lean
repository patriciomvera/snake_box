import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 15504023779) (lf 141839281831940) (lf 141839281831940)) (node (lf 10671579287) (lf 811091) (lf 10671579287) (lf 10671579287)) (node (lf 62126769446929) (lf 3375425) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115691405495) (lf 123155772080156) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1677860873) (lf 1071984270166999206) (lf 1677860873) (lf 1677860873)) (node (lf 29139809902627) (lf 16980599003) (lf 29139809902627) (lf 29139809902627)) (node (lf 12148162724) (lf 3473749) (lf 12148162724) (lf 12148162724)) (node (lf 12101532535098593280008) (lf 102266661453876) (lf 12101532535098593280008) (lf 12101532535098593280008))) (node (node (lf 14161207443) (lf 16040960235) (lf 14161207443) (lf 14161207443)) (node (lf 127005875314855) (lf 2072801) (lf 127005875314855) (lf 127005875314855)) (node (lf 31339638497305) (lf 3457383) (lf 31339638497305) (lf 31339638497305)) (node (lf 12544182333624451366932) (lf 138550679928886) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 30238650343447) (lf 7584210991) (lf 30238650343447) (lf 30238650343447)) (node (lf 128654538793122) (lf 3490065) (lf 128654538793122) (lf 128654538793122)) (node (lf 4362510365) (lf 3441023) (lf 4362510365) (lf 4362510365)) (node (lf 68725987057749) (lf 1884262) (lf 68725987057749) (lf 68725987057749)))) (node (node (node (lf 10872832132) (lf 1876069) (lf 10872832132) (lf 10872832132)) (node (lf 35736342732825) (lf 1859763) (lf 35736342732825) (lf 35736342732825)) (node (lf 3691405347) (lf 3506497) (lf 3691405347) (lf 3691405347)) (node (lf 106115691372703) (lf 138548935098396) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 148437157003280) (lf 62129454243941) (lf 148437157003280) (lf 148437157003280)) (node (lf 125906229436579) (lf 1135045110511911098) (lf 125906229436579) (lf 125906229436579)) (node (lf 12148048020) (lf 3440993) (lf 12148048020) (lf 12148048020)) (node (lf 1925339) (lf 125356405981236) (lf 1925339) (lf 1925339))) (node (node (lf 46731190542357) (lf 1941613) (lf 46731190542357) (lf 46731190542357)) (node (lf 1035923583082487970) (lf 1843393) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1126004372998078634) (lf 3457393) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 138550948364346) (lf 1777753) (lf 1777753))) (node (node (lf 84628054252196339615170568) (lf 13577312605488510992464) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11745452199) (lf 3522841) (lf 11745452199) (lf 11745452199)) (node (lf 8389140509) (lf 100065759117336) (lf 8389140509) (lf 8389140509)) (node (lf 123709890977949) (lf 126458870415456) (lf 123709890977949) (lf 123709890977949)))) (node (node (node (lf 10000343173) (lf 13134568224772871192612) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 974903) (lf 106113677910173) (lf 106113677910173)) (node (lf 12148170915) (lf 3342663) (lf 12148170915) (lf 12148170915)) (node (lf 106115624206496) (lf 105564391079976) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 1187857) (lf 7584161893) (lf 1187857) (lf 1187857)) (node (lf 125906229436549) (lf 8255299679) (lf 125906229436549) (lf 125906229436549)) (node (lf 104465887019158) (lf 3375461) (lf 104465887019158) (lf 104465887019158)) (node (lf 7584096337) (lf 102266795671606) (lf 7584096337) (lf 7584096337))) (node (node (lf 99516339658901) (lf 68726792429645) (lf 99516339658901) (lf 99516339658901)) (node (lf 89464347790445215167578120) (lf 3252619) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 4362559541) (lf 3219847) (lf 4362559541) (lf 4362559541)) (node (lf 6510288921) (lf 125357211287616) (lf 6510288921) (lf 6510288921))) (node (node (lf 720660063086346376) (lf 13577312604388730732592) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16040452263) (lf 3506473) (lf 16040452263) (lf 16040452263)) (node (lf 1564735) (lf 123155503644696) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 138553766936676) (lf 53332690051153) (lf 53332690051153)))) (node (node (node (lf 13221666949) (lf 1044961022799544484) (lf 13221666949) (lf 13221666949)) (node (lf 11208532131) (lf 1024123) (lf 11208532131) (lf 11208532131)) (node (lf 12282388627) (lf 3195211) (lf 12282388627) (lf 12282388627)) (node (lf 21878325319) (lf 125355600674856) (lf 21878325319) (lf 21878325319))) (node (node (lf 10134659219) (lf 15638257893) (lf 10134659219) (lf 10134659219)) (node (lf 30239724216359) (lf 1720442135784439870) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953558569) (lf 3506533) (lf 35737953558569) (lf 35737953558569)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981))) (node (node (lf 117110136283269) (lf 1135039063399416012) (lf 117110136283269) (lf 117110136283269)) (node (lf 1044928033423917192) (lf 3514795) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8389091381) (lf 3473789) (lf 8389091381) (lf 8389091381)) (node (lf 1810525) (lf 123159530176596) (lf 1810525) (lf 1810525))) (node (node (lf 1286173) (lf 974931) (lf 1286173) (lf 1286173)) (node (lf 7583703081) (lf 3424567) (lf 7583703081) (lf 7583703081)) (node (lf 4228341807) (lf 102265050841116) (lf 4228341807) (lf 4228341807)) (lf 1859683)))) (node (node (node (node (lf 1204357) (lf 15369789603) (lf 1204357) (lf 1204357)) (node (lf 12819095707) (lf 811059) (lf 12819095707) (lf 12819095707)) (node (lf 106114751733905) (lf 3408193) (lf 106114751733905) (lf 106114751733905)) (node (lf 106115691405487) (lf 125354795368476) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 2751668233) (lf 127558852821158) (lf 2751668233) (lf 2751668233)) (node (lf 6778331173) (lf 16980598971) (lf 6778331173) (lf 6778331173)) (node (lf 12148162708) (lf 3490133) (lf 12148162708) (lf 12148162708)) (node (lf 181426532859980) (lf 105565196386356) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1220629) (lf 16846266603) (lf 1220629) (lf 1220629)) (node (lf 127005875298467) (lf 2072769) (lf 127005875298467) (lf 127005875298467)) (node (lf 35737953443865) (lf 3375473) (lf 35737953443865) (lf 35737953443865)) (node (lf 12544200349672429617172) (lf 105565599039546) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 86871620378770) (lf 7449960495) (lf 86871620378770) (lf 86871620378770)) (node (lf 892977) (lf 3424537) (lf 892977) (lf 892977)) (node (lf 8389140533) (lf 3473791) (lf 8389140533) (lf 8389140533)) (node (lf 53332555767837) (lf 1966192) (lf 53332555767837) (lf 53332555767837)))) (node (node (node (lf 1089541) (lf 13134568226422340206660) (lf 1089541) (lf 1089541)) (node (lf 53330676293661) (lf 1728691) (lf 53330676293661) (lf 53330676293661)) (node (lf 3691405331) (lf 3522881) (lf 3691405331) (lf 3691405331)) (node (lf 1581121) (lf 98967321215016) (lf 1581121) (lf 1581121))) (node (node (lf 1302673) (lf 7047274597) (lf 1302673) (lf 1302673)) (node (lf 99517145063557) (lf 2072701) (lf 99517145063557) (lf 99517145063557)) (node (lf 93696104730989123407855654) (lf 3490145) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15705260236) (lf 126455917625396) (lf 15705260236) (lf 15705260236))) (node (node (lf 46730922074117) (lf 68727060930661) (lf 46730922074117) (lf 46730922074117)) (node (lf 1035927981531652258) (lf 138554573062336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1126004372998078618) (lf 3482023) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 116561118134336) (lf 6510288981) (lf 6510288981))) (node (node (lf 84628054252200188107210760) (lf 13577312605488510992432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226795) (lf 3408169) (lf 12819226795) (lf 12819226795)) (node (lf 1024053) (lf 105563317338136) (lf 1024053) (lf 1024053)) (node (lf 139103053717661) (lf 131956428636256) (lf 139103053717661) (lf 139103053717661)))) (node (node (node (lf 11074084997) (lf 13134568226422339960868) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893785) (lf 7986798647) (lf 106113677893785) (lf 106113677893785)) (node (lf 12148170899) (lf 3424585) (lf 12148170899) (lf 12148170899)) (node (lf 1613893) (lf 116559507521576) (lf 1613893) (lf 1613893))) (node (node (lf 1140957193) (lf 62129454227497) (lf 1140957193) (lf 1140957193)) (node (lf 1026913085091496068) (lf 7986733119) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100617260679318) (lf 3391845) (lf 100617260679318) (lf 100617260679318)) (node (lf 7583965201) (lf 105565330604086) (lf 7583965201) (lf 7583965201))) (node (node (lf 99516071190661) (lf 8389501029) (lf 99516071190661) (lf 99516071190661)) (node (lf 89464347826477860678582280) (lf 3326211) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 532539) (lf 3391869) (lf 532539) (lf 532539)) (node (lf 123159866671256) (lf 131954281152576) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 102815008792731) (lf 16175194289) (lf 102815008792731) (lf 102815008792731)) (node (lf 16040583343) (lf 3522857) (lf 16040583343) (lf 16040583343)) (node (lf 4362592315) (lf 138548666662936) (lf 4362592315) (lf 4362592315)) (node (lf 12986944728738600517664) (lf 138553901154406) (lf 12986944728738600517664) (lf 12986944728738600517664)))) (node (node (node (lf 13221798021) (lf 1892455) (lf 13221798021) (lf 13221798021)) (node (lf 11476967587) (lf 1007723) (lf 11476967587) (lf 11476967587)) (node (lf 12550824083) (lf 3244363) (lf 12550824083) (lf 12550824083)) (node (lf 5436383241) (lf 131952670539816) (lf 5436383241) (lf 5436383241))) (node (node (lf 10403094675) (lf 15638257833) (lf 10403094675) (lf 10403094675)) (node (lf 56628540153895) (lf 1720442135247568958) (lf 56628540153895) (lf 56628540153895)) (node (lf 35737953558553) (lf 3539301) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995510293) (lf 125356540198966) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 7822122132367603810436) (lf 1957999) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1044931881915957384) (lf 3547567) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1024059) (lf 3506557) (lf 1024059) (lf 1024059)) (node (lf 53332555817045) (lf 125358553464916) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 51129237020685) (lf 1007715) (lf 51129237020685) (lf 51129237020685)) (node (lf 7583834161) (lf 3473719) (lf 7583834161) (lf 7583834161)) (node (lf 4228341791) (lf 105563585773596) (lf 4228341791) (lf 4228341791)) (lf 6913040483)))) (node (node (node (node (lf 1335429) (lf 15772475619) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 2056371) (lf 12819095703) (lf 12819095703)) (node (lf 1080961229026295952) (lf 3440961) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 106115691405471) (lf 126454307012636) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 92918464454789) (lf 130857454854310) (lf 92918464454789) (lf 92918464454789)) (node (lf 6778429477) (lf 16846250171) (lf 6778429477) (lf 6778429477)) (node (lf 99517749035156) (lf 3539285) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794253) (lf 1474612) (lf 1794253) (lf 1794253))) (node (node (lf 29138736029715) (lf 16846282987) (lf 29138736029715) (lf 29138736029715)) (node (lf 127005875364007) (lf 1974497) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531963) (lf 3408241) (lf 1531963) (lf 1531963)) (node (lf 119311307530437) (lf 1523770) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 1253401) (lf 131957436268718) (lf 1253401) (lf 1253401)) (node (lf 11068532859376584917004) (lf 3473689) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 532509) (lf 3539327) (lf 532509) (lf 532509)) (node (lf 68725718556749) (lf 2064508) (lf 68725718556749) (lf 68725718556749)))) (node (node (node (lf 2483200005) (lf 13134568226422340206628) (lf 2483200005) (lf 2483200005)) (node (lf 53328528744465) (lf 137454121795762) (lf 53328528744465) (lf 53328528744465)) (node (lf 12282405043) (lf 3547567) (lf 12282405043) (lf 12282405043)) (node (lf 4362592289) (lf 100066832859176) (lf 4362592289) (lf 4362592289))) (node (node (lf 1433759) (lf 7584161895) (lf 1433759) (lf 1433759)) (node (lf 125906229469349) (lf 1711436586065690716) (lf 125906229469349) (lf 125906229469349)) (node (lf 93696104730989123407855638) (lf 3514795) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906480325) (lf 131953475846196) (lf 15906480325) (lf 15906480325))) (node (node (lf 99516339626131) (lf 7584194661) (lf 99516339626131) (lf 99516339626131)) (node (lf 1384489) (lf 3195139) (lf 1384489) (lf 1384489)) (node (lf 1126004372998013082) (lf 3539313) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287332377) (lf 1572928) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 84628054252200188107194376) (lf 13577312605488510795824) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16040452267) (lf 3424553) (lf 16040452267) (lf 16040452267)) (node (lf 8389042205) (lf 116558433779736) (lf 8389042205) (lf 8389042205)) (node (lf 6510338139) (lf 138553498501216) (lf 6510338139) (lf 6510338139)))) (node (node (node (lf 11074117765) (lf 1062977070778040516) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893777) (lf 1908953) (lf 106113677893777) (lf 106113677893777)) (node (lf 12550856883) (lf 3457353) (lf 12550856883) (lf 12550856883)) (node (lf 6778691653) (lf 1376296) (lf 6778691653) (lf 6778691653))) (node (node (lf 82209907429036952849055752) (lf 7047258153) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1368103) (lf 7449862207) (lf 1368103) (lf 1368103)) (node (lf 35737953558581) (lf 3424613) (lf 35737953558581) (lf 35737953558581)) (node (lf 62128917192721) (lf 116560447045686) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 99516339626117) (lf 139104127639781) (lf 99516339626117) (lf 99516339626117)) (node (lf 89464347826477860678565896) (lf 3350935) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4362559517) (lf 3416479) (lf 4362559517) (lf 4362559517)) (node (lf 14832853147) (lf 138551351017536) (lf 14832853147) (lf 14832853147))) (node (node (lf 120409073868947) (lf 1007735) (lf 120409073868947) (lf 120409073868947)) (node (lf 62126769446959) (lf 3391789) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362592311) (lf 92369446043676) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738332016672) (lf 138554572243056) (lf 12986944728738332016672) (lf 12986944728738332016672)))) (node (node (node (lf 22541666164741) (lf 108203214782563847118798886) (lf 22541666164741) (lf 22541666164741)) (node (lf 11476983971) (lf 1007707) (lf 11476983971) (lf 11476983971)) (node (lf 3557072917) (lf 3391829) (lf 3557072917) (lf 3557072917)) (node (lf 12101532535097922191368) (lf 138549740404776) (lf 12101532535097922191368) (lf 12101532535097922191368))) (node (node (lf 14161191059) (lf 15638241449) (lf 14161191059) (lf 14161191059)) (node (lf 100616656707747) (lf 1720439936224313406) (lf 100616656707747) (lf 100616656707747)) (node (lf 31339772715033) (lf 3359079) (lf 31339772715033) (lf 31339772715033)) (node (lf 12544200349672429731908) (lf 126456051843126) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 1237015) (lf 7584211051) (lf 1237015) (lf 1237015)) (node (lf 1044931881915941000) (lf 3211535) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8389091357) (lf 3359103) (lf 8389091357) (lf 8389091357)) (node (lf 68725718605909) (lf 131955623329876) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 720662262378037388) (lf 1007699) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35737416572945) (lf 3522871) (lf 35737416572945) (lf 35737416572945)) (node (lf 4228309039) (lf 116558702215196) (lf 4228309039) (lf 4228309039)) (lf 7181475939)))) (node (node (node (node (lf 1335443) (lf 15504007331) (lf 1335443) (lf 1335443)) (node (lf 35736342749209) (lf 1859795) (lf 35736342749209) (lf 35736342749209)) (node (lf 3959873587) (lf 3473729) (lf 3959873587) (lf 3959873587)) (node (lf 106115691372719) (lf 131951865233436) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 83572548509828) (lf 130857387704486) (lf 83572548509828) (lf 83572548509828)) (node (lf 99517145063587) (lf 16846119099) (lf 99517145063587) (lf 99517145063587)) (node (lf 99517749035156) (lf 3408225) (lf 99517749035156) (lf 99517749035156)) (node (lf 1925325) (lf 123157382692916) (lf 1925325) (lf 1925325))) (node (node (lf 46730922074131) (lf 15772442795) (lf 46730922074131) (lf 46730922074131)) (node (lf 819750800968704162) (lf 1974465) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 855786745484361882) (lf 3441009) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990909030104334484) (lf 125356808634426) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 84628054252200188107210772) (lf 1974385) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11879702695) (lf 3490073) (lf 11879702695) (lf 11879702695)) (node (lf 1024065) (lf 98966247473176) (lf 1024065) (lf 1024065)) (node (lf 68725718556701) (lf 125359358771296) (lf 68725718556701) (lf 68725718556701)))) (node (node (node (lf 4630814725) (lf 13134550210374361710628) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293657) (lf 974951) (lf 53330676293657) (lf 53330676293657)) (node (lf 12550840499) (lf 3211591) (lf 12550840499) (lf 12550840499)) (node (lf 11806208975238511067168) (lf 102265856147496) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 11678236816) (lf 62129454243881) (lf 11678236816) (lf 11678236816)) (node (lf 125905424130181) (lf 139105000063196) (lf 125905424130181) (lf 125905424130181)) (node (lf 104465887019174) (lf 3539297) (lf 104465887019174) (lf 104465887019174)) (node (lf 62128917192781) (lf 138550545711156) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 117110136283283) (lf 8389533805) (lf 117110136283283) (lf 117110136283283)) (node (lf 89462576903014139050622984) (lf 3227907) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1126002723126591642) (lf 3449251) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385241) (lf 123158187999296) (lf 5973385241) (lf 5973385241))) (node (node (lf 119307280507017) (lf 13577312605488242360368) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819226791) (lf 3457321) (lf 12819226791) (lf 12819226791)) (node (lf 1024029) (lf 1245208) (lf 1024029) (lf 1024029)) (node (lf 6510338079) (lf 131956697071716) (lf 6510338079) (lf 6510338079)))) (node (node (node (lf 11074183301) (lf 1062977070778040484) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454621) (lf 1900760) (lf 123708011454621) (lf 123708011454621)) (node (lf 12282388643) (lf 3490121) (lf 12282388643) (lf 12282388643)) (node (lf 116561924366468) (lf 123156577386536) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 11879456905) (lf 7584161833) (lf 11879456905) (lf 11879456905)) (node (lf 30239321546787) (lf 1720442135784570942) (lf 30239321546787) (lf 30239321546787)) (node (lf 31339772813337) (lf 3457381) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295916691) (lf 1490998) (lf 14295916691) (lf 14295916691))) (node (node (lf 117110136348821) (lf 139104127590605) (lf 117110136348821) (lf 117110136348821)) (node (lf 1044931881915957412) (lf 3416479) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8389140539) (lf 3441021) (lf 8389140539) (lf 8389140539)) (node (lf 14698569883) (lf 1736788) (lf 14698569883) (lf 14698569883))) (node (node (lf 981886983952621714) (lf 974947) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362477609) (lf 3359031) (lf 4362477609) (lf 4362477609)) (node (lf 4228341815) (lf 100066027552796) (lf 4228341815) (lf 4228341815)) (lf 12986944727638820388896))) (node (node (node (lf 22541666230281) (lf 130857454854370) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351717) (lf 1007675) (lf 1351717) (lf 1351717)) (node (lf 99517816152213) (lf 3424597) (lf 99517816152213) (lf 99517816152213)) (node (lf 12101532535098593296392) (lf 100067638165556) (lf 12101532535098593296392) (lf 12101532535098593296392))) (node (node (lf 10403111059) (lf 16175145129) (lf 10403111059) (lf 10403111059)) (node (lf 100617059377319) (lf 2072817) (lf 100617059377319) (lf 100617059377319)) (node (lf 35737953542169) (lf 3424615) (lf 35737953542169) (lf 35737953542169)) (node (lf 12544200349672429731860) (lf 131953610063926) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 30238247673875) (lf 7584211047) (lf 30238247673875) (lf 30238247673875)) (node (lf 1400875) (lf 3326223) (lf 1400875) (lf 1400875)) (node (lf 532533) (lf 3383707) (lf 532533) (lf 532533)) (node (lf 53332555767885) (lf 1835104) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 990879889489035404) (lf 1007667) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 62126769446953) (lf 3350935) (lf 62126769446953) (lf 62126769446953)) (node (lf 4228309023) (lf 1277980) (lf 4228309023) (lf 4228309023)) (lf 6778806307)))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (ReplayFast.packedGroup 6 0x382045c08b03c6047215ec19f040a0024139c111082d081602a820484530024026838282970a8c0a5420d86ee067c0fd81110012110c102c0ab025107ee1bb819f0242048c053844283e70afc1f54091812206420f7c1ef058e0b0c1fa41ef87a60afc1ea41bf858a0b241e9417782ee0d52075c0eb01c105f6089816f024601341bd4029852205f401481ef057105860fd82290419047608e81f2826b04d41b44137879e0b1c1f540db879a04fc1d240d781ae036c1d940d7827e035a08cc3b7026e0e92079c2c707c5036e1d1813706d5035e09a839e80df045c0618132806f035c01b80d8804b030411d806f004a04bc1448222804b08ec08c80c101e6088c060823b040a009413980da823303040df406f818206fc060806f00820b1c15f837f074a05b40b083d48083046409780f30266010410282bd04c902161fb8333041d0096060823b037e088c1448207026604bc004808501e60094017406f86320304086813304760a5c143806f08360de605580a700110c66060810d06f1052e087814a85a3008c0e8806c83ff02a420641fd85a20ab20e0c1c10502082a04ac1fd03fd024604a8091005d0a0e21380bb05060872013c1250022009a096c111025909c613883190341102e14c82ad081609a2208c239052d0976130825d082108161028264880f004400b80d8864f06c41168268837f08ec112411d837e0c9a06ac2ed05ba01b408e80d48743111409142158802065e0cb821484db063c183826c85370a6c1d0408d84be0cb413a829b01190e8614e8410865301440914211850208420cbc01b032d0b960d8823704dd06fe1fb81be856b023c20341f583a2050c04780ff004606c411b806d05ca0b741698305065209bc0c782b503e906ee0e881ba82c7050c07f831682af058c0ab83a0860f0b4c18343c382b60f0a227c10d025d0536084810b02991136086806b00da0174021813307fe02d404f80ce8897088c10f843d81e2031a1c2c38500aa10f2221c44306ed0ffe0868124820f041c0bb842707fe0d5221ec43d070911260fe820a83ff068c0ff82ce888f048409481130222110a0bfc445070104b60898008825704ac02f812c82fb05fc0be8028888b0134221c05500110a7e0ed81f282f70a7c0f7817a82f30a7c0bc8261056d11061618390887f048c04c8017087b0134004443582a20f5219bc237066d05ee0bd82b885b70bcc16d84348877026400b80b28873028c1064435821a0354069809f016a0494099804300ba01a2031c12f0266021401c80628867023c04483808313050c07f8188886303bc04c80c8885f0b0c1e64423839a01240f181be883303bc0644401840208e410b4379886a04ca1aac29f06590d460868120869f087c11180f104c90d2e07c824d03620d521a4c333068a10021a0c09f02410cb6147825f056d0c661898346811b07b40f78410803f007c046806c862f008c11b80d48377008c07f82370865067e089804d02450626047818f060a0c2416e8313065607340118237036210c40d081bb03ed02e60bb8291020e04f40c4805f025502de01181d1033d017e05c80b700bd0c5607c827085ff09c416ac2ed068d0a2e16a8198835b05940a983788307086410b81ad032d051e15382ff029501ce0c1802f00e6051a0e3c28b038d0bfe03a800880030bfc000430d86a20c620a6c35102990bce18682f286270d3c1894035865a00d2170c32d062d0b4e1a58348859b0d2c1a0428586960c5201ac2e10069000616980008313041c211414d859a00020a3c14d050a051a0c3c189030e00ba1b3c253049e0fba19bc1b104e1049e0878126854b0a941b342d184fa06fa02fc06100be0b42174c195085d0b8e1058419066d0b761a782e285b70b6c174402985ba00a221bc057024510d601c812285db0d3c176440f815a0482173c40f03ed0b6605a82e701a60b6417843fb81aa063c1fd82ec886706c404781a1031e0c6e1fd831283470c6c0d142ef85de0d2c172442f83f6082a109c1950462084a01fc03f085d083e1078281038110c60e7802300d910be0408076885b0cb4173442b87f60b8a214c10d0265067e11b81b1033d109e14980bb02550d9e08a818102950af6122828c81db090413280f301da052215dc29102ea097c117836684eb0af413a82ba884b0d5c18fc34f063d108e1488177025909a612f82688407080c10b43198632068a210c1530791107e0b383ec830b043409141838306061220ec2010429106e06080d888330d2c1ac4185830a00ba1aac27104260d14199c3550665105e0538120881b044409042f586aa0bd218ec1f7081a0c7216bc33305ae0d141384415821e048219ac34f0669104e0568128882300a40d182dd06a20c62143c12f0266021403141c5850e071410c440f86120cae196832a881b0d54193440b86a60d12204c35d06850d7e089804f02450bf616d82fc86bb0d7c1ae44078286063a19fc33f069e0d82202c10d0261100e151828c8803097c13543ff86c20be61a782f885bf0434060812f0446089410280f304c90b56188802905aa0b7a1fec04302450c8e16c832286a70d541a9433d86be0cf217bc35f05ed0fee1a7830485a3000401482cd06a20b72167c00105a20b3a1fcc34b066d0c2e16d830a87ef0d5418e4367817604e410e8283025504d609a813b06cd) (ReplayFast.packedGroup 6 0x7a41b9802700520734047810f00b6078c0ed81df0712019c0918043003e03dc15a8007003a017409b83c080b7062c0dc815d0006055c0b381e906e6009c014808f04c6062c0dc815d0006055c087816703d20dcc0138029039a023c0fb80f7056a0ff402d4067821e10fc090402982e60f24087817102ea0f0409780b5026201740e6808f004603dc05e402786e6062c0a1839d004e0b2a00ec1cd06020c1401482dd00960072014c35d05ee039c014827f0216042415b82cf0345016e18282dd06060fdc047819a8077065409c82ac80670434151814b00660522001c00307bd001e053818e800709740e981e9000602fc0c28351002e019c03c805b02aa061401c8405021a04cc077803d0076001c151814f0432091c0704067828602fc01b818506a2005c033808d050d019e015810f0242005c0338273015a02ac114406780560dd4026821501560e62001c25d03a6000c030c17102ea05cc1e28165004100ce0c2803b01f9008608782a30292052c015803b01fa110c04d81208007059401b810f0056010c001803300420a1a019c121002e0232010c08f01ee063c18282dd05a1000e01580430006023c0e680fb031e0c1416e806d0042023c0e68043060a0b74033806106120cac0d781ed06020d74151814d03b20abc12480f4800700ac01981fb06a2005c001808d84e60afc14180088007010c151808f039a0a1c07b818f060a053416e81d900ce0abc02e8002806700ac021810f0546023c0e680fb031e0c0c18282f505ba01b4033805d011a04040da801f00660764157824904da039412f80df029e00ec13a8273070a110c060813684eb000c1c6408d811e0734021830505ba019c02e8309065606bc180835d021e0a8c0a681d9055e092413a8273041a023409980c1070909d615181d9055e017400181890719000e08783510266005c04c80b30012095412b800303550536184832b011e09d2014c0e7029a09fc0144287857e0e6a0fdc2bf077d03f61a8801703f5007e047801f01fa01d616e8074820304040da82e7031d0a0e026838684eb07340fb8303060a0fdc16e819b839a01b40cd81c2829b05340734263865e0c2c141425d83d20dba108c017001107c60b483808347098c0d1401d803a01b20d7c1df035e07da07ac25d053603d4149408d84be023413a80f581ea07c4136413986ae0cd418f8211037902ae12680fb0155036e09c817501b60a1a14fc167084108ae11c820104560d3c12a8400853b059c1ce429b84ba0a6c15b429384ea0ae414e825c82ab05541e241fb8136002206dc1fb01b609fc21340db84be08bc19681fb067e036a0fdc2f906c20bec16680bb045e07ec196428782ea097c13a836506c60bf416682ba847f059c1e041e9879a08fc0f4428381ee063a11fc23f079909ee0b383e4847f057c0288123021e00da115c223043e026421e42258162002210cc10f08050586190827b02c1085605880a9001107f60ba8173076105060a083a282a305441d241ed83da0a7a0fdc27b056208720f5c405086210a20f4c16506fd03a608a8137083204c2064c115029204bc07480c882bf057c1d2415782ce0eba067c157019e0eba0e9c15d0749020611c808082db001c0b640598742071a027c04f00b200220e3c1bb0749006600c8218837f0a3c1f941bb82ba06a6161819182d60f920c0c28f05220ef20bec28f07c105b60618286800300040cc414182be0502067c3c5019e10d20b0c3f90415010611d80c1058a01020aec15f0799056614883b682a7057c0a3c16b03dd05060b583d4827709dc1268233087104de08a8132826b0434207411b8236063a000c001062104ae0d8822d03c2102a08fc051030904760878436818f065412581bd084a0ab204ec09d018d046e183826e820b043c19440dd80ae0612055c213046206c416b409786920582041c30b056901de133802d04620e62016c237046a0fba015c10f0245006e03c802b076a0d7c02b811d0246043c09683b10036071c0f5811a805701e40cf802b024607ec221838d03fe037416483b8805701e40cf811d058e043c08f812d002a02ac09583b9012e01fc03e81e900ee00b40158083020a0642095c079033e047409680ab071a02c406ec2c7077e0eec0ca80dc823b04a409081110885046e0ad83c082330fdc1a981fc81bb028c06e40eb828606ea073c13d025503560a080d481bb08dc1a540db85260a0a06cc16702f9000e153800281af08ac17440cf82ce0f0a065c1bf026d032604e80c8817b01ac17780ce814f10ac0334075860a063a001c0750236001c00181a9028e03ac0a7402f83020454097401180220e541d2813f02320f3416183e502b20f14017816d06fd010611182250512010414340818402087c1a781a70482085201bc153078900460a083a4800b001400884070032037410c80e70402032a013c2c7057e047401380d7010209cc0538009033e05bc01b40a78156081401b815d0242043c1e2403786ee04ec1bd4027823a0b1c06d82c5047e0a5c01381d301b20434091804f0011009e08680a7017a00dc013411d857e0dcc163816706d50366055805907fd009e01380d881af035c09a836a82070e0c02a8228817f0f34048c13b076d02061e0813b07a901ce16183e4805f04540c08131025e02fc05e8091020600bc0398081054a)) (q (ReplayFast.packedGroup 6 0x34029800b8246043c0ad83c4800b002c1f38039009e00dc00c803707b20114024800d03ce002c1f38001079e07fc01c829900f20724163803b009e032c00282ab013e02c40968009049e03e4091803d004a0464146819305d6018c1218023046e0c5c12c80d1027a069405a83b9005e0aa2022c00b07ce07fc1c08069033e089201cc005008a00e41f5404580020b1c1e74039801a002c1f381ff00720ee409e8107078a043c091816f02fd00e600583e703fe0014066818506a2019c00b8039001100161cb800b07ce08f42078413026a0014096400b806e08241ec8001079e0034163800b07d500de022810f006e0f12022c00d02de10dc1c0403782b60032010c1b7042a0712006c00d00020f3a006c2c307d9002e0ca823104960a640e7800b041600841408357018e0c7c0ee80468017073c14c824b032a0094005816b074d002e19c82e10702073c0ca8231001a008c0d081b3003a01a41c0819f001a0cc417b8037030a048c1dc810f02220f14004800b017100de19a834702fe016404c804504b600da010c1cf04960ab40f3838103ba012c0ca823101ae082c2248281061a011c1878321050a00840cc819c80d304a4090811102fd0086011800d00420e9a032c2c7052a019201bc0f904d500d60f08231032a092c01b827d050200d2033c21b03d501961a783e080c710741f0406188960f8202fc40107c1017606283e080b7030c1f04059840e0f82027c23907c1011611383e08087088c1f04041843e0f8201dc20107c100de0ca81cb03c2031c0b081bc803304a40908289003100a6087840e804b079c156835b00920c8c0e1400f83de032c012803702de0dec007816f06f609cc10280d90011003e087843703d20dac14c83cb03c2073400783d1005200b2007c10f001e067c046403787a60afc0a0402587a60afc012403585c60ab2019c44506f900b6129803a80530f440518390804b0a7c1e183d480430f9c0528212801f0154010400d857a0e5a003c197042d00060af8001000e00dc20a835f06f1001e021827a800707fc222400180ba09ec0128007072a000415f83e30582000c0148237001a015c0c2822b00c20eda000c2bf07c60b041d280ff046e008c0a183df011e06c402080eb03ea0fec08d800f008a028412f8000800f017413d8025000e0f140a882bf072a0b040148143004600b40068447013e013c01983fa801b008c0a18433009e0fec0c78059060a0c2416e82ed065601b422680d3001a0f8c1db805f036600d41ef837f00f607da027c0ff07c5010e15f8002800f0afc02182c100520f8c1ca8077000e0e94019802301fe063c06a830480870afc02d82c100ca043c027809107be0f8c03b8395011e008c07f81f507f6010c04f812680c30e5405383e0809f0d440c280630132013a02dc1c700ca016c0878351030a10ec031405d84f601840af405b82b2019c1eb405980ea01aa020c0ff016e0c6c15a4033811e0f7a014c1d107bd000e1eb800307c500961b7818b03d1008605881248007000c0e34007828604fc1c54003800e000c014805b00ce09e41488181071a08ec10682c1052e02241dc81c90041001e086800300b601940038066804306c421181e30639001e1ca817d013a01640124003800e016c019800305220ee40c48029000e00cc0018291077201040b8802103f9010602d81cd04f203fc024842301160c94159808280670b0401440198032060a003c02900b6019c1478037021a050c07f80cd082a00ac04f8043000e0b040198171008208040ff80268083062404283e6800f0a8c06482c102e20fa404781cd000e01740748099026500a602d806504ce062c03381bb051e0a44014839f075601a41c580410595011e12581cf018e079402340698052025403381bb052200a41cf811500d2016c0a180ff04ce019c14781bb00520eac1d782770372073c11b802301020ea41258195041609c419d8339066a06cc18582e1068e063c0ce826b010e0984145406980ce06ec1488029073e05c4098805d00b6050c07f8096805300a40338291047d00a6133818b00d202a4014829c80d302a402d809b06a2061404f80430286099c0dc81cf004602140b182f1085a01a402e806f0102040a04dc14304ce05a404d4097839e08dc01180968153019c0b381be80b7071c033815906de059402d402980520b2a00ec0f90039029e14780da800b02bc0024029858a00a204ec11702d902560c580ce8097079412882ac808f073c0ca82310382082c023804b0129021611981cf032a058c04282ea81370fd407f81b901020fc401681cf0046065416d8325067606141a88043013e083a00ec22f0039025e0b8818d025e0b64035408d83fe002203cc41107c1019e00182c104f5016e08f837e805308ec16f402784321054015803d04210076051824d012d000e00e8027072e062c0dc815d074e00a41f68003013e0af420a81ac805300740138397031605741d382bd03e1009e00e802701460f9c0c5815d074e027c1a883b9019a059c1f681f3057e036c1f484010472080412a8257035600dc150810f043203b40eb82210296053c077809c804f062c00e81b90006107a00fc0a9040500760c5815d074a00dc00e810f068100760c581b90006059c00e839d02ba055c15e81650711007601b818b0372000c0ae815702ce) (q (ReplayFast.packedGroup 5 0x200fc01f0001007601480008037012400040198042000200ac03b0001004e0278000800f001c0004011842a0002005c1ff0001000e056800180020f34002800b00020f34008801302de006c0058003007200540ad83c502de004c00083cd003a0334086812306a20154017805b0165004e035800a8023002c0b583a500ee00e400a8003001605ac1d280cd00020f3401a802b06da05bc009400b80020f3400280030072005411980f9014600041e6824d0016004403681b100ce0d0c1a68345068e0d741798333062604ec00c83730782008c05b80d1016a113c0178171030e0f14018803702f605e414540118006005401c806d00320dcc00880448017005400083cd00da002c015c003007204f402240158056071c00b815b02de0052015c01907c900561e28063082a01341bc400b85860dca001c069002a003c00081ef0556002c001401582a60e92009c06f00a2048c0158129022202cc009801500e2015c03a81d5007d002602a8008807300e41d4807902d60fc201cc05907a2001403c83f100fa011c005c0390015011e1ed807907e201ec1cc800f06ce0fbc14c805f008d01f603c816f07e1017e1ac82d300bd01ee03c83f100f60de420a815b078d01ee03c83f10226048c0b7804c80f3016416183d080b3062c02c40258076009203bc15b02de00e40314061848a099200fc03b009e003c021804100c203c41328241003d01d603e837e80ab01541bf406f81260dfa026c04d06fd0146028837e8093013c02440678466019a02bc07f06fd014e06e837e8073015c1bf401780de005c1e282c300ed005e0158415002e00e4004819f058601e41bf403980720e4c0ff8399001e014c1618005006a0e7201cc1b900ea051401c800107220b0c03cc16f073901d61e2807500ef056c1ce407580021102037c001072101b600083cd05860f940ad83c502d60e94082816f06fd017e07c824f066d012601d807900ca012402f406b82d60e92007c26700020b1c007405380d60e6a016c00f058e000e1ee83f500a600b4001816f070d000e001819f042a04a2016c3ef00d600b41cd4053800a014a035c05300d60eb415e8069070d01ae0c5814680d300040b781ee80cf093418a406380560f1202cc00107a1014e000800e8097034c16a82e4808b028c11a80f903620112024c2410081011e0f082ac805b0a640e581e1014600b2022c24d05fe0c5a01ec001079900e61c78375023a0e4a00dc01b06ed00de134840906a90096086828c80330004217400d8362097c19380e304dd0016164800d000a0e9a006c16b001900160028371001a0064096832902de0e0200cc00506e2) (ReplayFast.packedGroup 3 0x1e800500e605bc00082ab001e000c0c58053005a0614005824f025600ca001c06d0006001c16183c0800f03cc0018009000a000411780bb04be0a3c007800d01f2002c1728343067a0d7410e800703f2009c1e2400d800208bc05d8373027a008c07c804a801300140078017003a0f14079800706c60b4c00080f3045a0032001c16f001e000c0058011001204a2007c1a90749001e0bb80018026000400a803d052e010403281a70482001a001c113009a048a000c03d058600040c883a48003004c0078003052e00640108000800700f400d8003003d008600a8043008201740304001804a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h22 h30 h43 h58 h60 h63 h64 h92 h100 h107 h122 h123 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u36 := (R (R (R Z4106 u43 43) u100 100) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z2516 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u71 Z742 71),(R u57 Z2926 57),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1202,Z3614,Z1202,Z1202⟩,⟨Z1580,Z3973,Z1580,Z1580⟩⟩,⟨⟨(R u36 Z159 36),(R Z2642 u123 123),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z866,(R u121 Z3137 121),Z866,Z866⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z3712,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z1844 36),Z4018,(R u36 Z1844 36),(R u36 Z1844 36)⟩⟩,⟨⟨(R u65 Z428 65),(R u101 Z2729 101),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z952,(R u128 (R u124 Z3302 124) 128),Z952,Z952⟩,⟨Z1408,Z3789,Z1408,Z1408⟩,⟨(R Z2141 u58 58),Z4048,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩,⟨⟨Z499,(R u63 Z2815 63),Z499,Z499⟩,⟨(R (R Z1072 u69 69) u86 86),Z3397,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u30 Z1512 30),Z3883,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2341,(R (R Z4142 u43 43) u107 107),Z2341,Z2341⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2541,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z770,(R u121 Z2943 121),Z770,Z770⟩,⟨(R u57 Z1250 57),Z3618,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1585,Z3978,Z1585,Z1585⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2648,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z899,(R Z3155 u127 127),Z899,Z899⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3760,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u101 Z1901 101),Z4028,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z453,Z2753,Z453,Z453⟩,⟨(R Z966 u67 67),(R u128 (R u124 Z3309 124) 128),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1495 u94 94),Z3829,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2223,Z4063,Z2223,Z2223⟩⟩,⟨⟨Z570,(R Z2880 u64 64),Z570,Z570⟩,⟨(R u71 Z1167 71),Z3439,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u30 Z1516 30),Z3943,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2359,Z4148,Z2359,Z2359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2566 u58 58),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z787,(R u63 (R u57 Z3012 57) 63),Z787,Z787⟩,⟨(R u121 Z1270 121),Z3651,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1653 u92 92) u94 94),Z3984,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩⟩,⟨⟨Z334,(R u36 Z2659 36),Z334,Z334⟩,⟨Z910,(R u63 Z3225 63),Z910,Z910⟩,⟨(R (R Z1390 u92 92) u123 123),Z3775,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u36 Z2028 36),Z4034,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨Z478,Z2770,Z478,Z478⟩,⟨Z993,Z3322,Z993,Z993⟩,⟨(R u30 Z1501 30),Z3868,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u36 Z2241 36),Z4073,(R u36 Z2241 36),(R u36 Z2241 36)⟩⟩,⟨⟨(R Z593 u92 92),(R Z2885 u64 64),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u71 Z1174 71),Z3514,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1553,Z3953,Z1553,Z1553⟩,⟨Z2437,Z4156,Z2437,Z2437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2591 u122 122),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R u63 (R u57 Z3106 57) 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z1277 121),Z3663,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3993,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43)⟩⟩,⟨⟨(R u65 Z415 65),(R u124 Z2675 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z922,(R (R u63 Z3234 63) u64 64),Z922,Z922⟩,⟨Z1399,Z3782,Z1399,Z1399⟩,⟨Z2117,Z4043,Z2117,Z2117⟩⟩,⟨⟨Z486,(R Z2803 u86 86),Z486,Z486⟩,⟨(R Z1020 u92 92),Z3337,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u30 Z1507 30),Z3877,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2329,Z4133,Z2329,Z2329⟩⟩,⟨⟨Z652,(R u57 Z2921 57),Z652,Z652⟩,⟨(R u22 Z1195 22),Z3575,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u63 Z1568 63),Z3964,(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2523 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R u57 Z2927 57),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1225,Z3615,Z1225,Z1225⟩,⟨Z1581,Z3974,Z1581,Z1581⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z2644 u99 99) u123 123),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z877 22),(R u121 Z3138 121),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3713,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z4019,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z440,(R u101 Z2734 101),Z440,Z440⟩,⟨Z958,(R u128 (R u124 Z3303 124) 128),Z958,Z958⟩,⟨Z1411,Z3826,Z1411,Z1411⟩,⟨(R Z2143 u58 58),Z4050,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R u63 Z2821 63),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨(R u30 (R u22 Z1091 22) 30),Z3434,(R u30 (R u22 Z1091 22) 30),(R u30 (R u22 Z1091 22) 30)⟩,⟨(R u30 Z1513 30),Z3884,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2342,(R (R Z4143 u43 43) u107 107),Z2342,Z2342⟩⟩⟩,⟨⟨⟨Z35,(R Z2562 u58 58),Z35,Z35⟩,⟨Z774,(R u121 Z2944 121),Z774,Z774⟩,⟨(R u57 Z1251 57),Z3619,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1606,Z3981,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z320 71),(R u36 Z2650 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z904,Z3158,Z904,Z904⟩,⟨Z1363,Z3762,Z1363,Z1363⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4029,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z455,Z2764,Z455,Z455⟩,⟨(R Z969 u67 67),(R u128 (R Z3314 u127 127) 128),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1496 u94 94),Z3830,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u36 Z2234 36),Z4070,(R u36 Z2234 36),(R u36 Z2234 36)⟩⟩,⟨⟨Z571,(R Z2881 u64 64),Z571,Z571⟩,⟨(R u71 Z1169 71),Z3509,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u30 (R u22 Z1518 22) 30),Z3945,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨Z2374,Z4149,Z2374,Z2374⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2567 u58 58),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z796,(R u57 Z3014 57),Z796,Z796⟩,⟨(R u121 Z1271 121),Z3654,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1712,Z3990,Z1712,Z1712⟩⟩,⟨⟨(R u7 Z335 7),Z2660,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z913 u86 86),(R u63 Z3230 63),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3776,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u36 Z2030 36),Z4035,(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩,⟨⟨Z480,(R u22 Z2771 22),Z480,Z480⟩,⟨Z995,Z3327,Z995,Z995⟩,⟨(R u30 (R u22 Z1502 22) 30),Z3874,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R (R Z2271 u100 100) u107 107),Z4075,(R (R Z2271 u100 100) u107 107),(R (R Z2271 u100 100) u107 107)⟩⟩,⟨⟨Z628,(R u128 Z2894 128),Z628,Z628⟩,⟨(R u71 Z1175 71),Z3515,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u63 Z1557 63),Z3958,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2458 u64 64),Z4160,(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2594,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R u63 (R u57 Z3116 57) 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z1280 121),Z3665,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z1831 36),Z3995,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨(R u65 Z418 65),(R u124 Z2682 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z926,(R (R u63 Z3235 63) u64 64),Z926,Z926⟩,⟨Z1400,Z3783,Z1400,Z1400⟩,⟨Z2135,Z4044,Z2135,Z2135⟩⟩,⟨⟨Z488,Z2806,Z488,Z488⟩,⟨(R Z1021 u92 92),Z3339,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u30 (R u22 Z1509 22) 30),Z3878,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨Z2330,Z4134,Z2330,Z2330⟩⟩,⟨⟨Z670,(R u57 Z2923 57),Z670,Z670⟩,⟨(R u22 Z1197 22),Z3577,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u63 Z1569 63),Z3965,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u57 Z2490 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2525 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R u121 Z2941 121),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1231 u86 86),Z3616,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z1582,Z3975,Z1582,Z1582⟩⟩,⟨⟨Z179,(R (R Z2645 u99 99) u123 123),Z179,Z179⟩,⟨(R u22 Z882 22),(R u121 Z3149 121),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R (R Z1338 u92 92) u122 122),Z3715,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u101 Z1891 101),(R (R Z4026 u43 43) u107 107),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z443,(R u101 Z2740 101),Z443,Z443⟩,⟨Z961,(R u128 (R u124 Z3307 124) 128),Z961,Z961⟩,⟨Z1447,Z3827,Z1447,Z1447⟩,⟨Z2145,(R (R Z4057 u43 43) u107 107),Z2145,Z2145⟩⟩,⟨⟨Z546,(R (R Z2856 u103 103) u127 127),Z546,Z546⟩,⟨(R u22 Z1099 22),Z3436,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u30 (R u22 Z1514 22) 30),Z3886,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨Z2346,(R (R Z4145 u43 43) u107 107),Z2346,Z2346⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2563 u58 58),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,(R (R (R u121 Z2945 121) u122 122) u123 123),Z776,Z776⟩,⟨(R u121 Z1265 121),Z3620,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u30 Z1609 30),Z3982,(R u30 Z1609 30),(R u30 Z1609 30)⟩⟩,⟨⟨(R u71 Z330 71),(R u36 Z2653 36),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z905,(R (R Z3179 u58 58) u64 64),Z905,Z905⟩,⟨Z1364,Z3763,Z1364,Z1364⟩,⟨(R u101 Z1937 101),Z4030,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z472,(R u22 Z2766 22),Z472,Z472⟩,⟨Z970,Z3319,Z970,Z970⟩,⟨(R Z1497 u94 94),Z3832,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2236,(R (R Z4071 u43 43) u107 107),Z2236,Z2236⟩⟩,⟨⟨Z572,(R Z2883 u64 64),Z572,Z572⟩,⟨(R u71 Z1171 71),Z3510,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u30 Z1519 30),Z3951,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u63 Z2385 63),Z4151,(R u63 Z2385 63),(R u63 Z2385 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2588 u122 122),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z798,(R u128 (R u124 Z3095 124) 128),Z798,Z798⟩,⟨(R u121 Z1274 121),Z3656,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z1726 36),(R (R Z3991 u43 43) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨Z360,(R u36 Z2663 36),Z360,Z360⟩,⟨Z917,(R u63 Z3231 63),Z917,Z917⟩,⟨Z1395,Z3778,Z1395,Z1395⟩,⟨Z2031,Z4041,Z2031,Z2031⟩⟩,⟨⟨Z483,Z2784,Z483,Z483⟩,⟨Z996,Z3328,Z996,Z996⟩,⟨(R u30 Z1503 30),Z3875,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u101 Z2311 101),Z4077,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z644,(R u57 Z2919 57),Z644,Z644⟩,⟨Z1191,Z3528,Z1191,Z1191⟩,⟨(R u63 Z1560 63),Z3960,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2460 u64 64),Z4163,(R Z2460 u64 64),(R Z2460 u64 64)⟩⟩⟩,⟨⟨⟨Z155,Z2616,Z155,Z155⟩,⟨(R u65 Z849 65),(R u63 (R u57 Z3117 57) 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u30 Z1305 30),Z3708,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z1842 36),Z3997,(R u36 Z1842 36),(R u36 Z1842 36)⟩⟩,⟨⟨(R u65 Z422 65),(R u124 Z2688 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z945,(R (R u63 Z3236 63) u64 64),Z945,Z945⟩,⟨Z1402,Z3784,Z1402,Z1402⟩,⟨(R Z2138 u58 58),Z4045,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩,⟨⟨Z493,(R u63 Z2808 63),Z493,Z493⟩,⟨(R Z1022 u92 92),Z3384,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u30 Z1510 30),Z3880,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2335,Z4136,Z2335,Z2335⟩⟩,⟨⟨(R Z699 u94 94),(R u57 Z2924 57),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1199,Z3579,Z1199,Z1199⟩,⟨(R u63 Z1571 63),Z3971,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u57 Z2493 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2529 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z764,(R u121 Z2942 121),Z764,Z764⟩,⟨(R u57 Z1248 57),Z3617,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1584,Z3976,Z1584,Z1584⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z2646 u99 99) u123 123),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z892,(R u121 Z3150 121),Z892,Z892⟩,⟨(R (R Z1339 u94 94) u122 122),Z3759,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u101 Z1892 101),Z4027,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z444,(R u101 Z2745 101),Z444,Z444⟩,⟨(R Z964 u67 67),(R u128 (R u124 Z3308 124) 128),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1494 u94 94),Z3828,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2168 u122 122),Z4059,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨Z569,Z2859,Z569,Z569⟩,⟨(R u71 Z1161 71),Z3437,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u30 (R u22 Z1515 22) 30),Z3942,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨Z2348,Z4147,Z2348,Z2348⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2565 u58 58),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z777,(R u63 (R u57 Z3010 57) 63),Z777,Z777⟩,⟨(R u121 Z1268 121),Z3644,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1631 u64 64),Z3983,(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2654,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z906,(R (R Z3209 u94 94) u122 122),Z906,Z906⟩,⟨(R (R Z1389 u92 92) u123 123),Z3764,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2025,Z4032,Z2025,Z2025⟩⟩,⟨⟨Z476,(R u22 Z2768 22),Z476,Z476⟩,⟨Z991,Z3321,Z991,Z991⟩,⟨(R Z1498 u94 94),Z3861,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u36 Z2238 36),Z4072,(R u36 Z2238 36),(R u36 Z2238 36)⟩⟩,⟨⟨Z581,(R Z2884 u64 64),Z581,Z581⟩,⟨(R u71 Z1172 71),Z3512,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u30 (R u22 Z1520 22) 30),(R (R Z3952 u43 43) u107 107),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u63 Z2392 63),Z4154,(R u63 Z2392 63),(R u63 Z2392 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2589 u122 122),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z800,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z800,Z800⟩,⟨(R u121 Z1276 121),Z3658,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1760 u97 97) u100 100),Z3992,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨(R u71 Z366 71),(R u36 Z2666 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z919,(R (R u63 Z3233 63) u64 64),Z919,Z919⟩,⟨Z1397,Z3780,Z1397,Z1397⟩,⟨(R u121 Z2100 121),(R (R Z4042 u43 43) u107 107),(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z485,Z2796,Z485,Z485⟩,⟨(R Z1018 u92 92),Z3331,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u30 Z1504 30),Z3876,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u101 Z2320 101),(R (R Z4132 u43 43) u107 107),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z651 u69 69),(R u57 Z2920 57),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u22 Z1193 22),Z3572,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u63 Z1566 63),Z3963,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2461 u64 64)⟩⟩,⟨⟨⟨Z158,(R (R Z2641 u99 99) u123 123),Z158,Z158⟩,⟨Z864,(R u63 (R u57 Z3118 57) 63),Z864,Z864⟩,⟨Z1322,Z3710,Z1322,Z1322⟩,⟨(R u36 Z1843 36),Z4017,(R u36 Z1843 36),(R u36 Z1843 36)⟩⟩,⟨⟨(R u65 Z424 65),(R u124 Z2691 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z948,(R u128 (R u124 Z3301 124) 128),Z948,Z948⟩,⟨Z1406,Z3787,Z1406,Z1406⟩,⟨(R Z2140 u58 58),Z4046,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩,⟨⟨Z496,(R u63 Z2811 63),Z496,Z496⟩,⟨Z1023,Z3390,Z1023,Z1023⟩,⟨(R u30 (R u22 Z1511 22) 30),Z3881,(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨Z2340,(R (R Z4140 u43 43) u107 107),Z2340,Z2340⟩⟩,⟨⟨(R Z704 u94 94),(R u57 Z2925 57),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1200,Z3613,Z1200,Z1200⟩,⟨(R u63 Z1572 63),(R (R Z3972 u43 43) u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u57 Z2497 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
