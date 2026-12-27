import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2297276 : Store4 := (node (node (node (node (node (lf 155653) (lf 864795044787617948) (lf 3211535) (lf 155653)) (node (lf 702645114753925252) (lf 1761491) (lf 1753174) (lf 702645114753925252)) (node (lf 123705863905425) (lf 131407143526599) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040583343) (lf 2023543) (lf 16040583343) (lf 16040583343))) (node (node (lf 7231862348606289805445) (lf 140200551866543) (lf 3424567) (lf 7231862348606289805445)) (node (lf 828746454143238280) (lf 6510288983) (lf 139653412798566) (lf 828746454143238280)) (node (lf 1368103) (lf 68726792478821) (lf 1368103) (lf 1368103)) (node (lf 11879653521) (lf 966744) (lf 11879653521) (lf 11879653521))) (node (node (lf 918828892453707908) (lf 9445602264933595545760) (lf 3211615) (lf 918828892453707908)) (node (lf 85835946946058649289785356) (lf 140202833862871) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 101716705222823) (lf 17114718443) (lf 101716705222823) (lf 101716705222823)) (node (lf 9076653869361651925158) (lf 2072701) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 11879587985) (lf 13960249480) (lf 3506557) (lf 11879587985)) (node (lf 12819095707) (lf 6913040483) (lf 12819095707) (lf 12819095707)) (node (lf 103915460059277) (lf 2023669) (lf 103915460059277) (lf 103915460059277)) (node (lf 9224227824150620029082) (lf 9445881521099734106302) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1335443) (lf 35738356211759) (lf 3211543) (lf 1335443)) (node (lf 100615582834835) (lf 14698569875) (lf 2064508) (lf 100615582834835)) (node (lf 8265006124671624773776) (lf 1108016365720846502) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11215841098488869093392) (lf 974903) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 92919001325701) (lf 9371810785588751483038) (lf 3522875) (lf 92919001325701)) (node (lf 50031738724379) (lf 14967070931) (lf 50031738724379) (lf 50031738724379)) (node (lf 127004935774371) (lf 68726792233005) (lf 127004935774371) (lf 127004935774371)) (node (lf 12282388643) (lf 8389615723) (lf 12282388643) (lf 12282388643))) (node (node (lf 1302673) (lf 1876165) (lf 3391845) (lf 1302673)) (node (lf 846764701413228684) (lf 1144037465621479582) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 828755251310133384) (lf 140203773485287) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9076653868811560468630) (lf 139105067180221) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1812111379) (lf 1925339) (lf 1245208) (lf 1812111379)) (node (lf 1318945) (lf 15772475619) (lf 1318945) (lf 1318945)) (node (lf 8707709976289488486564) (lf 2007219) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1548349) (lf 17249067201) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 106115691405471) (lf 3522845) (lf 1409359877)) (node (lf 118209782145171) (lf 134154513055892) (lf 126456722931776) (lf 118209782145171)) (node (lf 12013854883) (lf 9076870067985174806694) (lf 12013854883) (lf 12013854883)) (node (lf 11879702697) (lf 17114783959) (lf 11879702697) (lf 11879702697))) (node (node (lf 10268844169) (lf 1441187619047702576) (lf 3506497) (lf 10268844169)) (node (lf 102815008792731) (lf 68725987057755) (lf 102815008792731) (lf 102815008792731)) (node (lf 127005338427555) (lf 15906726061) (lf 127005338427555) (lf 127005338427555)) (node (lf 837769598262853778) (lf 16980599019) (lf 837769598262853778) (lf 837769598262853778))) (node (node (lf 1187857) (lf 15503909063) (lf 3252619) (lf 1187857)) (node (lf 2214846487) (lf 53332690018337) (lf 2214846487) (lf 2214846487)) (node (lf 10994736881380318601250) (lf 140753462198480) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 106115288604825) (lf 1153060609606910140) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 12013707411) (lf 15906513101) (lf 105564391079976) (lf 12013707411)) (node (lf 88521357631641) (lf 1876069) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228259887) (lf 2056371) (lf 4228259887) (lf 4228259887)) (node (lf 68723570860061) (lf 141304224555201) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 11074084997) (lf 140200686117039) (lf 3195179) (lf 11074084997)) (node (lf 101715094446217) (lf 1108007568553951430) (lf 139652339056726) (lf 101715094446217)) (node (lf 125905424130211) (lf 7047258153) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953460909) (lf 16577650871) (lf 12953460909) (lf 12953460909))) (node (node (lf 95118293082253) (lf 106115691421857) (lf 3195211) (lf 95118293082253)) (node (lf 120409073868947) (lf 1826911) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035927981531652258) (lf 16980484269) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11437512784544503578646) (lf 17114816731) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 3288604689) (lf 13960265924) (lf 3375485) (lf 3288604689)) (node (lf 10805829783) (lf 123709957996704) (lf 10805829783) (lf 10805829783)) (node (lf 1053944578930204834) (lf 140753327751344) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 138001528610971) (lf 14093884496544902529086) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 10268876947) (lf 15101206733) (lf 105564659515436) (lf 10268876947)) (node (lf 88521223381137) (lf 1099008066820260036) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819243183) (lf 9224480056518695862450) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472891) (lf 3350935) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 286725) (lf 1564735) (lf 3244303) (lf 286725)) (node (lf 1237015) (lf 1794259) (lf 1835104) (lf 1237015)) (node (lf 123708011454617) (lf 135805726941383) (lf 123708011454617) (lf 123708011454617)) (node (lf 8781505959783715651750) (lf 1040503) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 1122313) (lf 140200551866527) (lf 3522871) (lf 1122313)) (node (lf 828750302635278472) (lf 5973401625) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 10847144907794660253730) (lf 68726792478765) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12953460881) (lf 7919698008) (lf 12953460881) (lf 12953460881))) (node (node (lf 253969) (lf 9445602264933327044768) (lf 3490145) (lf 253969)) (node (lf 85837127663781805736280076) (lf 140202833862815) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6789194545579406164104) (lf 17114718439) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9076653869361651925142) (lf 1711436586065690684) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 14027071633) (lf 876635) (lf 3539325) (lf 14027071633)) (node (lf 12819095703) (lf 15504023779) (lf 12819095703) (lf 12819095703)) (node (lf 130304812884133) (lf 2056437) (lf 130304812884133) (lf 130304812884133)) (node (lf 9224227824150619963546) (lf 9408965512754617893054) (lf 9224227824150619963546) (lf 9224227824150619963546)))) (node (node (node (lf 10872832132) (lf 35738356211743) (lf 3195163) (lf 10872832132)) (node (lf 118207768879251) (lf 16376283332) (lf 2080894) (lf 118207768879251)) (node (lf 2886000675) (lf 1071983720075411622) (lf 2886000675) (lf 2886000675)) (node (lf 97318524526761) (lf 8523800631) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 10268778629) (lf 9371810785588483047582) (lf 3350935) (lf 10268778629)) (node (lf 10404224882845128286226) (lf 16846151899) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 100617059377319) (lf 13429720636300764741676) (lf 100617059377319) (lf 100617059377319)) (node (lf 12282388627) (lf 8389615707) (lf 12282388627) (lf 12282388627))) (node (node (lf 1433745) (lf 1613957) (lf 3457381) (lf 1433745)) (node (lf 846763051944411276) (lf 1144037465621446814) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 828759099802173576) (lf 16040960209) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115288719529) (lf 139104664527037) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1812127763) (lf 15705260236) (lf 138548666662936) (lf 1812127763)) (node (lf 53330676293663) (lf 15504007331) (lf 53330676293663) (lf 53330676293663)) (node (lf 8707709976289488486540) (lf 2023651) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 35738222026781) (lf 141304358772929) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 2483101701) (lf 140200686117051) (lf 3178785) (lf 2483101701)) (node (lf 819742003801809042) (lf 134154513055892) (lf 125358687682646) (lf 819742003801809042)) (node (lf 8338730055520019054755) (lf 7047274597) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953460911) (lf 17114783927) (lf 12953460911) (lf 12953460911))) (node (node (lf 11342585993) (lf 1441187619047702560) (lf 3522881) (lf 11342585993)) (node (lf 102814874558611) (lf 68725718605853) (lf 102814874558611) (lf 102814874558611)) (node (lf 127005875298467) (lf 16980484325) (lf 127005875298467) (lf 127005875298467)) (node (lf 1499191) (lf 16980599003) (lf 1499191) (lf 1499191))) (node (node (lf 3288473613) (lf 15436792007) (lf 3449251) (lf 3288473613)) (node (lf 2080595991) (lf 53332555800609) (lf 2080595991) (lf 2080595991)) (node (lf 102816082665643) (lf 140753462198448) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717040758936) (lf 1139548161054703804) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 7748434236364146507923) (lf 15906480269) (lf 117659019165736) (lf 7748434236364146507923)) (node (lf 106113677910169) (lf 13134568226422340206628) (lf 106113677910169) (lf 106113677910169)) (node (lf 3154468903) (lf 1859795) (lf 3154468903) (lf 3154468903)) (node (lf 35738221912093) (lf 17248821441) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 11074183301) (lf 140200686117023) (lf 3391789) (lf 11074183301)) (node (lf 6789122479188201341064) (lf 1108007568553951382) (lf 125359358771296) (lf 6789122479188201341064)) (node (lf 95119098552453) (lf 7315742763) (lf 95119098552453) (lf 95119098552453)) (node (lf 11879686289) (lf 1144050110474928310) (lf 11879686289) (lf 11879686289))) (node (node (lf 95118293049477) (lf 106115557171377) (lf 3244363) (lf 95118293049477)) (node (lf 1286173) (lf 12913288357382577635358) (lf 1286173) (lf 1286173)) (node (lf 1384489) (lf 15906480301) (lf 1384489) (lf 1384489)) (node (lf 11437512784544503480342) (lf 17114816699) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 5436219409) (lf 114362498449544) (lf 3391869) (lf 5436219409)) (node (lf 12819112095) (lf 140752589668512) (lf 12819112095) (lf 12819112095)) (node (lf 1417261) (lf 974947) (lf 1417261) (lf 1417261)) (node (lf 102816351084699) (lf 14093884496544902398014) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10537345173) (lf 1712333) (lf 1490998) (lf 10537345173)) (node (lf 106113677893785) (lf 1099008066820260004) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226795) (lf 16980549861) (lf 12819226795) (lf 12819226795)) (node (lf 103916399599773) (lf 3416479) (lf 103916399599773) (lf 103916399599773))))) (node (node (node (node (lf 141839281831940) (lf 35738356244535) (lf 3326223) (lf 141839281831940)) (node (lf 10256777031044749778962) (lf 1728659) (lf 1867876) (lf 10256777031044749778962)) (node (lf 123708011454609) (lf 131407143297191) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416622125) (lf 974951) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13745036271621) (lf 140200551833775) (lf 3359035) (lf 13745036271621)) (node (lf 828750302635262088) (lf 6510288921) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96218610196643) (lf 68726792429645) (lf 96218610196643) (lf 96218610196643)) (node (lf 3959873587) (lf 852056) (lf 3959873587) (lf 3959873587))) (node (node (lf 385041) (lf 9445602263833815416992) (lf 3514795) (lf 385041)) (node (lf 85837127663781805736230924) (lf 140202699612375) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 828759099802173604) (lf 16040911023) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9076626847213796245654) (lf 1711436586065559612) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 14027202705) (lf 181426532859980) (lf 3359103) (lf 14027202705)) (node (lf 14966579351) (lf 15772459235) (lf 14966579351) (lf 14966579351)) (node (lf 130303739076749) (lf 2007267) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224218816401005428890) (lf 17249067261) (lf 9224218816401005428890) (lf 9224218816401005428890)))) (node (node (node (lf 1089541) (lf 69823350956087) (lf 3326235) (lf 1089541)) (node (lf 100615985504407) (lf 14094467220) (lf 117660629778496) (lf 100615985504407)) (node (lf 11208532131) (lf 1108012517094375590) (lf 11208532131) (lf 11208532131)) (node (lf 11879702701) (lf 7986798679) (lf 11879702701) (lf 11879702701))) (node (node (lf 11342520453) (lf 1581121) (lf 3375425) (lf 11342520453)) (node (lf 10404368998033204142098) (lf 14967070875) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 127005338443943) (lf 15906726117) (lf 127005338443943) (lf 127005338443943)) (node (lf 12550824099) (lf 8389615675) (lf 12550824099) (lf 12550824099))) (node (node (lf 1433759) (lf 15369543813) (lf 3178861) (lf 1433759)) (node (lf 846764701413179532) (lf 1843297) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 828759099802157192) (lf 16040960177) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 106115288719513) (lf 1153060609606975724) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10134659219) (lf 7315628109) (lf 1277980) (lf 10134659219)) (node (lf 53330676293661) (lf 15772442787) (lf 53330676293661) (lf 53330676293661)) (node (lf 3288719403) (lf 2023603) (lf 3288719403) (lf 3288719403)) (node (lf 68723839311931) (lf 17249050849) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 4630585349) (lf 106115691372719) (lf 3211559) (lf 4630585349)) (node (lf 1253401) (lf 16376168596) (lf 126458199326806) (lf 1253401)) (node (lf 55528357437477) (lf 57731273498665) (lf 55528357437477) (lf 55528357437477)) (node (lf 106114751766697) (lf 16577781975) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 11342651529) (lf 1441187619047604256) (lf 3547567) (lf 11342651529)) (node (lf 120409073885339) (lf 68725987057741) (lf 120409073885339) (lf 120409073885339)) (node (lf 127005875364007) (lf 15906676941) (lf 127005875364007) (lf 127005875364007)) (node (lf 11437260579116744491030) (lf 16980598971) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 2214731785) (lf 14027382981) (lf 3187075) (lf 2214731785)) (node (lf 6375596055) (lf 12986944728738600452128) (lf 6375596055) (lf 6375596055)) (node (lf 102815948431523) (lf 130857723101360) (lf 102815948431523) (lf 102815948431523)) (node (lf 94905178124558541550665770) (lf 1153060609204256956) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1220629) (lf 1712209) (lf 139649252048936) (lf 1220629)) (node (lf 123705863954585) (lf 13134550210374361710628) (lf 123705863954585) (lf 123705863954585)) (node (lf 11879702699) (lf 1859763) (lf 11879702699) (lf 11879702699)) (node (lf 68723839311917) (lf 3219847) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 13221666949) (lf 105015911309487) (lf 3178801) (lf 13221666949)) (node (lf 720660063086346376) (lf 1108003719927611542) (lf 126458870415456) (lf 720660063086346376)) (node (lf 125905424130181) (lf 9224444023324234498218) (lf 125905424130181) (lf 125905424130181)) (node (lf 106114751733905) (lf 7919698008) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 112711552966797) (lf 106115557171361) (lf 3342667) (lf 112711552966797)) (node (lf 51129505521691) (lf 123710025195735) (lf 51129505521691) (lf 51129505521691)) (node (lf 57727649128487) (lf 1957999) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015642841255) (lf 16846250171) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 82209907429036952849055752) (lf 13289160840) (lf 3416479) (lf 82209907429036952849055752)) (node (lf 14966595743) (lf 1153045214564843680) (lf 14966595743) (lf 14966595743)) (node (lf 90671650296583557193433100) (lf 974899) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7010609527555859234970) (lf 141304358887615) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 10268876933) (lf 1843409) (lf 1523770) (lf 10268876933)) (node (lf 123705863938201) (lf 1099004218327990436) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226791) (lf 2072821) (lf 12819226791) (lf 12819226791)) (node (lf 139101174472877) (lf 3547567) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 1335429) (lf 35738356244511) (lf 3490065) (lf 1335429)) (node (lf 87421443301523) (lf 14430134419) (lf 1884262) (lf 87421443301523)) (node (lf 7084274890716363292816) (lf 1108016365720846534) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35737416605713) (lf 974935) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 22541129293829) (lf 140200551833759) (lf 3440955) (lf 22541129293829)) (node (lf 1269787) (lf 6241869851) (lf 1269787) (lf 1269787)) (node (lf 100616656707747) (lf 68726792429613) (lf 100616656707747) (lf 100616656707747)) (node (lf 12550856883) (lf 8523849851) (lf 12550856883) (lf 12550856883))) (node (node (lf 148437157003280) (lf 1679557) (lf 3539297) (lf 148437157003280)) (node (lf 103914654638229) (lf 122610245099679) (lf 103914654638229) (lf 103914654638229)) (node (lf 792726454291169416) (lf 17114718383) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9076653869361651826838) (lf 1711436585126035516) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 7674638256168252833928) (lf 1794253) (lf 3383707) (lf 7674638256168252833928)) (node (lf 14966841503) (lf 15369789603) (lf 14966841503) (lf 14966841503)) (node (lf 6936768500368374268044) (lf 2007251) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9224227823600260169882) (lf 17249067233) (lf 9224227823600260169882) (lf 9224227823600260169882)))) (node (node (node (lf 872488965) (lf 106115691405487) (lf 3391773) (lf 872488965)) (node (lf 118209782161559) (lf 16376283284) (lf 125357211287616) (lf 118209782161559)) (node (lf 12013838499) (lf 1108016365720617126) (lf 12013838499) (lf 12013838499)) (node (lf 106114751783081) (lf 17114783975) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 92919001391241) (lf 35738356260913) (lf 3408193) (lf 92919001391241)) (node (lf 10404369013426501148690) (lf 1126021967331868826) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 127005875314855) (lf 16980484331) (lf 127005875314855) (lf 127005875314855)) (node (lf 12550824083) (lf 17114833147) (lf 12550824083) (lf 12550824083))) (node (node (lf 11678236816) (lf 15369609413) (lf 3482023) (lf 11678236816)) (node (lf 2214846491) (lf 53332690051161) (lf 2214846491) (lf 2214846491)) (node (lf 58827831877675) (lf 15906513073) (lf 58827831877675) (lf 58827831877675)) (node (lf 101717107875993) (lf 1153060609606975676) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10403094675) (lf 14027432133) (lf 1376296) (lf 10403094675)) (node (lf 87046200935750735069642768) (lf 1053968771944571042) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 3288719399) (lf 2056403) (lf 3288719399) (lf 3288719399)) (node (lf 68723570860077) (lf 17249050817) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 10000343173) (lf 106115691372703) (lf 3227943) (lf 10000343173)) (node (lf 48930482233367) (lf 1761367) (lf 138552827412566) (lf 48930482233367)) (node (lf 95119098552483) (lf 7047274537) (lf 95119098552483) (lf 95119098552483)) (node (lf 11879686313) (lf 16577781943) (lf 11879686313) (lf 11879686313))) (node (node (lf 756688309946753156) (lf 1441187618913386528) (lf 3162443) (lf 756688309946753156)) (node (lf 102815008776339) (lf 68725987057693) (lf 102815008776339) (lf 102815008776339)) (node (lf 819750800968704162) (lf 16980484301) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 11437512784544503578662) (lf 17114816747) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 3288473609) (lf 13356277897) (lf 3219847) (lf 3288473609)) (node (lf 10805829787) (lf 140752589668560) (lf 10805829787) (lf 10805829787)) (node (lf 129205167038635) (lf 140753461969072) (lf 129205167038635) (lf 129205167038635)) (node (lf 94905178124558541550665754) (lf 2089087) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 86321931657363) (lf 184724396580940) (lf 1409068) (lf 86321931657363)) (node (lf 123708011454623) (lf 130307497435301) (lf 123708011454623) (lf 123708011454623)) (node (lf 11879702695) (lf 1728691) (lf 11879702695) (lf 11879702695)) (node (lf 68723839311901) (lf 3227907) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 13221798021) (lf 105015911309471) (lf 3359031) (lf 13221798021)) (node (lf 828750302635278484) (lf 9076798001593970114710) (lf 139653010145376) (lf 828750302635278484)) (node (lf 1026915284114751620) (lf 1941613) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953460905) (lf 966760) (lf 12953460905) (lf 12953460905))) (node (node (lf 918820095555379332) (lf 9445602264933595545776) (lf 3211601) (lf 918820095555379332)) (node (lf 51129237069837) (lf 140202833862875) (lf 51129237069837) (lf 51129237069837)) (node (lf 101716168335525) (lf 16040943847) (lf 101716168335525) (lf 101716168335525)) (node (lf 7010591510958326464662) (lf 16846119099) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 10805715081) (lf 13960265864) (lf 3473789) (lf 10805715081)) (node (lf 10671579287) (lf 140752589553824) (lf 10671579287) (lf 10671579287)) (node (lf 90673421238059478307602444) (lf 1007667) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9224227824150620029098) (lf 9445881521099734106334) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 10537312389) (lf 1712273) (lf 1572928) (lf 10537312389)) (node (lf 106113677861009) (lf 1892455) (lf 106113677861009) (lf 106113677861009)) (node (lf 16040452263) (lf 2007269) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472861) (lf 3162383) (lf 139101174472861) (lf 139101174472861))))))
set_option maxRecDepth 524288 in
private def p2297276 : Prog := (q (q (ReplayFast.packedGroup 6 0x11e22a804680bb1114203805c808f0ffc02344038806011a011c1a7004510a614182ae814f069c05344258396132a108c37f042108761be821c88370e541288306852709441494419886a10a2209c319073d0cae233842482f301840bc426584ca10dc22a844d0655066e0cd818d009d102e1de81de87f700d40524371808e0ffc22a841283c70e9c1e241dd83c60dc40ee4217842e085402743db833a102a112c225044e013a1eac36106ca04b41a2830887a30684019814a87630e9c1ed432d806a052a178c387097d0b960e584ce85c30eb415b83c4853f10f41324295838a070c0be84d0851b0a341b38294852700d412e4263825e0702087c10f008508d609381c0821f0dbc1b1810e80a30b8c028421d85060a4a108c2e309b1083e1c183a083470234027419386fe092417c8335065a09ac0c8c2830515062e140815d86fe128a092c32d05ca0be2015c02b04960972087c247051503ee0d18193009d03061c1839e81570e9c1e1409d86ba0d7c1ed4077868e06441ab402787a20d8c1ea4001804e0004237405786be0f12011c023009e02c410f81e08047054c011402584a20a7a000c025000211a202ac43904c9014612883950619008e10e81de801f0884111804e801b06a42294001800200340118083001e120c03d80a1039e11ec1c483a1054212040ae828102be12142548486801f008c041800f000101160aa81e4807f01ec1be801185020a3a007c0fd00ed00060068023001e0044028805500ae020c000803f008a0034011800f0022014402a80570106000401f802708fe028c079804f029e002c0928262810b083c108403f88da02140f481f303d607dc23b847d09120ed4060809d01f60bd4037800b022e05540ef803f01c202aa07dc2f503ca055425d40c185ea0ed423b822d0182035c08483ed021d03060f081e501b60bc2055c18b009d029e095821d037d021605380c08003009c000846e80ef01ec04e4043876200561d9826a80270df40ff83ce8003000425e4003871212fa000c0030106008c000847f08da011407d80a28003003402a805700ee073c23d800308da020c011807b013a03f42418389004a010c009801500020fec22483a1054212040ae8281090a057c170848680030e24000842f046a0e8410282a1010a02aa208c389074101de0418023000601440068076881312cc22c42fb829604340a640f18256013a03bc46d0142028c03b80f10016013c092819102950bd60d781ad00150bc60bd804e82ef04640a4414185c60be2001c02708de00940018468827f0ccc17d4111825e0522087c339032e1302054c3af0799029e0548236800705dc053808300ae0154009801500460034001815b021e0bd409f845d001604440a084788223051c0948111090e0bc420c82e0827f056c09f847885eb057424242f1846e08d40f481eb03ee080c23e84090911057e12883950539043e208848505ea045c26e8148800705dc02b805500a2004c00a800f021e073c23b847b03e60e2417884850006120c13e815f08b6013a0afc19102be0fec217823682bf106c224815f05c20c7c243834506a9116e07a823705be10bc1f383ed07f6122c244845b096f0e9c19383c2800707cc02b8055004a010c0098011001e000400142f1801a0576124837f099a04640058079050a0a42087c0830046028c0bb800d0046014404184d508ee0bc426384dd0292047c087815d01ea0fd60c8804e82bb07cc11680bb0106015c02a802500a2010c0098011001e0004241810901b606fc23d8389000708dc21783fb083612dc0ae83a100060a841fa44dd85ea049c094847b090e0e2425444d58106008c0068411090905de0128469001a008c0418177008a135226dc37f09b3092417e44d7824e06a40e244d582b60bd408b840f029910261da81e084e70e241cf416986260e7201fc16702d209cc01f408588120212108c211009d133e09584cf042a0db61b681c689a7049c0d481be82f305e4268c0db009d133e10a81be8997063c095814a88230dfc26543fd87fa1042266c37f04920b9c17e440b831e013a0bbc08300a2008c006804508fe05dc0cf84c682ef05dc08c82f482ef05240a681770815132e12480a105ce0bf403c84c98232002a263c14d0296043408f44c585060a3a261c37d079d0b9e1bf837305ce12ec14844c184fa0d6225fc2a10741102e02780f3014510262048457081512f6012846888f311dc0cb8147022e002c22ec28500f201cc1b4828e88331174224440f832e067c23c43f587ea102404242f58016053e03c80a081531174207404583a211fa001c04500061064054814e85c30b8418982f4897701e400544b9850a01ca25bc40f08360314136815e84c711fc23781d1033e052a0a8c19f06ad02a613180a902a1053e21c840b00860004057814f04c9100602382650802115c21c443b887606e225ac4ad046d110e222844289630a0414e446589621192211c3fd084512ce233846488a706ac005429b85020a6a210c453084112c6233842c880b01e4142828e87f3011c1fc8404895f12b4119445d88ba10ba256c42f0957117422d444f870a0e7a225c385095110ee216841f88ce107a219c44f08950fde1fe8432800b001413283f708a210ea254c313073d129e023818907fe115420e44a5825e052a251c2490515) (ReplayFast.packedGroup 6 0xbe201fc24909b600fc17e413783420bea00fc01f001501460c2805082130e5c08440b5870a02d2099c3970339045e1cb823080a307d402841098396063a05ac315073902ce1cb80b2813f042c091407b8342071c0274073872e098a028c3230169003e007848a807f01f4173400f801e120a01ec1170252051a010c07d034d003e007847e80230df4262400f83d6042401e8011091211ec1d3820d00a21224106813708da01ec1fa813300e6003c0058029023600ec010403d8212027c23d820d007e11b407682f1046612042168281083e12cc01e8487089604360ae8484807f00fc0f5409f83d20df4086846d013e0ed40f9410d86fa10dc1b7828307a60ea41a44051841e01441e282cf05a60bcc1d8405188b2118c25983f7051a0ec2008c48302120044115847104120e7c2488319091e0ad4108810d00a1004600881ea813b03b40fb823280230274084847b041a0044244813781da0adc0a7403d82be094401e401188da048403d8010813b11bc084809d024301141cf409d8412027424340c985e2125a041c07b08d900f6041803c813b0dec09b403d872a00f40dc812106be02741ec82b9067a032209bc251072a0b8c09b813e829f07dc25781e280e706bc0458072826f0c34183810d026d01ce1438072821304240a7849f00be0bc424c414f829e042415882850741053e084847504121282084c295039e053c1cb812f02ca06040be8108830301ec20141098212028a0b2c12f072e073c014802f02ca0224046800b009e060411a4165872e06fc22981c4829f053c14a849d00be094c01a81650952126a115c4bf0919053e14a822b029e094c14a820f0542125401a81650952124a0a7c29500bf073c1cc808f00be135c01a814e82fb02340ec414f829e01f4005411182fa0442115c22b03d506061758180845704bc1cb81cf011e08aa0bdc03502cb092412e410982ca04240bd429589060aac178848705621202008c37f002107ae1708480813f07ac23e405f80220da41cc808f0142027c02f829485c30a8410741f383d207cc1e982d1867211da155c20908dd00861258020851b0b44119410981b60424114416982d21212127c0f102f506060c08308837f0e5c0df4133891207d423b40b385d604ca039c0b300e508c60e7812f0457067400681c483cb073c097817a831f04bc0c7814a83bb03fc079804e83b30684252413382660c320bbc12702ed04260258108806300c4027419d8052073c097817b038a006421e81790135050e014819d014205e400d8142803304bc00c800c8377093c13541b580da02020d6c2a50855069e125828c83370cbc1e74187866e09ec1a84017802e0a3200ec28b003a0a3a0b5c2ab06f1055e17483bd02ad05960d381c482ab0814118411381120712064c40b062102d60c38400810b0f5c1154045890a0c64237403d83760d740da402386320302007c15503f6003c0ee80b1033607ec0038045001e0b8401e81550169003e00781fb000e01140aa80b5001e05e401181d9035a05540fd81df03ca03840078007008a066c05a402383f60322007c155000e01140fd81ad007a00e41358085001e0bb418783bd01c2008c11581130302059418e40b582d60cec20b404583f602d41df82f5008909c61ab827106a50c3e1de830e86930cbc1354331854a083a0e6c1cd038503be1b880ee82af055c198833f063908be08783f8828b0d940a24047845e011a053c1cf014d05161b9814485c306b41b5424d83e20b820e0c2e90691021e03c8086828b0a2c147801d00da002a071c1c501c6070200cc1450032052a11ac1a9046900b6016824d04b507be24481ef08ed1116016811d02990db60fa84b6851300d40a641c7806605320dfc1a9026607120cec09f002e028a0bec11d099105ee1b681be822705ec0be811280df0a2403782ae831f07440ce818f042e013c04681c6886702240a742b3856611120d1c397034504460e78110883b073c04680a281b3029406c80a08807073c097814b014a028406c81a087ff0ffc20143f986fa0f321adc35b08250eae01a825e87530cdc1e94329867e0ba420d42b585c6014409b841a856309442194209870a0c5c1cf4189832e0d4a023c20904160fe4023841d06520ac415a829f03120c8e1d4832307850ca6023841d078a0f1c1d483ab08020ca40c44449856211161d583c4887b005c00d8148887302ac10684ae81270a7414c80e500da024a16ac0ed05a90cce087833281d7082c075823287eb07b423e41a183420fd221bc07b051d068e0e682170382070c09a81a288670e6404784b085fb0dfc12482fd06ca0dcc1484207896a0f1a08ac115064e10cc22f83c2822b0c9c08a413782fe04da056c1d503ae0c6c0568407053d0246048828702bd033e1038233019e075a21ac39705d604cc1844025872a0092199c37b06660f32215c319074910a61c4847a85e711941194115822a0bca073c0e101ce0aba1e7c33704d5009e01383cf065e0cdc00a440b86e60a621a4c38f06920c1a1b1c36306de0a3a053c0790112021c04d80a7005e013a1b5c155081609aa142c49f0542126205bc03104fe019a043c1af050a021c05b8072861f06b40f2430b86160dac18740b98172002a20bc16b066209aa011c1fb004510361d98428880f10ac20643ff88a2105a02ac45700a9)) (q (ReplayFast.packedGroup 6 0x11ec1228165058a0704059809104d6051c0058017022d01ee007847a800b0df4002406b84fa04fa02ec1bb001500ce17d8138805700ac23f807b05e207d422c84b301c20a5c03583890742034c234839f04fa0174245820d08720ec4074803280f711fc01582f1052e03840fa8389073e0e84069846900d602ac245805d80ba11bc05f804480d70c7c193848500d601ea01fc27d04c60a42015c3890742034c234839f007e0e24240839f0742034c2348101011605940c58045025200ac0054101807e05ca078c0f5052900fe1898209090a00fc23740e188fe0e241cf83a101a611a4070827d06fe1214022831303d603d402e829d09160ae4106836d08120b0a070c2f109020dfc1c48181073e11a42428361008a0c4c06dc1290462022c125800a813f09f4145809e81a70a8c2408281021a0a8c24082a50896078a05ec19908ed02d615b82d4815b0adc0768206814f07f423b404380860fe2050c33108d1026e05a846e811311ec001848080fb04b4126407b8492050203bc40f06a501ae05e824904b1019612d827d0579017613e826300ee03d41324001871208140d2842d083e06e421784ab06560eb40f6800103ae0f0c1e280d300d607c4153826d015900ce15c829c805f085c261402d803a06d4147402981be0aba007c00f00be00a42428387011a12a408c4029811a022402f8297039e00d40888177017a002c08e802d01e20522007c05f006607941c681cf09a600a400581ab00f212e40e18393001e093c06b83fa801f00bc007809a8053073c014807c80670174053812f0256017c1128227071a0a5c05e81cf073e0c4c242803300f609fc0d0806480fb01f405040a780be0174097838d037a04ac08480a700be0174097838d024e04ac0e7800b01b600a403e821f04ba026a02ec1cf02860384026805d001600d409b405d839e0172070c1430212073c080800b0356044c1c08393014f01e425c80e1009e029c1144101839e135c1c0839304de036e08481cf0452036c08040a7801e029a0a1c1cf0285017e02f8480823f056c08f406585ee0a62016c44500ca00b2137c21f009e00bc00780a2821300d4084805f017a09bc21281dd039e00ac20e800b07b60bea137c08900f2073c17281dd0135040601a80a281eb040407a804e8403056c1004129837604a409e426584fa0a32130c27d04c10976007804e822f097c137825c8223045c044811083e308140d283ad085a10bc19584ab03aa07c41e28273063609b4189826483e307c415942c387060ec215ac0f7020a013a145c28b05210a661ac83dd06a908460d08356817f0c5c05f419384fa096c08280f7056902fe05f819283c70a040b981e304220a62122c17305020912160c38307450aa605d808082d70aa40b5425984fa0962108c27d0516078c108814704b109de13b8290848b078c14c40638526018c148409f848a043c04f42bf84fa0a4215ec291051a037408282b5809e03ec133c1c706ad04fe081828c8097099c09f400f8096003a158c2cd05910aae16682ca853b0b64241429585ba120a149c2db09050a4616b8482851b0b7c24141018202120a082c105090503d607a848281ef03dc241428b857a120a081c103090509f613e8482850f0b0c2414285857e120a13cc2c1090509de13c848284c70f9c24140fd81fa120a12dc3f30905094e1f6848284a30fac241421787e2120a09ec17303c604f20e5c19f0499002600480070101024e0b981e3012505ee0cb8288822706ac0894051874201441cf411586b60452084c035021104660e7803503b1006609781cb033e0f4410b8018807f09241bf803f02f6046408e80bd00160a0403c8290849b074419640f381e603ea045c1e3011509161be814e80e7073c0978072806709fc01940198032121a01ec03d090d04460888486846b0ac424341d983b2121a0f2c1e5090d05060a08486816702cc24342318526121a099c133090d04260848486822f045c243415782ae121a012c025090d08ae20d848684230ca424341a38346121a048c091090d07ce21a84868383070424341eb87aa121a0afc15f090d04c60988486826b04d4243412d825a121a0f4c305090d04a6094848683c7094424341c7868a121a0e2c33f090d06fe180848683770bac243412f825e121a0dbc38f090d05ce1ca848682df0e5c243413985fe04e20a6c30b090d04f6186848682470c1c243410b8686121a077c303090d034617f82ee817f0b8c24340bd85fe094a054c2ff0735027e19783cc804f0df40134097806a07440a6405d806a10ca002c3e5015100061d681ed07120e7c04f846307860f1413683a1040a06940dc81b700a210b4218832b03ae0754069806b054e05cc085831b015a001402a840102fa02f405f8415087e0004091813d04ee0172028c205034a0e240db81b9075a07b41e183c504da0554119816f027a016404b80d105a6129c07782b300a1027e10281a507120fdc211841902aa08cc0db81d5019e05bc02c813d07fe027a0d7c32f07f101ce01a814880330064039408b850e022c14e40ff81fe09120d3c39f033b0e1c240418f84fe0d5a0c2c28302b905860f3816103c1003e08081dd001d0606152841082fb081412684ad013904fe0dd813e82d30e140b440338066096a0b2c48704a212020a7c28b028f091c135413f866a) (q (ReplayFast.packedGroup 6 0x4c00e8027017600b405980d1005e01c408281a1001100b62258484802700b40094037824e06a40718136805b00b41be8083021e02fc1e68337065e00dc04184c5028d00b6006802d002f005c234402d80620074007c00f005500760188485005a0b4405f844b003900de10e826a805b00340168017854a005a016c031001a1214016844b08d60244064402d88fe00c40068485006e11a4189802d00f607dc07680d1019e04ec01c831f06420c941aa82750082118c23083f707fa110c04e80eb007608da020c2b707120e8415081f70892015c14f8055080e11040208447016a0aec06a80eb041610ea020c1f7089205f407682b707ee0ff404e80eb046e011c02980c5018601a4057403983ee01ac01c846308c20fdc1fe8443013a03ac01dc20302e2129c0fb80ed056e02cc02d8053016a031415c807506c60522016c13b00f600040164037806e11a201cc2b703ee0f1a016c08308fa0184016803b05e900de139807a803f0bec00f402f81660102016c02f005900c62378031001a06b4242403188de12140188469090a0c64104839f046a0672018c319027100be07c8036802b013c0188066801b003401c802f056a03a400a403988de121418c83a501a600342348103005f0494132400d808611a4242800d00a2112c017403780c2012401b804e805f09f4068804d042100760688112801b11bc0368485003a0c64028800d034d00762428319007100360178153050209dc00e826b015a00341498063020d007605480d700390136026806e80db11bc03e8485063211a406983a480730e7c0ce806d085100b60248037007200b203ec12d00a20992038c0810216055a008c0cd031e09c4008406f827e022a036c08f02a5017607d80fe809302040828048806f020408580368093018405881e0807300e4027401181660064008803e8087034c00b403b807601fc06d80cf013e076c065404181a2050201fc0d1019a050201bc0ab03bd00a603e81dc804b122400280a1090a0e0c090800f08f6000c1c1839f062600860488480803b00bc04d81428033040407e804e802b09f412d8150802302b4054826a800f001c05983ef021e03440a0810101f603f4004c18f009d001e1f78007030e00240cd80428013001c09780a703f20fbc134801501f6063c1ab804f001200440a68131011204a40a2822a801304d40f982150011005600a80e501be103200ac283009a001c0978005002a02841f781dd007e095c12a80a304760d5a00ac3b301ce0054003808902de048c1ba81cd0142001200ac2c70049004612a803e801b0394014400787de001c1a5827b038a0df400a83cc800f0fbc002812f02aa071409e833707920d34003800d04d6004401f828304960aa4037806d00e204a40a5804901ce037401b824304be074c07781e903910036003813d069a04bc1e583c9066e071c0e28155014e00141f7802103ba01041358011080a02dc141800d00ba013c07382430132097c0f4801c800f04bc09e83cb07920cdc0aa81f9000e0eac00c800501260064044c0890009001e00c81c504d603bc0f481bf0506072c147837900e20aa400381b0827b07141f7837d079a0dbc1d9814e801b00340d1401d827a0e7c178801c825f0fbc013401d803a04ba0a9c09b005e0a6a049c2810252091404980e50022054a0abc0e9028102ee05d8200820f02ec083404181760102065c0cb08d900e601c846c807700ec236407f80fe11b207cc0f908d905560ff846c816302c4236415387ae0ac20a5c3d7055505261f1848a82870f7c245414187c2122a09fc28709150496128848a8217088424541058446122a080c21b091503f610c848a81ef084c24540e9868e122a06bc34109150346085848a819b0fa424540bf87ca122a059c1b7091502b61dc848a81530edc245409b8722122a040c3bb091501ae0fb80ac80c302cc236405184c6122a025c37f030a0924092826b00960dcc0ae402f84f2122a016c0cd08d9007605f813b0089004e02c8016801303a40c1400580c2094c035805104a604fc19983b300c20014017801305060df413484c5003a00b413e82650012020414880f7020a08f411c819300e203440b580a9049e121402c809a80c300142458061018f01641074061800a122c1298333090a01841c1827d04ca03d41cf831304cd0186030825304c90186129813f0766130c0bc806101ea03f408081750402094c09f83b3018e079c15682be818f0da41bb801d05e90186129813f0766018406b80dd05220abc1a78367079901860308107018e004209fc253033608ba09ec38b08f504e6214839e805711ec0158488825f04f4239412d81fa11b2095c1d108dd04a6140815e823b096c03540d581aa0aea019c0330295046e0bd84768233056c0f7403d807a11da08bc15708ed044e0c484768223058423b410d82b6131a01cc03908ed04060c684768083056c020403b807611da078c19508ed03a60ad815881c3058c23b40db823611da067c19708ed02ce0fd84768157054c23b409f82ce11da048c17301b50166069846880a3094c1be8281013d00fe1be8190800b0ebc12981af007e0a141358337000900060d2820503da0eb4000823302aa016402881d5019e05b425340518712109c195842108b20142045c27d01e1005e107848b07420e141c38389033a) (ReplayFast.packedGroup 4 0x258485000e0e0c20980010366004403d846e80031214225800707061214209800508d20004237847b00060082002c013000300342378011006a09841258009019e12140028007001e005c23f844b007a002c03c824704fa01ec000847d022e0bd4043826b098a0efc05c81eb01ea02140888014802f004400480cf039e00d408d8433003e0982008c0c7000d003e08e8007090a019418980590581001600284888013001c00780c7000e0014004400f800e005c0508485000e0e0c00880c10896104c022812b001d005e0128006801f067c0078035012e006c08640098182121418980450012047401540138662001a008c00707820e0c015820f073e0a8402c805f008900362428023000d00260e7816f00e600d401b811f03b2023409940078012001c006809500b205a4008400d890a00342348319073e113c0ce8235085100360098469000e0024237810901e208b4066800d006a072c1448011006605fc0708076802711a409580088023034405e8010801f00d400780a4800f00b40598009090a001c009801708fa020407b803e802f0c642448119075a0452009c46f005a0024068819f0021001e01680070011003e06c83db00510036006823f01e60902006c10100ba0062004c01d00620034004800f002d002601880bf021e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2297276 : (runProg 5 (evenMask 217) (s2297276,get4 s2297276 0) p2297276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h90 h100 h106 h108 h110 h116 h120 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2297276 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1547 u90 90),Z3384,(R u1 Z5 1)⟩,⟨(R Z487 u90 90),(R u121 (R u106 Z2093 106) 121),(R (R Z4026 u26 26) u90 90),(R Z487 u90 90)⟩,⟨Z802,Z2632,Z802,Z802⟩,⟨(R u71 Z1175 71),Z2999,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z87,Z1594,Z3575,Z87⟩,⟨(R Z596 u108 108),(R u60 Z2229 60),Z4161,(R Z596 u108 108)⟩,⟨Z917,Z2758,Z917,Z917⟩,⟨(R u120 Z1227 120),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R Z298 u69 69),Z1655,Z3752,(R Z298 u69 69)⟩,⟨Z673,Z2414,Z673,Z673⟩,⟨Z1001,(R u120 Z2834 120),Z1001,Z1001⟩,⟨Z1389,Z3158,Z1389,Z1389⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3878,(R u71 Z368 71)⟩,⟨(R u71 Z745 71),(R u57 Z2490 57),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1110,(R u121 Z2930 121),Z1110,Z1110⟩,⟨Z1496,Z3259,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1558,Z3424,(R u65 Z31 65)⟩,⟨Z522,(R u121 Z2109 121),(R (R Z4032 u26 26) u90 90),Z522⟩,⟨Z808,(R Z2642 u116 116),Z808,Z808⟩,⟨(R Z1205 u56 56),(R u60 (R u57 Z3003 57) 60),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨Z181,Z1603,Z3596,Z181⟩,⟨Z609,(R u101 Z2313 101),Z609,Z609⟩,⟨Z947,Z2773,Z947,Z947⟩,⟨(R u121 Z1276 121),(R u57 Z3110 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z320 71),(R u106 (R u100 Z1752 100) 106),Z3776,(R u71 Z320 71)⟩,⟨(R Z702 u110 110),(R Z2432 u103 103),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1020 u116 116),Z2843,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1393,Z3193,Z1393,Z1393⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1901 101),(R (R Z3942 u26 26) u90 90),(R u1 Z392 1)⟩,⟨Z758,(R u121 Z2525 121),Z758,Z758⟩,⟨Z1124,(R u121 Z2934 121),Z1124,Z1124⟩,⟨Z1500,(R u120 Z3299 120),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1582,Z3458,(R u1 Z37 1)⟩,⟨Z535,(R (R u106 Z2167 106) u108 108),Z4074,Z535⟩,⟨(R u65 Z851 65),Z2646,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 Z1215 120),(R u121 Z3037 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1628 u28 28) u64 64),Z3618,(R u100 Z185 100)⟩,⟨Z628,Z2332,Z628,Z628⟩,⟨Z956,(R u120 Z2783 120),Z956,Z956⟩,⟨(R Z1282 u90 90),(R u121 Z3136 121),(R Z1282 u90 90),(R Z1282 u90 90)⟩⟩,⟨⟨Z334,(R u100 Z1799 100),Z3854,Z334⟩,⟨(R u7 Z710 7),Z2442,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1049 u5 5),(R u120 (R Z2906 u116 116) 120),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1437,(R Z3208 u110 110),Z1437,Z1437⟩⟩,⟨⟨(R u65 Z421 65),(R u101 Z1934 101),Z3984,(R u65 Z421 65)⟩,⟨Z785,Z2541,Z785,Z785⟩,⟨(R u7 Z1137 7),(R u121 Z2941 121),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1510,Z3306,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1588,Z3519,(R u65 Z64 65)⟩,⟨Z586,(R Z2217 u108 108),Z4146,Z586⟩,⟨Z894,(R u60 Z2662 60),Z894,Z894⟩,⟨(R u120 Z1223 120),(R u121 Z3041 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z287,Z1635,Z3663,Z287⟩,⟨Z644,Z2382,Z644,Z644⟩,⟨(R Z969 u67 67),(R u120 Z2794 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1364 u28 28),(R u121 Z3143 121),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R u100 Z1865 100) u108 108) u116 116),Z3873,(R u7 Z342 7)⟩,⟨(R u71 Z736 71),(R (R Z2483 u108 108) u110 110),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1074 u69 69),(R u120 (R Z2911 u116 116) 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1489,(R Z3233 u64 64),Z1489,Z1489⟩⟩,⟨⟨(R u106 Z470 106),(R u100 Z2048 100),Z4002,(R u106 Z470 106)⟩,⟨Z795,(R Z2588 u116 116),Z795,Z795⟩,⟨(R u71 Z1163 71),(R u121 Z2945 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1530,Z3328,Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1553,Z3385,(R u1 Z6 1)⟩,⟨Z493,(R u121 (R u106 Z2096 106) 121),(R (R Z4027 u26 26) u90 90),Z493⟩,⟨Z803,Z2637,Z803,Z803⟩,⟨Z1177,(R u60 (R u57 Z3000 57) 60),Z1177,Z1177⟩⟩,⟨⟨Z141,Z1595,Z3579,Z141⟩,⟨(R Z597 u108 108),(R u60 Z2233 60),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z940 u3 3),Z2762,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u120 Z1228 120),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u7 Z304 7),Z1657,Z3762,(R u7 Z304 7)⟩,⟨Z676,Z2418,Z676,Z676⟩,⟨Z1017,(R u120 Z2837 120),Z1017,Z1017⟩,⟨Z1390,(R (R Z3180 u58 58) u64 64),Z1390,Z1390⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1885 37),Z3879,(R u71 Z369 71)⟩,⟨(R u71 Z748 71),(R u121 Z2516 121),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1120,(R u121 Z2931 121),Z1120,Z1120⟩,⟨Z1497,Z3263,Z1497,Z1497⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1559,Z3443,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z523,(R (R (R u106 Z2164 106) u108 108) u110 110),(R (R Z4033 u26 26) u90 90),Z523⟩,⟨(R u1 Z823 1),(R Z2643 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1209,(R u57 Z3012 57),Z1209,Z1209⟩⟩,⟨⟨(R u100 Z182 100),Z1604,Z3613,(R u100 Z182 100)⟩,⟨(R Z620 u5 5),(R u101 Z2316 101),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z948,(R Z2776 u56 56),Z948,Z948⟩,⟨(R u121 Z1277 121),(R u57 Z3111 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z321 71),(R u106 (R u100 Z1753 100) 106),Z3780,(R u71 Z321 71)⟩,⟨(R Z703 u110 110),(R Z2433 u103 103),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1021 u116 116),(R u120 Z2888 120),(R Z1021 u116 116),(R Z1021 u116 116)⟩,⟨Z1425,Z3202,Z1425,Z1425⟩⟩,⟨⟨(R u1 Z398 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3958,(R u1 Z398 1)⟩,⟨Z768,(R u121 Z2529 121),Z768,Z768⟩,⟨Z1126,(R u121 Z2936 121),Z1126,Z1126⟩,⟨Z1503,Z3300,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1583,Z3469,(R u1 Z38 1)⟩,⟨(R Z540 u67 67),(R (R u106 Z2168 106) u110 110),Z4141,(R Z540 u67 67)⟩,⟨Z859,(R u60 Z2649 60),Z859,Z859⟩,⟨(R u120 Z1217 120),(R u121 Z3038 121),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1629 u28 28) u64 64),Z3619,(R u100 Z186 100)⟩,⟨Z631,Z2339,Z631,Z631⟩,⟨Z958,(R u120 Z2790 120),Z958,Z958⟩,⟨Z1341,(R u121 Z3137 121),Z1341,Z1341⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3861,(R u7 Z337 7)⟩,⟨(R u7 Z716 7),Z2448,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1051,(R u120 (R Z2907 u116 116) 120),Z1051,Z1051⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z3209 u110 110),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩⟩,⟨⟨Z436,(R u101 Z1941 101),Z3991,Z436⟩,⟨Z790,(R Z2563 u58 58),Z790,Z790⟩,⟨(R u7 Z1141 7),(R u121 Z2942 121),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1514,(R u120 Z3310 120),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1589,Z3528,(R u65 Z69 65)⟩,⟨Z593,(R Z2219 u108 108),Z4147,Z593⟩,⟨Z902,(R u37 Z2710 37),Z902,Z902⟩,⟨(R u120 Z1224 120),(R Z3050 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z290,Z1643,Z3665,Z290⟩,⟨Z652,(R Z2408 u39 39),Z652,Z652⟩,⟨Z970,(R u120 Z2795 120),Z970,Z970⟩,⟨(R Z1366 u28 28),(R u121 Z3144 121),(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R u7 Z344 7),(R (R u100 Z1867 100) u116 116),Z3874,(R u7 Z344 7)⟩,⟨(R u71 Z739 71),(R (R Z2484 u108 108) u110 110),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1076,(R u57 Z2920 57),Z1076,Z1076⟩,⟨Z1490,(R Z3234 u64 64),Z1490,Z1490⟩⟩,⟨⟨(R u106 Z479 106),(R u120 (R u100 Z2049 100) 120),(R (R Z4017 u26 26) u90 90),(R u106 Z479 106)⟩,⟨Z796,(R Z2589 u116 116),Z796,Z796⟩,⟨(R u71 Z1169 71),(R u121 Z2977 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1534,Z3331,Z1534,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1554,Z3390,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z515 u3 3),(R u121 (R u106 Z2100 106) 121),(R (R Z4028 u26 26) u90 90),(R Z515 u3 3)⟩,⟨Z804,Z2639,Z804,Z804⟩,⟨Z1184,(R u60 (R u57 Z3001 57) 60),Z1184,Z1184⟩⟩,⟨⟨Z152,Z1597,Z3589,Z152⟩,⟨(R Z598 u108 108),(R u60 Z2242 60),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z944,Z2770,Z944,Z944⟩,⟨(R u57 Z1248 57),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z305 7),Z1658,Z3763,(R u7 Z305 7)⟩,⟨Z678,Z2420,Z678,Z678⟩,⟨(R Z1018 u116 116),(R u120 Z2839 120),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1391,(R (R Z3181 u58 58) u64 64),Z1391,Z1391⟩⟩,⟨⟨(R u71 Z370 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3880,(R u71 Z370 71)⟩,⟨(R u71 Z749 71),(R u121 Z2519 121),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1121,(R u121 Z2932 121),Z1121,Z1121⟩,⟨Z1498,(R u120 Z3292 120),Z1498,Z1498⟩⟩⟩,⟨⟨⟨Z35,Z1560,Z3449,Z35⟩,⟨Z525,(R (R (R u106 Z2165 106) u108 108) u110 110),Z4071,Z525⟩,⟨(R u65 Z840 65),(R Z2644 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 Z1212 120),(R u57 Z3013 57),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u100 Z183 100),Z1606,Z3614,(R u100 Z183 100)⟩,⟨(R Z621 u5 5),(R u101 Z2317 101),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z950,(R u120 Z2780 120),Z950,Z950⟩,⟨(R u121 Z1279 121),(R u57 Z3112 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1754 100),Z3810,(R u71 Z330 71)⟩,⟨(R Z704 u110 110),Z2435,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1022 u116 116),(R u120 Z2889 120),(R Z1022 u116 116),(R Z1022 u116 116)⟩,⟨Z1426,(R Z3205 u110 110),Z1426,Z1426⟩⟩,⟨⟨(R u65 Z415 65),(R u37 Z1913 37),(R (R Z3962 u26 26) u90 90),(R u65 Z415 65)⟩,⟨Z774,(R u121 Z2532 121),Z774,Z774⟩,⟨(R u7 Z1132 7),(R u121 Z2938 121),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1504,(R u120 Z3304 120),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1584,Z3500,(R u1 Z39 1)⟩,⟨Z546,(R (R (R u106 Z2169 106) u108 108) u110 110),Z4142,Z546⟩,⟨Z877,Z2651,Z877,Z877⟩,⟨Z1219,(R u121 Z3039 121),Z1219,Z1219⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1631 u28 28) u64 64),Z3620,(R u100 Z187 100)⟩,⟨Z635,Z2343,Z635,Z635⟩,⟨Z961,(R u120 Z2791 120),Z961,Z961⟩,⟨(R Z1362 u28 28),(R u121 Z3138 121),(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨(R u7 Z339 7),(R u100 Z1845 100),Z3866,(R u7 Z339 7)⟩,⟨(R u7 Z723 7),(R Z2459 u64 64),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1054,(R u120 (R Z2908 u116 116) 120),Z1054,Z1054⟩,⟨Z1469,(R Z3210 u110 110),Z1469,Z1469⟩⟩,⟨⟨Z440,Z2011,Z3998,Z440⟩,⟨Z791,(R Z2565 u58 58),Z791,Z791⟩,⟨(R u71 Z1158 71),(R u121 Z2943 121),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1515,Z3320,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1590,Z3545,(R u65 Z70 65)⟩,⟨(R Z594 u108 108),(R Z2220 u108 108),Z4148,(R Z594 u108 108)⟩,⟨Z906,Z2748,Z906,Z906⟩,⟨Z1225,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z1225,Z1225⟩⟩,⟨⟨Z293,Z1644,Z3670,Z293⟩,⟨Z656,Z2409,Z656,Z656⟩,⟨Z977,Z2806,Z977,Z977⟩,⟨Z1378,(R u121 Z3149 121),Z1378,Z1378⟩⟩,⟨⟨Z360,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3875,Z360⟩,⟨(R u71 Z740 71),(R Z2485 u110 110),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1097,(R u57 Z2922 57),Z1097,Z1097⟩,⟨Z1494,Z3246,Z1494,Z1494⟩⟩,⟨⟨(R u106 Z481 106),(R u120 (R u100 Z2054 100) 120),(R (R Z4018 u26 26) u90 90),(R u106 Z481 106)⟩,⟨Z797,(R Z2591 u116 116),Z797,Z797⟩,⟨(R u71 Z1172 71),(R u121 (R u106 Z2978 106) 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1541,Z3339,Z1541,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1556,Z3397,(R u65 Z22 65)⟩,⟨Z520,(R u121 Z2106 121),(R (R Z4029 u26 26) u90 90),Z520⟩,⟨Z805,(R Z2641 u116 116),Z805,Z805⟩,⟨Z1196,(R u60 (R u57 Z3002 57) 60),Z1196,Z1196⟩⟩,⟨⟨Z153,Z1598,Z3593,Z153⟩,⟨Z599,(R u37 Z2285 37),Z599,Z599⟩,⟨Z945,Z2771,Z945,Z945⟩,⟨(R u121 Z1274 121),(R u57 Z3106 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u106 (R u100 Z1749 100) 106),Z3764,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z690,Z2421,Z690,Z690⟩,⟨(R Z1019 u116 116),(R u120 Z2841 120),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1392,(R (R Z3184 u58 58) u64 64),Z1392,Z1392⟩⟩,⟨⟨Z386,(R u101 Z1891 101),Z3881,Z386⟩,⟨(R u71 Z751 71),(R u121 Z2523 121),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1123,(R u121 Z2933 121),Z1123,Z1123⟩,⟨Z1499,(R u120 Z3298 120),Z1499,Z1499⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1581,Z3452,(R u1 Z36 1)⟩,⟨Z529,(R (R (R u106 Z2166 106) u108 108) u110 110),Z4073,Z529⟩,⟨(R u65 Z845 65),(R Z2645 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1213,(R u121 Z3036 121),Z1213,Z1213⟩⟩,⟨⟨Z184,Z1608,Z3615,Z184⟩,⟨(R Z625 u5 5),(R Z2325 u110 110),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z952,(R u120 Z2781 120),Z952,Z952⟩,⟨(R u121 Z1280 121),(R u121 Z3132 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u106 Z1755 106),Z3830,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z707 7),Z2436,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1032,(R u120 Z2901 120),Z1032,Z1032⟩,⟨Z1428,(R Z3207 u110 110),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1932 101),(R (R Z3981 u26 26) u90 90),(R u65 Z418 65)⟩,⟨Z780,(R Z2537 u97 97),Z780,Z780⟩,⟨(R u7 Z1135 7),(R u121 Z2940 121),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1509,(R u120 Z3305 120),Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1585,Z3501,(R u65 Z63 65)⟩,⟨Z553,Z2170,Z4145,Z553⟩,⟨Z891,(R u60 Z2656 60),Z891,Z891⟩,⟨(R u120 Z1221 120),(R u121 Z3040 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1632 u28 28) u64 64),Z3661,(R Z188 u67 67)⟩,⟨Z637,Z2345,Z637,Z637⟩,⟨(R Z964 u67 67),(R u120 Z2793 120),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1363 u28 28),(R u121 Z3142 121),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 Z340 7),(R u100 Z1848 100),Z3868,(R u7 Z340 7)⟩,⟨(R u71 Z733 71),(R (R Z2482 u108 108) u110 110),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1058,(R u120 (R Z2910 u116 116) 120),Z1058,Z1058⟩,⟨Z1470,Z3211,Z1470,Z1470⟩⟩,⟨⟨Z467,(R (R (R Z2032 u36 36) u39 39) u56 56),(R (R Z3999 u26 26) u90 90),Z467⟩,⟨Z794,Z2586,Z794,Z794⟩,⟨(R u71 Z1161 71),(R u121 Z2944 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1516,Z3321,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1591,Z3572,(R u65 Z71 65)⟩,⟨(R Z595 u108 108),Z2222,Z4152,(R Z595 u108 108)⟩,⟨(R Z915 u90 90),Z2753,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 Z1226 120),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R Z295 u69 69),Z1654,Z3690,(R Z295 u69 69)⟩,⟨Z661,Z2411,Z661,Z661⟩,⟨Z998,(R u120 Z2833 120),Z998,Z998⟩,⟨Z1388,(R u121 Z3150 121),Z1388,Z1388⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3877,(R u71 Z365 71)⟩,⟨(R u71 Z742 71),(R (R Z2487 u108 108) u110 110),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1102,(R u57 Z2925 57),Z1102,Z1102⟩,⟨Z1495,Z3258,Z1495,Z1495⟩⟩,⟨⟨(R u106 Z484 106),(R u120 (R u100 Z2056 100) 120),(R (R Z4019 u26 26) u90 90),(R u106 Z484 106)⟩,⟨Z801,Z2594,Z801,Z801⟩,⟨(R u71 Z1174 71),(R u121 (R u106 Z2980 106) 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1542,Z3382,Z1542,Z1542⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2297276 ok2297276)
