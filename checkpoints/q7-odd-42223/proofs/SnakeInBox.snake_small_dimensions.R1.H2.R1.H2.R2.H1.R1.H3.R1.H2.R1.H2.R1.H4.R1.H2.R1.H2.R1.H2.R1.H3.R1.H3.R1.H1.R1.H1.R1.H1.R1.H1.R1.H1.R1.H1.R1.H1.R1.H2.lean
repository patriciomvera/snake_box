import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2467905 : Store4 := (node (node (node (node (node (lf 286725) (lf 88255274378863047984037892) (lf 1153027620231151792) (lf 16712007896)) (node (lf 1187857) (lf 102815948431523) (lf 53331750363153) (lf 3162383)) (node (lf 119307817394327) (lf 106114751733905) (lf 140202833862815) (lf 125354526933016)) (node (lf 53328528793629) (lf 106115557138589) (lf 66527500509225) (lf 105565599039546))) (node (node (lf 10000375941) (lf 125906229436549) (lf 15369543813) (lf 141304224653501)) (node (lf 7674638256168252833928) (lf 486415151055273996) (lf 14832672917) (lf 3178785)) (node (lf 10604478619) (lf 3557179412) (lf 9445746397715736690848) (lf 136349911810076)) (node (lf 88521357631641) (lf 69823350956091) (lf 7315742819) (lf 123158724870216))) (node (node (lf 9740205143287027277828) (lf 127005338443943) (lf 8560262142083443769540) (lf 140754603065534)) (node (lf 99516339658901) (lf 7449485359) (lf 136903761928345) (lf 3342661)) (node (lf 103914654638221) (lf 30239925518358) (lf 130307766132901) (lf 100067101294636)) (node (lf 8265006124671624773784) (lf 106115691405495) (lf 13429720636300764741676) (lf 138553766936676))) (node (node (lf 42334217805837) (lf 97318121824421) (lf 5167947789) (lf 1157564758855778496)) (node (lf 3691175955) (lf 1450033) (lf 16980386013) (lf 3211631)) (node (lf 4228112407) (lf 104466222637226) (lf 128108608413863) (lf 125356405981236)) (node (lf 24741763391523) (lf 9371810785588751483038) (lf 1648386740300103726) (lf 24741763391523)))) (node (node (node (lf 872488965) (lf 99517413499043) (lf 1153027620096835744) (lf 8389615707)) (node (lf 3288604689) (lf 129205167055019) (lf 123709085524113) (lf 3293455)) (node (lf 720660063086346376) (lf 3691421747) (lf 53332690051105) (lf 139648178307096)) (node (lf 35736342732825) (lf 139101174472861) (lf 136904835915977) (lf 126456320278586))) (node (node (lf 13221666949) (lf 30239321546787) (lf 179227241021511) (lf 140754468700348)) (node (lf 3422740499) (lf 130303739125901) (lf 770070) (lf 3227943)) (node (lf 51129505521691) (lf 103915996881045) (lf 6778806307) (lf 98967321215016)) (node (lf 123705863954585) (lf 69823350956079) (lf 16040960235) (lf 136352864600136))) (node (node (lf 110511187370117) (lf 127005875364007) (lf 8560262142083443753096) (lf 141304359002361)) (node (lf 12147957909) (lf 7449468967) (lf 6376087579) (lf 3244363)) (node (lf 8117288054694580748428) (lf 12752183462) (lf 129757741613220) (lf 123156845821996)) (node (lf 1335331) (lf 106115691372719) (lf 139104127590605) (lf 139653412798566))) (node (node (lf 95118293082253) (lf 792726454291169416) (lf 14832771277) (lf 3195139)) (node (lf 10604445847) (lf 35737416605737) (lf 14832738461) (lf 3342703)) (node (lf 10805829783) (lf 104466155389082) (lf 127558852591782) (lf 138550545711156)) (node (lf 55528357404707) (lf 35738289045536) (lf 131407344877742) (lf 55528357404707)))) (node (node (node (lf 2483134469) (lf 95119098552453) (lf 1459208065542299652) (lf 8523833403)) (node (lf 10805715085) (lf 1417261) (lf 1810649) (lf 3211543)) (node (lf 972865490711134344) (lf 3959873587) (lf 53332622835744) (lf 100066027552796)) (node (lf 53330676293661) (lf 139100905906333) (lf 136904835899561) (lf 109964048269376))) (node (node (lf 22541666164741) (lf 56628540153895) (lf 1646665) (lf 69827243663423)) (node (lf 29139004465171) (lf 8707655931444491223180) (lf 16711950553) (lf 3309867)) (node (lf 51129505521685) (lf 12148048020) (lf 59930162520101) (lf 109962437656616)) (node (lf 123705863938201) (lf 69823216705591) (lf 1941613) (lf 126458870415456))) (node (node (lf 110512261177481) (lf 1384489) (lf 1917132) (lf 141304358969537)) (node (lf 12147925125) (lf 12819243183) (lf 68725718605853) (lf 3178833)) (node (lf 8117414157133615890572) (lf 104465886920854) (lf 61029808365639) (lf 136350985551916)) (node (lf 6644080675) (lf 140200686117023) (lf 1135037413930598572) (lf 138555109113976))) (node (node (lf 918820095555379332) (lf 1044931881915957384) (lf 13758931085) (lf 3293443)) (node (lf 18143619751945) (lf 11215841098488869093392) (lf 6510338139) (lf 85772107743256)) (node (lf 12819095707) (lf 139101174472891) (lf 57731273498697) (lf 109963377180726)) (node (lf 55528357437477) (lf 4362469408) (lf 1007667) (lf 55528357437477)))) (node (node (node (lf 9463472261) (lf 125905424130181) (lf 13490495621) (lf 8389607532)) (node (lf 14026940553) (lf 59926672416805) (lf 1810581) (lf 3195163)) (node (lf 32437539397651) (lf 3959840787) (lf 123709890896033) (lf 123155772080156)) (node (lf 53330676293649) (lf 1564735) (lf 1049465172316979368) (lf 1572928))) (node (node (lf 40133852274697) (lf 96218610196643) (lf 468418346611163144) (lf 69827176415294)) (node (lf 29139004465157) (lf 1433647) (lf 16711884953) (lf 3277119)) (node (lf 414348759850500108) (lf 30239992635415) (lf 468429893160960036) (lf 1376296)) (node (lf 106113677861009) (lf 69823216672799) (lf 68726792429645) (lf 139653010145376))) (node (node (lf 900812294115631236) (lf 468400752277372964) (lf 7315529805) (lf 141304224555201)) (node (lf 1677910035) (lf 16040452267) (lf 68725718491165) (lf 3277151)) (node (lf 6375612447) (lf 549471593488007194) (lf 495453140528414758) (lf 102266661453876)) (node (lf 11476967587) (lf 140200551866543) (lf 1957999) (lf 11476967587))) (node (node (lf 1302673) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 3211529)) (node (lf 17593863946248) (lf 106114751783081) (lf 69825498701855) (lf 100065759117336)) (node (lf 8191210140627843104918) (lf 103916399599773) (lf 57731273269289) (lf 1490998)) (node (lf 29140078338053) (lf 141300197744801) (lf 141303956185305) (lf 29140078338053))))) (node (node (node (node (lf 141839281831940) (lf 95119098552483) (lf 1153027620231151776) (lf 140754200363224)) (node (lf 2214731785) (lf 129204227498147) (lf 1513254010118275088) (lf 3211535)) (node (lf 119307280507017) (lf 797232803100295312) (lf 15034212510) (lf 1245208)) (node (lf 35736342749209) (lf 139101174472885) (lf 136904835916005) (lf 109963645616186))) (node (node (lf 11074117765) (lf 8412490009117514285188) (lf 1026932878649892996) (lf 141304224522429)) (node (lf 1543675923) (lf 97318390292621) (lf 120960776175764) (lf 3244321)) (node (lf 12483526811) (lf 29140413874196) (lf 9445746396616225063072) (lf 138548935098396)) (node (lf 106113677910173) (lf 35738356211759) (lf 7315742763) (lf 125357748158536))) (node (node (lf 84122371432581) (lf 127005875314855) (lf 7969930299079227113608) (lf 140754602934462)) (node (lf 10537345173) (lf 4228243499) (lf 1117015867454455960) (lf 3227975)) (node (lf 121506840682637) (lf 34088551759894) (lf 129757943210180) (lf 102266124582956)) (node (lf 8265006124671624773776) (lf 106115691405487) (lf 139104127639781) (lf 139653278580836))) (node (node (lf 9887797121270329483268) (lf 92919941079177) (lf 7315628109) (lf 1157563659344150720)) (node (lf 3691241495) (lf 26941189365801) (lf 15101304989) (lf 3244399)) (node (lf 6375596055) (lf 104466222637210) (lf 130857454854342) (lf 126455917625396)) (node (lf 29139809902627) (lf 9371810785588483047582) (lf 140203773485287) (lf 29139809902627)))) (node (node (node (lf 1409359877) (lf 125905692565667) (lf 1613893) (lf 8389615675)) (node (lf 5436088337) (lf 129205167022243) (lf 123159329734856) (lf 3326223)) (node (lf 7969714099905612644488) (lf 3959857203) (lf 53332689952801) (lf 92369446043676)) (node (lf 53328528777241) (lf 103915996946589) (lf 136904835915945) (lf 1523770))) (node (node (lf 13221798021) (lf 56627600613411) (lf 1638599) (lf 1153060608667254972)) (node (lf 1220629) (lf 130303739076749) (lf 573462) (lf 3309863)) (node (lf 51129237069845) (lf 103366241058964) (lf 7181492323) (lf 100066832859176)) (node (lf 123708011454623) (lf 69823350956063) (lf 15906726059) (lf 138551887888456))) (node (node (lf 110512261111941) (lf 819750800968704162) (lf 745549) (lf 141304359002337)) (node (lf 99516339626117) (lf 7449600047) (lf 1810525) (lf 3260747)) (node (lf 8117414157133615939732) (lf 12752183446) (lf 1062977070777794724) (lf 125355869110316)) (node (lf 2617548835) (lf 106115691372703) (lf 139104127590573) (lf 2031736))) (node (node (lf 112710479126669) (lf 1044931881915957412) (lf 15906513101) (lf 3227907)) (node (lf 12215107735) (lf 26941055115281) (lf 16980353181) (lf 3252619)) (node (lf 12819112095) (lf 106115557187765) (lf 130857387475110) (lf 139650057355316)) (node (lf 55528894275619) (lf 4362584112) (lf 139654017663150) (lf 55528894275619)))) (node (node (node (lf 2483200005) (lf 125905692598437) (lf 1459221259950268420) (lf 8255266875)) (node (lf 11879456909) (lf 59926672416811) (lf 1777861) (lf 3227927)) (node (lf 972865490711117960) (lf 3691405347) (lf 53332488618016) (lf 102265050841116)) (node (lf 35736342700049) (lf 9298023808194401632412) (lf 128108474212521) (lf 123158187999296))) (node (node (lf 40133852209157) (lf 10846928735012546469922) (lf 40136939708425) (lf 69826438225983)) (node (lf 15944596496389) (lf 8707709976289488486540) (lf 15101272217) (lf 3178801)) (node (lf 144131132739452940) (lf 103366241058964) (lf 59930430971941) (lf 123156577386536)) (node (lf 106113677893777) (lf 69823216705583) (lf 68726792478821) (lf 1835104))) (node (node (lf 110512261243017) (lf 26940786663461) (lf 1679437) (lf 141304358772929)) (node (lf 810733705035423876) (lf 16040468655) (lf 68725987057741) (lf 3211601)) (node (lf 2214846491) (lf 1531963) (lf 61029808365607) (lf 138550008840236)) (node (lf 2886000675) (lf 105015911309487) (lf 1067481769849749676) (lf 139654620758136))) (node (node (lf 918828891648401540) (lf 1044931881915941000) (lf 15906611405) (lf 3326211)) (node (lf 144128933447761928) (lf 11215908654132681342992) (lf 69825498701915) (lf 92369177608216)) (node (lf 14966579355) (lf 103916399665325) (lf 57731273498665) (lf 123157516910646)) (node (lf 29139809902597) (lf 106115691421873) (lf 811059) (lf 29139809902597)))) (node (node (node (lf 10000343173) (lf 99517413499013) (lf 125907571875973) (lf 8389607516)) (node (lf 11879587985) (lf 216197523944275980) (lf 1613973) (lf 3244315)) (node (lf 10404368998033204142098) (lf 1482805) (lf 8302034753247350751392) (lf 125354795368476)) (node (lf 87045020344130017658339344) (lf 35738356244535) (lf 1117020816129196200) (lf 136352327729216))) (node (node (lf 40134926016521) (lf 100616656707747) (lf 468418346611146760) (lf 69826371108926)) (node (lf 10182728842672787832836) (lf 3288719403) (lf 136904298930377) (lf 3350935)) (node (lf 414348759850450956) (lf 34638307581975) (lf 486444291670442020) (lf 138549740404776)) (node (lf 123705863905425) (lf 96111964126363120197550110) (lf 68726792429613) (lf 126459138850916))) (node (node (lf 900812294652502148) (lf 468396903785332744) (lf 5436448781) (lf 141303956119745)) (node (lf 30238650343447) (lf 12819226791) (lf 12839366271999406604316) (lf 3318163)) (node (lf 2080595991) (lf 105016045559979) (lf 468430992672604198) (lf 105565196386356)) (node (lf 11476983971) (lf 140200551866527) (lf 69826438324327) (lf 11476983971))) (node (node (lf 1433745) (lf 10994736881380318601250) (lf 1712209) (lf 3227913)) (node (lf 17593863929864) (lf 106114751766697) (lf 8523604059) (lf 102264782405656)) (node (lf 1318945) (lf 139100906021037) (lf 66527500738633) (lf 136351656640566)) (node (lf 55528894341157) (lf 106115557105825) (lf 140754200363224) (lf 55528894341157))))) (node (node (node (node (lf 1335429) (lf 99517145063587) (lf 9445602264933595480224) (lf 8523849851)) (node (lf 3288473609) (lf 129205167038635) (lf 1513262256791060496) (lf 3244303)) (node (lf 88520954912905) (lf 864788446912544912) (lf 17047478430) (lf 136349643374616)) (node (lf 53330676293663) (lf 106115557073053) (lf 128108608659657) (lf 123157785346106))) (node (node (lf 13221601413) (lf 8412526040113556504708) (lf 1630279) (lf 140754468831452)) (node (lf 1812111379) (lf 130304007577771) (lf 6375923735) (lf 3178789)) (node (lf 12483543195) (lf 29140413874196) (lf 6913040483) (lf 139648446742556)) (node (lf 123705863954589) (lf 35738356211743) (lf 7449960547) (lf 126457259802696))) (node (node (lf 92918464454789) (lf 100617059360931) (lf 8560226109437932765320) (lf 1153061708313116862)) (node (lf 99516071190661) (lf 7449468971) (lf 6376104027) (lf 3162443)) (node (lf 121508719763613) (lf 105015642742935) (lf 129757943210148) (lf 105564659515436)) (node (lf 8265006124671624741008) (lf 106115691405471) (lf 130307900350637) (lf 1884262))) (node (node (lf 86321394720901) (lf 128104447402121) (lf 3984911095072614285324) (lf 3162371)) (node (lf 10256632915856673923090) (lf 35737416622125) (lf 139103322218653) (lf 3285391)) (node (lf 6375858207) (lf 855787295844155546) (lf 130857454854310) (lf 1474612)) (node (lf 55528088969251) (lf 1581121) (lf 140203773452463) (lf 55528088969251)))) (node (node (node (lf 2483101701) (lf 125906229436579) (lf 55530505183301) (lf 8523833451)) (node (lf 5436219409) (lf 837765199746654370) (lf 114912656949392) (lf 3178773)) (node (lf 972865490711134356) (lf 3557187619) (lf 53332622934096) (lf 94568469331996)) (node (lf 35736342732817) (lf 139100905971885) (lf 128108608430249) (lf 138550948364346))) (node (node (lf 7231862348606289805445) (lf 30239724216359) (lf 15436677319) (lf 139104060407996)) (node (lf 15944596496403) (lf 6936768500368374268044) (lf 6308806678) (lf 3326247)) (node (lf 51129237069837) (lf 12617949348) (lf 6913024035) (lf 102265856147496)) (node (lf 88521223381137) (lf 34638576148527) (lf 16040943787) (lf 139651399532616))) (node (node (lf 92919001391241) (lf 1035923583082487970) (lf 181426532859980) (lf 141304359002305)) (node (lf 10537312389) (lf 11879702699) (lf 68725987057755) (lf 3293515)) (node (lf 8117414157133615939724) (lf 12282282134) (lf 1892455) (lf 126455380754476)) (node (lf 2885984291) (lf 140200686117047) (lf 130307497500845) (lf 2064508))) (node (node (lf 95118293049477) (lf 8560081976655523119240) (lf 14832738501) (lf 3252619)) (node (lf 1253401) (lf 35737416605713) (lf 139103053652125) (lf 3187075)) (node (lf 14966595743) (lf 106115557187757) (lf 1908841) (lf 102266795671606)) (node (lf 29140078370853) (lf 4362584096) (lf 139654017630382) (lf 29140078370853)))) (node (node (node (lf 4630683653) (lf 99517145063557) (lf 13758963909) (lf 2072701)) (node (lf 10805715081) (lf 59926403964965) (lf 1777813) (lf 3277079)) (node (lf 1269787) (lf 3691405331) (lf 123710025179297) (lf 105563585773596)) (node (lf 53328528744465) (lf 9298010295745849426076) (lf 136904835670185) (lf 125357211287616))) (node (node (lf 40134925950981) (lf 10847144907794660253730) (lf 468418346611163204) (lf 69827176546398)) (node (lf 29139004497941) (lf 8707709974640019669132) (lf 16711885001) (lf 3244337)) (node (lf 3394345040695296950284) (lf 1499191) (lf 486445941139456068) (lf 125355600674856)) (node (lf 123705863938193) (lf 69823216705567) (lf 59930565189677) (lf 136354475212896))) (node (node (lf 756688309946753156) (lf 57727649128487) (lf 5436448837) (lf 141304224751841)) (node (lf 1237015) (lf 11745452199) (lf 53332555702301) (lf 3195229)) (node (lf 2214846487) (lf 549473243359494186) (lf 61029808136231) (lf 139649520484396)) (node (lf 3615787041520735256611) (lf 105015911309471) (lf 1135037413930401964) (lf 139654889193596))) (node (node (lf 385041) (lf 1400875) (lf 14832738445) (lf 3350935)) (node (lf 17593863946260) (lf 97318524526761) (lf 8523620447) (lf 94568200896536)) (node (lf 12819095703) (lf 103916399665309) (lf 66527500755017) (lf 125356540198966)) (node (lf 55528894308389) (lf 141300197744829) (lf 8188084274) (lf 55528894308389)))) (node (node (node (lf 11074084997) (lf 125906229502117) (lf 15369609413) (lf 68727664902236)) (node (lf 14027071633) (lf 486415151055323172) (lf 14832836757) (lf 3277083)) (node (lf 10404369013426501148690) (lf 29140480991253) (lf 9445746397716005191840) (lf 126454307012636)) (node (lf 87046200935750735069642768) (lf 35738356244527) (lf 1925227) (lf 138551351017536))) (node (node (lf 40134926082057) (lf 127004935774371) (lf 114912455598217) (lf 141304358887615)) (node (lf 10182836929063844724740) (lf 3288719399) (lf 123709622395033) (lf 3178821)) (node (lf 88521223397525) (lf 34088551858214) (lf 486445941139210276) (lf 139649252048936)) (node (lf 123708011454617) (lf 96114251527134608856825886) (lf 59930162339885) (lf 1867876))) (node (node (lf 1155085) (lf 468400752277372936) (lf 6241755205) (lf 1157564759124410592)) (node (lf 2080579607) (lf 16040452263) (lf 12839492372788972978204) (lf 3244397)) (node (lf 4228112411) (lf 103916399583387) (lf 495453140528185382) (lf 109963242962996)) (node (lf 93469629776035) (lf 140200551833775) (lf 69826438291503) (lf 93469629776035))) (node (node (lf 1433759) (lf 96218878664867) (lf 53331750395977) (lf 3178765)) (node (lf 119307280507029) (lf 97318390276241) (lf 8523603999) (lf 105563317338136)) (node (lf 18144022470681) (lf 139100906021021) (lf 66527500738601) (lf 138550679928886)) (node (lf 55528357404677) (lf 141300197728433) (lf 17181909224) (lf 55528357404677))))) (node (node (node (node (lf 1327236) (lf 125905424130211) (lf 1153027620231053472) (lf 8389615723)) (node (lf 5435957257) (lf 102816082649251) (lf 123709085556937) (lf 3260687)) (node (lf 119307280490633) (lf 864788446912512144) (lf 1843297) (lf 138548666662936)) (node (lf 18143888220177) (lf 139101174472877) (lf 128108608659625) (lf 125356808634426))) (node (node (lf 11074183301) (lf 1368103) (lf 6912811079) (lf 140754468831420)) (node (lf 1812127763) (lf 130303739125925) (lf 770118) (lf 3211559)) (node (lf 1286173) (lf 3557064724) (lf 7181475939) (lf 94569274638376)) (node (lf 106113677910169) (lf 69823350956087) (lf 7449960491) (lf 1638472))) (node (node (lf 92919001325701) (lf 127005875298467) (lf 8560262138234951729288) (lf 140203706269886)) (node (lf 10268876933) (lf 4228243495) (lf 6241869851) (lf 3195211)) (node (lf 6936696433977169445004) (lf 104465886920854) (lf 127558718357668) (lf 109962706092076)) (node (lf 8265006124671490523280) (lf 140200686117051) (lf 139104127639725) (lf 138553901154406))) (node (node (lf 95117487743109) (lf 128104447385737) (lf 14027432133) (lf 3187075)) (node (lf 100615985504407) (lf 35737416622121) (lf 16980353229) (lf 3309935)) (node (lf 10805829787) (lf 103366643761306) (lf 1071984270166769830) (lf 136351522422836)) (node (lf 29140078338083) (lf 35738356162593) (lf 139654017663206) (lf 29140078338083)))) (node (node (node (lf 1409392645) (lf 99517413531813) (lf 55530236715013) (lf 8523833435)) (node (lf 9731940489) (lf 1053937981860438178) (lf 123159329734800) (lf 3326229)) (node (lf 972861642219094152) (lf 3557187603) (lf 53332622934048) (lf 98966515908636)) (node (lf 53328528777233) (lf 139100905971869) (lf 136904835899593) (lf 139650460008506))) (node (node (lf 1122313) (lf 56628003282983) (lf 1884359) (lf 2089087)) (node (lf 29138736029715) (lf 8707709976289488486564) (lf 15101272265) (lf 3195179)) (node (lf 18143888187405) (lf 12617949332) (lf 1876069) (lf 105564391079976)) (node (lf 106113677893785) (lf 34638576148511) (lf 130857723322538) (lf 125359358771296))) (node (node (lf 110511187435657) (lf 1035927981531660455) (lf 1925325) (lf 141304358969569)) (node (lf 12147990677) (lf 11879702695) (lf 53332555816989) (lf 3342667)) (node (lf 8117414155484147122316) (lf 104465886920854) (lf 61029942616135) (lf 1409068)) (node (lf 3422855203) (lf 140200686117039) (lf 139104127393965) (lf 2080894))) (node (node (lf 112711552966797) (lf 1044928033423917192) (lf 15906480325) (lf 3285391)) (node (lf 18143619768341) (lf 35737416572945) (lf 1826911) (lf 3219847)) (node (lf 10671579287) (lf 106115557187741) (lf 66527500755045) (lf 105565330604086)) (node (lf 24741763391493) (lf 35738289045536) (lf 1007715) (lf 24741763391493)))) (node (node (node (lf 4630814725) (lf 125906229469349) (lf 15369576645) (lf 68727664902236)) (node (lf 11879456905) (lf 26941055082509) (lf 1810629) (lf 3326231)) (node (lf 32437673631771) (lf 3959840803) (lf 141302345474257) (lf 109961632350236)) (node (lf 53330676293657) (lf 9298023808193998979228) (lf 1117020816129425608) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 10847144912193109418018) (lf 468414498119122952) (lf 69827176546366)) (node (lf 29138736029701) (lf 8707709976289488437388) (lf 14564270233) (lf 3309873)) (node (lf 414348759850500116) (lf 34638307680279) (lf 486445941139456036) (lf 126455112319016)) (node (lf 123708011454621) (lf 69823216672815) (lf 68726792478765) (lf 138553498501216))) (node (node (lf 900803498022609028) (lf 216195324652584968) (lf 6241787981) (lf 141304224751809)) (node (lf 30238247673875) (lf 12819226795) (lf 68725987057693) (lf 3277149)) (node (lf 4228128799) (lf 549473243359494170) (lf 495453140528414790) (lf 100067638165556)) (node (lf 11208532131) (lf 140200551866551) (lf 1135037413527748780) (lf 11208532131))) (node (node (lf 148437157003280) (lf 32438613270563) (lf 15906480269) (lf 3178761)) (node (lf 13745371906056) (lf 106114751783085) (lf 6510338079) (lf 98966247473176)) (node (lf 14966579351) (lf 139100906021045) (lf 66527500754985) (lf 126456051843126)) (node (lf 55528088969221) (lf 141300197744817) (lf 2039929) (lf 55528088969221)))) (node (node (node (lf 13221568645) (lf 125905692565637) (lf 13758931077) (lf 8389492828)) (node (lf 14027202705) (lf 486413501586505740) (lf 14564237461) (lf 3326235)) (node (lf 102815008792731) (lf 3557179428) (lf 9445746397716005126304) (lf 1277980)) (node (lf 87046201075363972919820304) (lf 35738356244511) (lf 7449976939) (lf 139650862661696))) (node (node (lf 9740061028098951421956) (lf 100617059377319) (lf 128106595131529) (lf 140754603065566)) (node (lf 86321931657349) (lf 4228259887) (lf 136904298930329) (lf 3227973)) (node (lf 88521223397517) (lf 34088551858198) (lf 130307766132933) (lf 98967589650476)) (node (lf 123708011454609) (lf 96114251522628260181950494) (lf 68726792233005) (lf 136354743648356))) (node (node (lf 24740957888517) (lf 468400752277356552) (lf 7315497029) (lf 1157564759124213952)) (node (lf 3691192343) (lf 16040583343) (lf 15101305037) (lf 3309933)) (node (lf 6375596059) (lf 105015911211163) (lf 131407277777063) (lf 123157382692916)) (node (lf 1351717) (lf 140200551833759) (lf 1648378493627318318) (lf 1351717))) (node (node (lf 11678236816) (lf 102816082665643) (lf 53331750395921) (lf 3195149)) (node (lf 88520954929289) (lf 106114751766673) (lf 12913288357932669026334) (lf 109961363914776)) (node (lf 35736342749213) (lf 106115557138605) (lf 57731139051561) (lf 139650191573046)) (node (lf 55528894275589) (lf 869299194305052832) (lf 17181909208) (lf 55528894275589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5e3de856f0f89 0x1f6626784f10a1d 0x1f6e07184f70951 0xcf23eec215000d) (w 0x76400347df8be6 0x1f7610287dc8fc3 0x1f8e0da81a500fd 0xd7e1bc835f0565)) (q (w 0xbc434086ed0d65 0x19d433947e580ee 0x182c30c46738006 0x1fa61c186268fcf) (w 0x1b223f5c4e10c49 0xc226866b0dd6 0x1fbe27384508fdb 0xc7a3f8c3090641))) (q (q (w 0x19b433547f38616 0x1a0a336c0030cd7 0xc03b86690dde 0x17c08c81170feb) (w 0xfa202fc13b026e 0x824003411785d2 0x17fa09dc21b0233 0xc2c19047f78972)) (q (w 0x1fee0cb83ec8ff3 0x1fa3fec1f5063d 0xc7a3ffc1ab037e 0x7b418f480183f6) (w 0x201626b850e9007 0x1a2e03b86750d15 0xd02403c069056d 0xcca404c5590be6)))) (q (q (q (w 0x33c199480b86ea 0x203e0ef8544901b 0xcc2408c1bb00fd 0x205610b88138192) (w 0x186240bc207000d 0x5ec1f648198b62 0x83411080069037 0x207e2e48450903b)) (q (w 0x207a410c4eb0c59 0x13d4287481f8b86 0x20962c385649047 0xcc2413c7dd0659) (w 0x10842a44829903a 0x20b62c885449057 0x324417c383065d 0x20ce10e832c9063))) (q (q (w 0x180241ac49b0a91 0x13ac31448378972 0x20ee24985469073 0xd241a6817501d1) (w 0x1a0c37786c6907b 0x48241fc077089a 0x2074199484182e6 0x21162c185fa9087)) (q (w 0x43a2a9c5530c6d 0x128a423c0c9096e 0x164c2a148498192 0xe0c413484b882e) (w 0x213e3258792909b 0x150a428c1bd0f65 0x195c3014853882e 0x21561bf832c8c07))))) (q (q (q (q (w 0x164c42bc4170a8d 0x164c109854690b3 0x1bbc357485b882e 0x217610180068d5f) (w 0x1e6242fc58f0c01 0x1a62430c74f05f6 0x130442f46998dde 0x21962ca860090c7)) (q (w 0xf1c1b148678982 0x21ae102832c90d3 0x9cc13881d70449 0x21b617c807e844b) (w 0x9c2301c4c10c05 0xd1a437c2f9047e 0x8ec1a648718792 0x1fa43ac00710e7))) (q (q (w 0x21e6168887782d6 0x1c43dc23b068d 0x21c611f887090fb 0x1fa1e2c3c500fd) (w 0x76c003487f834e 0x12e432b85fe9103 0x14942b785389107 0x221e1848322910b)) (q (w 0x9a2444c23b04d1 0x2184139488b8472 0xbd411c826c911b 0x12d4300488f8406) (w 0x224e0eb80069123 0x186a44ac3cd0695 0x16ec30c48978c16 0xcc244dc6051133)))) (q (q (q (w 0x227e064889d8fba 0x1892450c24304dd 0xd2a451c46f08da 0x172c2a248a587be) (w 0x22a61048332914f 0x81c13748ab871a 0x22be16b807e915b 0xaba458c37d06c5)) (q (w 0x8fc03f48b38502 0x22de1e0834a916b 0x9ca45cc5951121 0x1fa45dc27103ae) (w 0x18a245ec3cf07a2 0x227245fc4eb0712 0x9d40ee48c1819e 0x230e19e8355044e))) (q (q (w 0x18a2462c4170945 0x168c13d48c789ca 0xd1a464c29b0542 0x233611f88cb87a6) (w 0xd2a467c3d906c1 0xdf431448d187ae 0x22ba46ac4eb11a7 0x59c1b1836702d6)) (q (w 0x235e27a8638915f 0x1b3a1e2c3c30789 0x19d634b844d0cea 0x1fa34bc3b10f3d) (w 0xcc246cc3d907b6 0x173c22848db842e 0x18b446fc5c711bb 0xd82471c4eb11c3)))))) (q (q (q (q (q (w 0x1f7419948e587a6 0x1132474c0cf11cf 0xe641a548eb8d8e 0x23be11c81dc91db) (w 0x150a478c64d0c4d 0x84c45348f38b62 0x239613f88e4914f 0x23d608f83d506c5)) (q (w 0x186a47bc8e500fe 0x176c31a48f98be2 0x23f61d8833e91f7 0xd5247fc5f10c71) (w 0x21c21a49018c22 0x1e40e34903886e 0xb641b041c18382 0x71e2d485eb05be))) (q (q (w 0x10aa482c6050c31 0x19a22c6c42f0b1a 0x149429b49078dde 0x199c362844c9213) (w 0x26c169807e8ccf 0x12420c84468d8b 0x243610385449217 0xa32487c0e700fd)) (q (w 0x8f412083c70426 0x159432085af0a8a 0x151a120c5e30b86 0x215a488c2190842) (w 0x1bb434649138b0a 0x245600180bb0cca 0x1ae248bc09b00fd 0xefc35cc6870dca)))) (q (q (q (w 0xdac19643bf80ee 0x6e418084069233 0x24761e083629237 0x247e118857904b5) (w 0x24861b4816f0241 0x248e2b9823104b1 0x249629b85ef0c31 0xcf2493c58704d5)) (q (w 0x6a440849298462 0x24362c3890c9023 0xad2495c30b1005 0x14da496c37b050a) (w 0x3da497c61d0bde 0x5bc0924931807a 0x24d603782b69267 0x1b5c226866f0d95))) (q (q (w 0x1b2e0f7825e8cdf 0xd2236bc41d0a91 0x3fc13449378476 0x24e623b815081ff) (w 0x18aa49dc5870a89 0x3ea315c3870cae 0x163c2fd493d807a 0x25060c5893c927f)) (q (w 0xfb24a1c3990691 0x1b2422649458312 0x251e10b832c8d93 0xd224a4c19107e1) (w 0x1bb4340494b8486 0x253624180770da2 0xad24a7c4c10bfd 0x16242fd495180de))))) (q (q (q (q (w 0x25560b9812492a7 0xcba4abc0cf065d 0xba41f849598192 0x1a0e341807692b7) (w 0x1fa4aec18b0a25 0x156a4afc2ff05ee 0x37c19f4961884e 0x259611d883c92c7)) (q (w 0xcb24b3c22704b9 0x89c1a649698716 0x25b60fa888692d7 0x35e06d80d70fe9) (w 0x259a4b7c309063d 0xe6c1f44967805e 0x14ac29687ec87d3 0xcae1c0832a92e3))) (q (q (w 0xd341a582db10ed 0x25ce240843890ef 0x25d627184af0945 0x25de188839b12c5) (w 0xd424bcc3090681 0x197c2ff497b844e 0x25fe1b9833292fb 0x186a367c6cf0899)) (q (w 0x260e305898189ae 0x25400d810500ad 0x19ee375867a820b 0x9c24c2c0d50955) (w 0x3da4c3c24300a6 0x1bac35f498981be 0x1bb433280028d7f 0x1a40d681509317)))) (q (q (q (w 0x263e3028638931b 0xc82278c4f1094d 0xc2c192499191f2 0x264e14081dc864b) (w 0x265610182810559 0x200a4cbc6050c35 0x16ec3de499991f2 0xf741ef807e9337)) (q (w 0x21b6180886c933b 0x267e39885770f49 0x267c2c085750e6d 0x26861848802933f) (w 0x268e0fd81ed0e69 0x26961e583c900fd 0x1fa4d3c0d50951 0x39c45a49a982ea))) (q (q (w 0x1e2a4d5c34b0692 0xc243fe49ad8c16 0xdb41e38404935f 0x1e1427a878e9363) (w 0x26d618489289367 0x156a4dbc1f50e95 0xcec25544a5894a 0x1a1e37286868677)) (q (w 0xef435cc6b900ed 0x1b96017810a877b 0x1a824dcc3b10f9d 0x66c350c6810dda) (w 0x1a8403b49bb80ee 0x26f62d486408d43 0xd824dfc1f50f79 0x270e1bc89c1850a))))))) (q (q (q (q (q (q (w 0x1b824e2c0530225 0x11342ef86c70dde 0xc335869a8d8f 0xa0c0ee466b8236) (w 0x271e14083608d37 0x80433286ed0d49 0x17cc29b46658006 0x21e604d88789393)) (q (w 0xa4e5c57d0f79 0x1ae41dd46698cd2 0xc340f9866c8777 0x241c34846b9861e) (w 0x1a1c03b49078006 0x273606f84a88d0f 0x26c24e7c5250ab1 0xf5c32349b18ca6))) (q (q (w 0x23f618888fc93a3 0x24b24e9c56f1211 0x12dc485492d8b8e 0x18f42d485ea9217) (w 0xe33880028c7b 0x1da338c68500ed 0x1a2403b46818d02 0x1136366844c80ef)) (q (w 0x19fa340c6ed0d01 0x1bbc36a467f8dde 0x19a637786688d0b 0x1b0a344c6ef11d5) (w 0x1bac34946c38dd6 0x1aa637586a88d27 0x1da001c6db0005 0x1b6c22640778db6)))) (q (q (q (w 0x1a3e35d868e889b 0x1ab234fc6bb0d3d 0xb7c31e46ad8d76 0x1aee1bc88f68c7b) (w 0x802120c5870481 0x19b435286c90b72 0xc2419e42019316 0x1b36184833e8d4b)) (q (w 0x1b2236ac0eb0211 0x186426884d90c0e 0x47c1b246db8c3e 0xbfc1e286eb80fe) (w 0x28217bc36d05ee 0xf5c1b046ed808a 0xc34187866c8ddf 0xaa4153802c91d7))) (q (q (w 0x23de1eb83688553 0xd2a4eac2fb07fd 0xdb41ff895f01ce 0x8ec0ee49d78782) (w 0x1fa4ecc2810406 0x16ba4edc2fd05ea 0x35408649dd8bc6 0xab24efc2270682)) (q (w 0x3aa4f0c37900d2 0x64409b49e382de 0x178c2b149e589ae 0xc44116833c93cf) (w 0x27ae03c830293d3 0x27a24f6c22901ad 0x13bc32149e9875a 0x27b611689ec93df))))) (q (q (q (q (w 0x9e24f8c2e907d5 0x169c001c0030d62 0x27ce104832c8d63 0x27d603b86e70bbd) (w 0x752065c0cb000d 0x3ea4fbc2770a5a 0x156a4fcc037032a 0x8c42b989fb8a4a)) (q (w 0x19c4361842893fb 0x28062c4860093ff 0x542501c2d30bd1 0xb742f54a058712) (w 0x1512503c5630ad2 0x184446b4a098b06 0x28360eb824c9417 0x283e0cb81890e31))) (q (q (w 0x14da508c5a90bd1 0xe8446b4a1383e2 0x170c2284a158c22 0x120c33386d0942f) (w 0x14942b985369433 0xea41d586709437 0x287e0f68326943b 0xd424dbc1ed136d)) (q (w 0x257a510c22701aa 0x288e20484030796 0x2512512c6670cf9 0x170c3164a278742) (w 0xed61da86389453 0x1d4a49fc4bb127d 0x12ec5004a2b8276 0x28b62e5862c9403)))) (q (q (q (w 0xed630884f90769 0x18e20cfc6a1033d 0x1f3a0acc15702b2 0x28c63cc8a2f8c9a) (w 0x28ce173839d07d5 0x28d60c1839f07d9 0x1eca51bc2e104b1 0x172c3de4a398cb2)) (q (w 0x192e32587b29477 0x213c3cf4a3d8f9e 0x193432c87b8909f 0x28fe01e825a8cb3) (w 0x972520c3a113e1 0xfb2521c259001a 0xe644bd4a458322 0x7960f2853692f7))) (q (q (w 0x291e25480d50695 0x972524c3af067d 0xfb2525c25f0396 0x1b40164a4d8306) (w 0xc40fb825e949f 0x29460c9867083ef 0x294e19e89ed067d 0x29560f0822904b1)) (q (w 0x2692365c0310d95 0x14a40f24807900e 0x295e106800683cb 0x1d2226dc66f09b5) (w 0x1d3a52cc7190716 0x297638f8a5b8716 0x297e177819307e1 0x11362e0844d0dbd)))))) (q (q (q (q (q (w 0x24a235bc6b705e5 0x78c33446df8622 0x201e40383fe94c3 0x1a0a531c2cb107d) (w 0xea41f54a658d5e 0x36c5244a6785ce 0xb0436340db8622 0x54e0a983569493)) (q (w 0x29a616482c104b1 0x54e1cf815307d9 0x29ae0aa81630a1d 0x19c2536c5271425) (w 0x17d21d6c3af075a 0x1a7c3674a6f8b4a 0xd541ab85a30236 0x29ce16e824a94e3))) (q (q (w 0x25a253ac5bb1425 0x13d431a4a77843a 0x29ee1c0871294f3 0x25fa53ec3850811) (w 0x8c42ad4a7f8192 0x2a042f989289503 0x37c1a14a818af2 0xc4c18a86689507)) (q (w 0x37406c87f48627 0xa2e14581dc81bb 0x243a536c5b514d9 0x26941a4834b0492) (w 0x2a1e05a8320950b 0xc601880b301f5 0xcb2544c1cb0ab1 0xcfa545c20f06e6)))) (q (q (q (w 0xa3a546c309074e 0x1902547c2d503b6 0xfb216ec2db05ba 0x2a4e1d28a91830a) (w 0xda41b0836f0241 0x1db4305877c952b 0x2a662708628952f 0x2a6e105821f000d)) (q (w 0x17fa54ec6490bfd 0x97a311c32f0c46 0x18a254fc57f007a 0x2a02550c4e10caa) (w 0x62c07a4a81884e 0x18a42e387ee9547 0x12c42ff4aa58c4e 0x2aa60628006954f))) (q (q (w 0x20fa555c0c7000d 0x109c2554aad88b2 0x2a9a558c0df155f 0xc042044ab38caa) (w 0x65c1f84ab58366 0x2ae625a8952956f 0x17f255dc1df0661 0x7d450d4abd8b16)) (q (w 0x2afe05a89409437 0x43a560c4930a85 0xb841344ac3803e 0x2b1e060832e958b) (w 0xfc2564c60f107d 0x103c4754acb8332 0x2b3e1c8862c959b 0x1002564c60d1591))))) (q (q (q (q (w 0x77c1994ad192be 0x2b56123835095a7 0xefa56bc6510fed 0x14da56cc4f509ee) (w 0x2b761988adb83be 0x1d0a56fc0a301c9 0x89c2ae4ae19536 0x2b960c5880495c7)) (q (w 0x2b9e00d802704dd 0x1ae619386b90641 0x2ba61d483ab107d 0x1b22575c1f50a79) (w 0x17bc30b4aed8b66 0x16442fe4aef8a6a 0x68c4d28ad095e3 0x149453a4ad18366))) (q (q (w 0x2bd64e4831e95e7 0x19a447580af0641 0xd4257bc6830ce2 0x2dc4754af981d2) (w 0x2bf6193831f15f7 0x2b2a57fc0b5064d 0x160c3004b0185de 0x2c160cc883e9607)) (q (w 0x263a583c17b07fd 0x142430d4b098a12 0xcf4129831e9617 0x118c26686c8961b) (w 0x186a587c61b0c32 0x2c4e2668b118c12 0x43258ac4cb0945 0x180258bc1af0186)))) (q (q (q (w 0x133430f4b198b22 0x2c7606184a29637 0xfaa407c80f063d 0x1a92586c309161a) (w 0x2c861188b1f874e 0x19b2591c5f10c31 0x8a43fa4b25815a 0x109c2564b27845a)) (q (w 0x2cae2ed883e9653 0x1e1a596c30912c5 0xbc2597c7430b76 0x181c304883f0b7e) (w 0x1a04359861b0c3e 0x181c2db86189663 0x134c36782f11667 0x1a043598b31099a))) (q (q (w 0xbc61d183a50d16 0x17d2359c5f112c5 0x109c2534b318a62 0x21c0418510966b) (w 0x2cde0d78408810f 0x52c0a3847500e5 0x6cc0d1807e88eb 0x2cee0f5866c9673)) (q (w 0x2cf618f85f30a71 0x1ff259fc0b10641 0xaf42ac4b418be6 0x23ac59f42c18582) (w 0x2d16058866c9687 0x19c25a3c6a90ce1 0x144c287808d02ca 0x117c2084b49857e)))))))) (q (q (q (q (q (q (q (w 0x44c0b4810e9697 0x2d3e0bb8502969b 0xc7a5a8c0e70221 0x1af42084b5391f2) (w 0x2d5622f86bd9316 0xc7a5abc3871549 0x2d660fd85bb1646 0x186426884d915d9)) (q (w 0x17c418688f90cda 0xc9c18f80b10172 0x2c462688b1095db 0x135c5adc0b51321) (w 0x2d7e326864296bb 0x1fc1a7c0e7069d 0x2d8618082f9134a 0x2d8e26784f30a1d))) (q (q (w 0x18625b2c3091001 0xcb25b3c6070b66 0x172c4784b69841a 0xb5c16d81dc91e3) (w 0x2db60b3891696d7 0x18d25b7c3a70c71 0x109c27a85570bde 0x2dce2c5860096e3)) (q (w 0x150c5bac02b000d 0x158c12385a91412 0x2dde2c18569140e 0x26025bcc219102d) (w 0x130441e4b7b8c0a 0x180412185690856 0x25c1374b7d8b16 0x15842164b7f84d6)))) (q (q (q (w 0x43400d81108ac3 0x2e0e02c81109703 0x3ea5c2c2470699 0x128a019c0b70066) (w 0x3a25c3c0c3096e 0xaec3fa4b8982de 0x6641f38355039a 0x2e2e32887ce87cf)) (q (w 0x17f25c6c4f90c71 0xf042004b8f8c92 0x1326264811c9723 0x1e625c9c65b0f31) (w 0x195c3e64b959716 0x2ce41ff4b978f32 0xe041974b9986de 0x2e7632487ce9737))) (q (q (w 0xdd41974b9f8f9a 0x2e8e10b88569743 0x18da5d2c46b091d 0x2ea61d48ba78bba) (w 0x24720e9c1d30465 0x2e64180807f02de 0xdbc1a58349047e 0x106c2224b998782)) (q (w 0xf741a444458096 0x2dfc1824bab847e 0x127c2a3430584d6 0x2ebe0688006975b) (w 0x155a562c1df1589 0x32c38d4bb1884e 0x2ece30286348197 0x2ed61a681750691))))) (q (q (q (q (w 0x1fb25dbc4f5094d 0x2c3a5dcc40d081e 0x14944b04bbb96ce 0x120428849618ae2) (w 0x12040cc8512977b 0x27ee2b889fa977f 0x2ce25e0c23d0ac9 0x2f0e200840305f2)) (q (w 0xd225e2c37d0c59 0x2f2611f8bc787a6 0x9ba5e5c3c10691 0x189a137cb7f00ae) (w 0x161c2b44b7f8b86 0x2f3e0668006979b 0x2f325e8c5cb056d 0x2e942a54bd38486))) (q (q (w 0x11162c9841b088a 0x2a522a5c385100d 0x14da403c36902de 0x123254ac5250ae2) (w 0x7fc29c4ba588ce 0xe6c36f440f881e 0x78c17787f48dbf 0x29825eac0b90162)) (q (w 0x2986190831f0172 0x189a5ebc0df1545 0x2c48a4bd98b8e 0x2f7604a805897b7) (w 0xcc25efcb4d01d5 0x43210ac0c5042a 0x76c1264be182f6 0xe740cc867097c7)))) (q (q (q (w 0x1a5f2c3eb07e2 0x1d3a5f3c15100da 0x19644274a3b9476 0x213e5c987b28cb3) (w 0x1d3a457c079115d 0x19341204b9391be 0x27de18b89f68483 0x2e8a5f4c30b150d)) (q (w 0x8642224ba38b26 0x2b461c28ad0888b 0x17462e8844f0bad 0x4222ebc03912e5) (w 0x16ac1b44beb809a 0x2fbe1bc836297db 0x24a25f8c2031325 0x1a840ce4bf391fe))) (q (q (w 0x7cc0f1866c833b 0x2e860608ba08d43 0xd240ee82d707c1 0x2bec5dd4bf5976a) (w 0x20fa57dc327063e 0x241430d85b9099a 0x187a5fbc60516ce 0x2fee2dc8bf989a6)) (q (w 0x26a25fec21b000d 0x102420182d1012e 0x6cc03281509353 0x30062d5836097ff) (w 0xd82601c27f0559 0x1b9a144c3c30512 0xdc07c4c0580ee 0x18d20cac195006f)))))) (q (q (q (q (q (w 0xada603c6390596 0x83419942b780da 0xc7c14a8618841b 0x136a604c30b06b2) (w 0x4ec3a04c0b898e 0xf0e1e18364981b 0x8da607c3c706c1 0x23aa608c6690d4e)) (q (w 0xbbc50e8c138172 0xfc41f68327063e 0x305e1d8833c982b 0x18a24b9c03b12e5) (w 0x1e9a60cc62708e6 0xf8a60dc7bd0afe 0x15cc3e24c1d85ee 0x307260fc7390f7a))) (q (q (w 0x235c3b94c1d85a2 0x308e2e684509843 0x263a4b4c20912d1 0x309e39d8c2589ea) (w 0x284159846b0915 0xde41fc83c500d2 0x8c435286f687f3 0x1f143d387791562)) (q (w 0x1cac59686f29853 0x75c2b48c290e52 0xfe432f88d913c2 0x16c1cc89690502) (w 0xfe62fe842b000a 0xfe4471c37911c5 0x1ecc3fd870287f3 0xe641fc83c10f32)))) (q (q (q (w 0x30a60b8807e87f3 0x278402b888f06ce 0x141bc83f90406 0x2dac61443f98502) (w 0xde410189e106ce 0xaac2d7488f8502 0x1aec1f18b6b05be 0xf1446c836702e2)) (q (w 0xde4037806908a2 0x10ac2b542ab8502 0xf8a4f0c5a907c7 0xf8e46c81c7838e) (w 0x1de406f803d01f1 0x5ec39c87030f4e 0x11ac05081c707ae 0x16644f0845107c6))) (q (q (w 0xacc156854103ae 0xde41fc888f00b6 0x16e1558281000a 0xd9a1f1c5c51845) (w 0x1de21fcc28106f2 0x223e3b28541965a 0x1de24f0c39907d5 0xb844f04c238612)) (q (w 0x16c17b879900b6 0x173436b405b8502 0x16c4e346d78416 0x236460e405b86f2) (w 0xde44ca89d905fa 0x44a4f0c2ab0502 0x21e4168807f012e 0x16643004c1d82e2))))) (q (q (q (q (w 0x30ae25c81c71853 0x2634265861f0f99 0xf8c0eb8c2b11b2 0x307415982ad0b62) (w 0xd9c155817113c2 0x16c06184b906c2 0x16e471828106f2 0x71a4f0c4b11851)) (q (w 0xa0415982ad03ae 0x146c04f807e983b 0x141460e887905a2 0xa041b0836702e2) (w 0x12c432785fe983b 0x82c1f182b49857 0x30ac60e89e0985b 0xd841558c2d09c6))) (q (q (w 0xde4140805b0962 0xbf45b5807e80b7 0x16c101c203132a 0xd841b382ab02e2) (w 0x54202dc28106f2 0x10bc221849b092e 0x25c04f88910b12 0x2dac43c809f80fe)) (q (w 0xaac1b38171055a 0x16c25a828106c2 0xb4404f449b86f2 0x1de204fc4b510f2) (w 0x26563e282d19642 0x1f143b28a1b0f79 0x138c28d49e18e72 0x30b44b489e09643)))) (q (q (q (w 0x27c15985b11172 0xd84155836702e2 0x2786140837900b6 0x162455c863d0ac9) (w 0x5c404f82b313c2 0xaac24d81d706ce 0x16c140837906c2 0x181429b87c280b7)) (q (w 0x1f1204fc6170bde 0x126e60f87bd1212 0x1e6231ec4e908f1 0xb8417b890987d6) (w 0xe6424d85b10566 0xaac1bc8281185a 0x1ce44df87648937 0xa04616849b137f))) (q (q (w 0x80c4b482ab06f2 0xaac1bc83f902e2 0xab42d88ada8407 0x80c4e343f98566) (w 0x8f45f8420386f2 0xde415589c6847b 0x126e1bc89c68557 0x1ef42be81f504b1)) (q (w 0x27841f5879a93c3 0xab417082f70eca 0xa04616822703ae 0x1ce402d896906f2) (w 0xe64101823d0556 0x277422849e18936 0xbdc1cc890895b7 0x2426140849b05c2))))))) (q (q (q (q (q (q (w 0x221c05584cb02a1 0xf143bf81b3013e 0x1de23bfcc0f0782 0x1dfc3778799161a) (w 0x1d944e583990f9e 0x149c22e86c68eff 0x29a41fc8aeb098a 0x181404f898f0c6e)) (q (w 0x1d943de877f0c5e 0x1f2c4e583990a9a 0x7740ef82b30b62 0x242402d849b13c2) (w 0x80c11e873912d2 0xde414082ab185a 0x2b7a02dc8e30f9a 0x12fc28d409f920e))) (q (q (w 0xaae12383488407 0x3d21fcc399138d 0x272c3e5449b82c2 0x2f2403f477f8e72) (w 0x224421548e3976a 0x20b6103882c920f 0xdbc55a83c51785 0x272e16f85ec9213)) (q (w 0x1fc2463c655118d 0x135c30f49e18156 0xfa60c483e894d3 0x20fa55ac18907e1) (w 0x28c1a04aeb85da 0x2d165a286c896d7 0x24125f8c1f504b5 0x89c2b54c1d8b62)))) (q (q (q (w 0x2e6e0678b9a985b 0x305a617c3710c4d 0x84415b4c178622 0xd0e1188342856f) (w 0x2ada405c0cf1015 0x8744bf4c3185d2 0x30d601a825e9867 0x30de01a88eb0ce1)) (q (w 0x2b2e50e82ed1595 0x106020867b0ce1 0x97261cc377065d 0xe9c3fd4c3b845e) (w 0x30fe262861a987b 0x2b1a125c1db0495 0x3041954ac7871e 0x31060eb883c8657))) (q (q (w 0x20a2621c5891419 0x132c4cb4c458192 0x31261c78838988f 0xc9a11bcb47046d) (w 0x49c0904b479826 0x312e0d783fe9827 0x187a626c0e10cd1 0x72c3fa4c4f89b2)) (q (w 0x2bc05b867298a3 0x31560d789d498a7 0x18b262bc39b07d5 0x19542ff4c5986f6) (w 0x20da62ec4bf18b7 0xe841f64c5f8b16 0x318e274845098c3 0x115c2884c658e46))))) (q (q (q (q (w 0x13ac38f4c678a1e 0x1df4275871098d3 0x28ee51d87cc98d7 0x152636c41b000d) (w 0x2bc3394c6f812a 0x31ce00f842298e3 0x249a00dc01b0945 0x102c251492796f2)) (q (w 0xa143864c758a76 0x114263bc4eb0fde 0x107c2514c799382 0xfb263ec0cd18f7) (w 0x10742284c7f9692 0x320e1f185449903 0x32164d189b70e4d 0x1eca643c1c9000d))) (q (q (w 0xafc57b464f8c9e 0x322e0b080f89913 0x1e9a646caa70f65 0xe445164c8f8b02) (w 0x324e0ef85489923 0x20f264ac4190945 0x13a463e4c97848e 0x16c4e18451000e)) (q (w 0x326620c800698fb 0x189264dc64d117d 0x1e8a64ec4e70b92 0x1faa64fc5810afa) (w 0x712650cc9d142e 0x52c0a781690122 0x32960ef87f29947 0x10d2653c3d706a1)))) (q (q (q (w 0x15ec3d34ca988ba 0x170c2a44cab8f7a 0x32be2f1856a995b 0x15962b5858d0ac9) (w 0x11442e784ed0c59 0x263435d458d9382 0x1e2c5208750931b 0x2922658c37d0722)) (q (w 0x25ec12b4a498b3e 0x6b4089497b87d6 0x32d6027807e9967 0x32ca1f3c18507cd) (w 0x10c0894cb3809e 0x70e03d81c2996f 0x19610c80650059 0x26aa456c23b1159))) (q (q (w 0xf8c2a44cb9933a 0x2c762758b1c9977 0x245265ec37b0c4d 0x6b403f4cbf814a) (w 0x293e05f8a4e9983 0x21fa661c39907d9 0x87c2a4487f8372 0x31c0894cc58842)) (q (w 0x33262e28548998f 0x10c665c1ad0215 0x13ac5674ccd817e 0xf9e05283e6959f) (w 0x240e21b8903007d 0x232a667c1ad10ed 0xd447548cb8492 0x29d42f9831e99a3)))))) (q (q (q (q (q (w 0x11322bfc1ed0afe 0x198441c4cd389a6 0x33560c8895a9073 0xc7a66bc3a11489) (w 0xeac0cc867111d6 0xba453383eb07e2 0x1b1c31a4cd983da 0x12e43e54635980e)) (q (w 0x33764d3834c99b7 0x1a66fc07900b1 0x338606280fd170a 0xcc41f0801d19bd) (w 0x1e2a66fc0c11742 0x33961bb8ce3942a 0x189a346c98b0d19 0x33643a1498b8cc2))) (q (q (w 0x1d54495878e99cf 0x6140cc8c3699d3 0x7b44ad880312f6 0x30de1bc875305d2) (w 0x336c675c5f71071 0x33be50a872c99db 0x30d2678ca150e85 0x7b43c18ce70b02)) (q (w 0x33a4678892b05d2 0x339c677873c99cf 0x1d64520873e99d3 0xdf4674876b0e52) (w 0x33b666d8ced0722 0x134c679c59f0c69 0x13d467aca79099a 0x33de3028997120a)))) (q (q (q (w 0x30c4c64cf98ea6 0x17453288c8931b 0x5ec0c2819902a2 0x7b440183f1061a) (w 0x12444c68cf905d2 0xd4c2a68a670186 0x66416383be80bb 0x256c1f58259030a)) (q (w 0x26343aa82e903da 0x1743d685810922 0x17666d8353066a 0x17439e8cf70e75) (w 0x1da202ecced0a9a 0x153402e876b19ee 0x28543c6405d99da 0xe845848c609193))) (q (q (w 0x26cc6798bb294cb 0x241426684d314ca 0x1f3c4648605132e 0x13d44d34b098a9a) (w 0x299c3d58c3719e7 0x1334269883e986f 0x30dc4cb8b3319ef 0xba41f881850332)) (q (w 0xde42a68a6719f2 0x13342698634986f 0x18144cb8b3309ea 0x30dc39d872719f3) (w 0x1b2261bc3790a9a 0x97c26684d319a2 0x2ccc17481ed1006 0x1f543aa85811332))))) (q (q (q (q (w 0xde461b873d0f5a 0x664603883e986f 0x134c28485b7030a 0x265c30c895b099a) (w 0x1ca43b4873f0c0a 0x1741bc8c370ed6 0x17666d8ced1612 0x132c584c6610c51)) (q (w 0x33461748258986f 0x17dc676c4911611 0x28543894cfb99b6 0x25241cf8bd499fb) (w 0x160461a891497ab 0xc3418781910e2e 0x7b440183f1064e 0xc7a67fc74f05d2))) (q (q (w 0x33fc39c4b47968e 0x1e2a67fc0ed06f6 0x340667e819118c2 0x1fe45228a3317a9) (w 0x1cf4392878f0fe6 0x17466d8cff1a02 0xe843ac4bd599f6 0xba439f83ed06f6)) (q (w 0x1ca438781911292 0x17467d8bd50ed6 0x134c2cf86c697ab 0x241453c8cfb899a) (w 0x33fe3918605132e 0x33fc681cb7b0f99 0x1c2a67fc54d14ce 0x33fc682c73b16f6)))) (q (q (q (w 0xb9c4c183be99ff 0x25241f68165177e 0x1f540c8880509ae 0x33fc39e87ad0e4a) (w 0x1da45bd870e977f 0x2f545df4cff8ed6 0xc8202ec33500ba 0x2a656f80e50152)) (q (w 0x2532072c3ab1521 0x2536633851105de 0x28b202ec4b700b9 0xdf46754bbf86f6) (w 0x2cfe1878b3e97ab 0x19c2675c6a1168d 0x2872683c17f031a 0x341c1f883ed05de))) (q (q (w 0x1c6459f8ceb1a13 0x17602e87b29a17 0x22401d8c2d04b9 0x333e0808cce985b) (w 0xc7c25480a30d41 0x66c2f886a30642 0x152203ac075180e 0x102c5d987951476)) (q (w 0x17640ef81f503da 0x1204616825f0876 0x26ea0cdc0890076 0x554254407580ea) (w 0x160427a819b00ea 0x18145ea879c80eb 0x183c26e419b8f3e 0x1a143438c070c0a))))))))) (q (q (q (q (q (q (q (q (w 0x1a1605486910d2a 0x5843c0819b11ad 0x12042548685076a 0x1d42878c670a22) (w 0x12dc215879109ea 0x1d6c19a80ed024e 0x1743c9879f0e5e 0x1a4456f407599b6)) (q (w 0x17c41908a610952 0x63c5de419b967e 0x66c6038670876b 0x12a20cdcb3f19d6) (w 0x1b2430688d702c2 0x66c0c08b6318ce 0x12dc3c884f5076a 0x1d438a8b3f19d6))) (q (q (w 0x1d6c3cf872f0f26 0x17619a80ed00ba 0x77c18f85f111ad 0xe641f582e104d2) (w 0x90c1a683490206 0x1a460098cbe80eb 0x1f3a351c0bf000d 0x1ecc02e876500ea)) (q (w 0x29861218cdc80eb 0x1d43cf879309ea 0x13cc363405d80ba 0xae4599863708c6) (w 0x1814482898f132e 0xe2c46483e119e2 0x15341cc89571742 0x1741a48bb5158e)))) (q (q (q (w 0xe2c4f8875480eb 0xe6403a873d12ae 0x1e1203ac05d0692 0x2e8452c82b99482) (w 0x1ee4399812712ae 0x1d602e807515bf 0x33c444d8a150f0d 0x1c1108bd59192)) (q (w 0x255c1988ba10716 0x91c02e8ac70182 0x33443aa4c2d80ea 0x1604198838b03be) (w 0x1cf425b87ad12ae 0x336c02e80c1185a 0x17456f8075044e 0xd241cc8c2480eb))) (q (q (w 0x88444d879495bf 0xcc41c58745000e 0x1e7456f824712ae 0x2b1c03a879f0f26) (w 0xcba03ac05d0182 0x1c32060c3771552 0xfac1f682e90322 0x33f2554c3730443)) (q (w 0x2e141cc80c1148a 0x256c6774adf8696 0x30b66788cfd0322 0x3f4197838d06ee) (w 0x2ff41c94adf95be 0x32419783311552 0x1741a58399170a 0x2b7c1a58399184e))))) (q (q (q (q (w 0x1d4a613c05d00ea 0x20fa65fc72319aa 0x134c266870d1666 0x20465f899709ae) (w 0xe641a4824900fe 0x2aa41b980e514ce 0x33f45bd88c89553 0x3f4682832f1552)) (q (w 0x17456f8c2701ce 0x330c1a54aa980ea 0xe344ad875495bf 0x64456f80fd065e) (w 0x181c5564c278e4a 0x144c27b82ef05ce 0x20141f8861b0c3e 0x1f6461387d509ae))) (q (q (w 0x2aa439e87250322 0x1d22554c07500ba 0xcbc1c683770572 0x5fc0c6868a8573) (w 0x2c44599895b0d9e 0x2ab409d8748955b 0x186c53384630662 0xae43db86050c32)) (q (w 0x1c643dc805d19c2 0x2aa603a8aa90e66 0xe640608a0b0f01 0x13d44d3834b170a) (w 0x2aa43c9879f00ba 0x6040c783ba8183 0x13d46128805180e 0x3043ce86051306)))) (q (q (q (w 0x1e7c03a8715066a 0xcc203acaa90f26 0x1f74121834d01fa 0x93202ec05d00ea) (w 0x1d61a8836105aa 0x3061a881db06c1 0x319c28882ef1431 0xb541b040fd87de)) (q (w 0x1a1a0c0c3d3068e 0x18ec1f685dd0332 0x1a543498acb01ca 0x1b1a0edc0e50152) (w 0x319c07e82e7084e 0xdf458440fd87de 0x1d62505c4eb0bbb 0x2aa66788ce71482))) (q (q (w 0x13ac565c3911611 0x17dc5058aa8984f 0x76c2564aa9896e 0x1cc4393842709ea) (w 0x309c55487370e52 0x17419a80ed096e 0xed40cd4aa98bee 0x13d43868747197f)) (q (w 0xc341878bda99a3 0x25245edc32704be 0x334417481ed1006 0x1cfc66a870e99a3) (w 0x334611083ab19a2 0x337638e84270e2d 0x183430780fd0322 0x13d446b8bb70c76)))))) (q (q (q (q (q (w 0x1c7459a871699c3 0xbbc0cd4ce789ea 0xeac0768ce71292 0x1b3a673c4f519c2) (w 0x176c278868b18ce 0x2dc421383b50322 0x339c3b1875d0e1e 0x13d467083ab0752)) (q (w 0x17419a84b7133e 0x176c5314ce79552 0x3941f687d918ce 0x267c39883b516e2) (w 0x1c2c0c884f5096e 0x1745548ce70e6e 0x1d6060807494c7 0x6140cc822f077d))) (q (q (w 0x27c40f6895b04b2 0x3062bb82e91256 0x3043aa85f7184d 0xcd439e805d0f92) (w 0x2ca2060ca630ed6 0x19c43d684f702c2 0xfb417782e7096e 0x64459f8ceb07e2)) (q (w 0x1cf43e480c10e4a 0x30602e8a630ed6 0x6741d0808907d5 0xc2c6308a3302a6) (w 0x20c0ce4a638c22 0x299c1d5825f1553 0xba44f881ed12b6 0x339c613874899cf)))) (q (q (q (w 0x15dc2fb80ed024e 0x1ee43af87330f62 0x33ac5338d0899fb 0x33f438c8d09967e) (w 0x3043af87b90e66 0x282c67740c180ba 0x12dc4cf8cd099fb 0x6840a34cd181da)) (q (w 0x12dc59a87909a1b 0x34463cb84f51a1f 0x3043c9879f00ba 0x2ccc582895a8183) (w 0x13d40ed84a8960b 0x13d459a41db8ea6 0x134c58287471a27 0x299c0ed8997099a))) (q (q (w 0x30d466c41db81ca 0x1e943a682e903da 0x344c3d541db83b6 0x3366043825e986b) (w 0x113441f81f505de 0x263268acbb30bb6 0x34544d98d1786f2 0x132c2698a65099a)) (q (w 0x24144cb8a6701ca 0x2eca68cc291186a 0x24144cb8a6719f6 0x76c68c87c709ea) (w 0x3b419a805d096e 0x17406084b7133e 0xfac165855c83b7 0x1a5434382e7045e))))) (q (q (q (q (w 0x12ac4b984f70152 0x12dc3d68427094e 0x3b40ed87c90aee 0x2a20edc05d066a) (w 0x12b4117cb0f0d26 0x13d453c84270bb6 0x39430284b70e62 0x76c39e87370e76)) (q (w 0x30402e833501da 0x12dc59a875c83b7 0x76c3b5876309ea 0x32fc3d541db80ba) (w 0x1c7265fc4f50e46 0x241426984cd1a2a 0x39465f8b7b132e 0x334414884f514ce))) (q (q (w 0x341425b899f01da 0x2cfc6758c7e997f 0x1c940c884d71292 0x33fc65f873d0faa) (w 0x30402e833503b6 0xfb4177819c83b7 0x345c3a44c7f87d6 0x49c5318ce70f0a)) (q (w 0x1ccc3d8857701da 0x342c3dc89970996 0x1ccc3db86051752 0x76c3af87b90f62) (w 0x1e4a060c0c100ba 0x3043cf81db9a22 0xa142d740c180ba 0x2f8e16a8be2997f)))) (q (q (q (w 0x33ee1b08cd18692 0x336a67fc4b90e41 0xba467840c18182 0x33941974cdb9292) (w 0x14241f64ce58192 0x20fa688c98f1a17 0x16fc68bc4cd12e6 0x265c30c84271666)) (q (w 0x1e243c18cf10c0a 0x28541ba838b0f1a 0x176c2698d169a33 0x1c5c5d98997084e) (w 0x345e27a87230e3a 0x20143a983731191 0x346468b819112b6 0x12dc064899f065e))) (q (q (w 0x345e27a8a6701ca 0x201268cc37519c5 0x346467f8d1b8322 0x345c3e880c9065e) (w 0x30402e8ce509ea 0xdd46824ce58972 0xcbc50a872d06ee 0x339406080c919ff)) (q (w 0x76e02e81db0f66 0xe343928cd50ea9 0x2c2c4ad4ce5958e 0x1e3c3aa860b094e) (w 0xcbc3dc8ba10716 0x12dc3d684270192 0xfb41738ad89617 0x6444c18949100a))))))) (q (q (q (q (q (q (w 0x33943ea8b0b0e4a 0xcbc3d6842712e6 0x1f4c2bb84b70192 0x1e7c3dc80c1066a) (w 0x1740ed87c90e7a 0xe8431c40c18972 0xd1a0edc7890c22 0x684660473d916a)) (q (w 0x1340d681088f13 0x2c2e2138436916b 0x1e0a43ac04710e9 0x4240bd8c611a26) (w 0x1d6243ac0c310ea 0x282c43a4cc1942a 0xf5443e48758182 0x2334023804d00fe))) (q (q (w 0x339440d810899cb 0x339605484a89037 0x1d7240dc8ed1035 0x23fc1904d059a26) (w 0x345c1cc887c9a2f 0x341440d80ab018e 0x345e1d0878a90fb 0x30443a887d1a01)) (q (w 0x1c740c88ade90eb 0x17443a81db1416 0x31841f383ea90eb 0xc2c1d0861106ae) (w 0x13d443a43e78026 0x2b2447d883e90eb 0x21d243ec3a9011a 0x1fa43accf3096e)))) (q (q (q (w 0x22d4466834b07aa 0x176c33a48cd8186 0x2ecc0548463099a 0x23240728905132e) (w 0x76e25481db1982 0x176c2138b0f0f55 0xc842f88a79094e 0x2a4349881b0156)) (q (w 0xcd40768d0501ca 0x1f1c5bd871c8153 0x76c46684a90152 0x17427a833501da) (w 0x12dc67988750182 0x76e27a84ac8153 0x343c3cb4675884e 0x2a627a80a900ba))) (q (q (w 0x2a4349c89f0181 0xd540e686908153 0xc2c3f983570ff2 0x23343c286110742) (w 0x8ca348c0ed024e 0x156c40dc6690d4e 0x17c42f9830d1752 0x2cfc193831f0172)) (q (w 0x18cc571834690eb 0xb046284ae38732 0x115400b89710ab6 0x4240178439086e) (w 0xfb41f5817b031a 0x13ec27e887515c6 0x1a4438c8b3f094e 0xcd43d08575084e))))) (q (q (q (q (w 0x1a4625b87b504a2 0x21d411d8ac507d5 0x129c38c800715c6 0x15d421380c3018e) (w 0x1ed412883350f42 0x1ec425b8691020e 0x1a4655787a0820f 0x19620d80650889)) (q (w 0xfac04482e50339 0x12dc348419d87da 0x3043af810701aa 0x2a43c9805d0f62) (w 0x70c1f040a98d26 0x12e4054410782d6 0x684661873c8153 0x70e45a810902f6))) (q (q (w 0x245420dc1cb0ab5 0x28c255444592e2 0x115400b84450d23 0x10dc21c87f30ff2) (w 0x70c466802f0f1e 0x70e21380ed024e 0x12ac05c84f7013d 0x17cc2968321094e)) (q (w 0xe641a382270ab6 0x1c940c88b3f07da 0x15d419a80ed0386 0x261204fc42709e2) (w 0x12dc3d681c3884e 0x330c43d44378f92 0x31c39280070322 0x1eb421b809f0186)))) (q (q (q (w 0x17406087c9096e 0x2a43cf87b90fa6 0x1a2437085e0813f 0xb2420685b5086f) (w 0x25842ab853913a6 0x1d543e1852509e2 0xcc40ef820f042e 0x1eb42ba84270192)) (q (w 0x1dac25b87d30f72 0x17406087c9013e 0x332a02ec4b90152 0xf541e9807f196a) (w 0x2a61778670813f 0x25ec060c17b0dc9 0x111617481ed12b6 0x13d423184cd1a29))) (q (q (w 0x1d4c30289970c32 0x1a260728a670aee 0x7b44ad80c104bd 0x3062bb868905d2) (w 0x265a04fc09f1869 0x27e1cc809f1a22 0xde40938c651319 0x1a24623898c8d13)) (q (w 0x30404f89c306f2 0xbbc1f8409f80ba 0x13d40c883ab0336 0x42a060c70d0442) (w 0x183430780fd02f6 0x235c5db863b196a 0x15341cc83d519c2 0x644391419b89ea)))))) (q (q (q (q (q (w 0x33aa344c98f07da 0x305450e81f31686 0x6441f683f105de 0x7b45ed88028d27) (w 0x1a8450e46e185d2 0xc84187894905de 0x1b960c883ed064e 0x31c46b83f9000d)) (q (w 0x17c40f680c106f6 0xcd40768321064e 0x14421fcc0c30156 0x20fc0cc83f1011a) (w 0x2ea45d980e50bb6 0x13d44cb84d3099a 0x1d5639d873d8c0a 0x144463387d910f9))) (q (q (w 0x13d41f880e507da 0x1e7e385878f8322 0x33c23dcc73d0ed1 0x1c7a3e4c4eb1596) (w 0x1b843e447d38f1e 0x15dc3e980ed024e 0x1cf446447d999de 0x60404a807e90eb)) (q (w 0xcb20c0c10f021a 0x66c1a5487b86ee 0x12a41bd88e501aa 0xcd407686e10182) (w 0x3063c7857709ea 0x344c0c8894d1291 0x299c07280c10e1e 0x30e402e8a0b09ea)))) (q (q (q (w 0x304505879e8183 0x13d44d3809e8183 0x1cf4391409f8f72 0x1b863dc86930337) (w 0x256c3a9409f813e 0x13d40cd8191100a 0x27c1978ba106e6 0x27e3e580c10eaa)) (q (w 0x306292857314e9 0x271a0cdc3f90e1d 0x1c39f839906f6 0x644372895b07da) (w 0x32406180c70336 0x30c3cf809f0156 0x1b843aa419b813e 0x27c06180c90336))) (q (q (w 0x66e3ec8cc0813f 0x2b1c197838d1859 0x27c43a809f0336 0x33bc3728cc08337) (w 0x2ac06480c30e3e 0x27e3e5809f0336 0x1e620cdc2eb19b1 0x135c4c8409f813e)) (q (w 0x1b8659f8cea87f3 0x6b40898043000d 0x339c3a4805b0d76 0x15dc0768d090e32) (w 0x1d241b9832e8087 0x18644cb8463155a 0x18145d48ba10e32 0x10c3af8c390f6e))))) (q (q (q (q (w 0x342453140438e66 0x18e427e8c7e8dcb 0x3b41d086111752 0x265c26c883e8e7b) (w 0x13f42ed87b705de 0x18dc15c83eb09f6 0x1d7c39e8ba90c72 0x1e1430883a10dca)) (q (w 0x10e39980ed0086 0x339c351805b0e91 0x15dc0768d090e32 0x1a8e064875e8573) (w 0x1ed402187330572 0xae602e809f0f26 0xae43c286e50d45 0x1ccc3c987b50086))) (q (q (w 0x10e02e80ed013e 0x27e26684631609 0x333403f811f1a19 0x16c1bc800700da) (w 0x12a215cc8cb0ea6 0x394117c59f045e 0x1a8e30289051766 0x1b9627a87630f8e)) (q (w 0x1814482822f1765 0x1112117c4f50ea6 0x3941178445934e 0x8be27a833501da) (w 0xa444c68c470571 0x13d411789a706f2 0x8be07683350dca 0x27e482809f132d)))) (q (q (q (w 0x263215cc7690e7e 0xae41bc89c318c6 0x309460383990756 0x282c11787690c0a) (w 0x8be27a804300ba 0xdec1b38c7711c1 0x1c3f78c7a8573 0xf544e389c118f2)) (q (w 0x1c341bd82b90242 0x1b9435187228dcb 0x13d4117870f088a 0x8be02e833501da) (w 0x1a4e3498b7b0ed1 0x256c39f837b11c1 0x13d428784cb1a12 0x8be11781910d26))) (q (q (w 0xdcc391809f0e19 0x394533832f1742 0xdcc3a9409f9872 0x13d4402895b065e) (w 0x8bc61c809f0322 0x1fe41f387f2813f 0xf9e3878713045f 0x1f2449589b30889)) (q (w 0x111604f8cc100ba 0x26cc58086850951 0x3944cb84d314ca 0xf9c66084451192) (w 0xf9e04f833501da 0xbbc3ac86e10ce1 0xfc40728a670742 0x27c1f38191148a)))))))) (q (q (q (q (q (q (q (w 0x1c7c1c68cda87cf 0x2f52222cac7065e 0xcc41c5802b14ae 0x265c26589570946) (w 0x2dec38f46a39192 0xf9c22288c90d46 0x339204fc09f00ba 0x2341d486870d2a)) (q (w 0x144407283ed07e2 0x3b4505870b0322 0x1ca467784f5066a 0x33d44cb43e7813e) (w 0xf9c39d8605120a 0xf9e04f804309ea 0xf9a222c42114ad 0x1c7204fc09f19fe))) (q (q (w 0xae21f3c7631a12 0xf5411089f10242 0x30c00382ab0732 0x30c1f38d09018e) (w 0x64466182aa8443 0x88438782b9800e 0x10c06180c707ce 0x342438f4221813e)) (q (w 0x88404f8cc10186 0xe6468586888443 0xf9c00389970556 0x1a4c06180c70e46) (w 0x32404f80430442 0xae43854221813e 0x1cdc04f80c3018e 0x1e72021c2210086)))) (q (q (q (w 0x10c3cc409f96f6 0x14fc31640438f66 0x8861be84eb163a 0x1e9c155cd130f89) (w 0x33ec1e9807e8573 0x30c1be88f51966 0xdec4ad874e87ab 0x6441f6839919f6)) (q (w 0x338c15c83d50e3e 0xd1460084508573 0x18b40c0846f038e 0x30c2758b1d11ea) (w 0x4820c0c8370b12 0x6020e3c36301ce 0xdec0e3418186fa 0x33541cc874f0696))) (q (q (w 0x60438f819107da 0x606021805d0572 0x338a0e3c8df159d 0x1fdc32f87390302) (w 0x2e5c2ff41818086 0x604021805d0c2a 0x60432f87f68303 0x207419640438086)) (q (w 0x44c21f80588303 0xd241f0810700f6 0xac00381d7176a 0x188c61c83310946) (w 0x41e56386010192 0xae61a4822712c1 0x3202021c0430f65 0x13ac58e86250b86))))) (q (q (q (q (w 0x1e8a1eac05d0cc2 0xf561ea87bb1a26 0x1c05f842f00c9 0x1960298593115a) (w 0x23d403f80c31965 0x8bc3c38bc906fa 0x1741ea80650ec2 0x291466e40658086)) (q (w 0x3541a58399176e 0x111a1eac4f50952 0x14c2c988ad18da 0x1eec3c7871a87c3) (w 0x1941ea842f07c2 0x1e2a032c04300ba 0xf561ea8a151416 0x2c741f0c40b0a79))) (q (q (w 0x8942d7856d0b62 0x21e416b82df03be 0x2f244d5845117ea 0x105403f8007047e) (w 0x32cc5a681130832 0x1740618b1d184e 0xf5402980650a5e 0x326422140658086)) (q (w 0x14441cc847b126e 0x1c7427a819107da 0x89621780530fa6 0xb5e4398aab021d) (w 0x10c1ea80650449 0x164c223406580ba 0xb7e0298225882e 0xf5627a8a610085)))) (q (q (q (w 0xf9e2c38b791141 0x1963cc83d500c9 0x30c08688b510ed 0x10c02e8cf307ab) (w 0x269c4768688882b 0x1e64032841509ea 0x238c5fa40658f66 0x20dc1328267000e)) (q (w 0x2aaa20ac04d008e 0x19d43d3462390e6 0x22e416b80d50f8a 0x1054021806500ba) (w 0x2dcc3d9804300ca 0x17602e804300ca 0x24dc5fa835b03b9 0x227c02e40658476))) (q (q (w 0x87c52740438086 0xb5e0fd832680bb 0x186a021c0430f9d 0x24521adcb3319ee) (w 0x2cf220ac0130396 0xe843b6467583f6 0x18c42ac4689874e 0x8b436346938bea)) (q (w 0x17bc56985388d2b 0x18344fa46a38c72 0x1292372cb6f0c76 0x15dc5f983430fbe) (w 0x75c53944a58462 0x2dba2b4c5690ac6 0x32144b747138c0a 0x9601284228e7b)))))) (q (q (q (q (q (w 0x33023aac38f1071 0xdf41c88cb119d2 0x12e425b84eb1612 0x1e1e1c789568ec3) (w 0x12e43c3876119f9 0x12a407286848ec3 0x2c04342c99709a6 0x3b43ab877d09ea)) (q (w 0x1b940cc80fc8f1f 0x129c31d822d845a 0x183c2528b1f0fb6 0xe9c27a8b6f0c1a) (w 0x1e7c61287d08f3f 0x1da23cfc3a70972 0x1e3c27a879f0e26 0x1e7e02d8bfc8f1f))) (q (q (w 0x20743ba889b0e82 0x28543b68375101a 0x8b419e47b98efa 0x23fc31d860d0c1e) (w 0x8b63ed88d7176e 0x1eee27a83a7094a 0x1e7e061879f12fd 0x1e3c3dc87bb0f95)) (q (w 0x1c4a3c7c4b9024e 0x1cac39d871389ea 0x10c3b0878f0f73 0x2c343af47618f32) (w 0x10c3b983a70f0e 0x1e3e3b087930e66 0x1e7c3c289e918fd 0x2c3427e87490ebe)))) (q (q (q (w 0x1e3c3db898f13e2 0x1dcc3998793074e 0x10c07681270ec2 0xcf423e869489fb) (w 0x18ec286860d0c1e 0x18e631c8bf311fe 0x1a56177818d07dd 0xe9c27a8a810459)) (q (w 0x8b6388870b0e2e 0x132c3be83771611 0x342428788050eae 0x64427a8a150eda) (w 0x129c07e863a8ec3 0xe9c5b7860d0c1e 0x8b43b0819109ea 0x10c25c84b709fa))) (q (q (w 0x319c15e8ac88ec3 0xcf43ed83ef076a 0xe9c0c88b6f0be2 0x1cac1f7c73109ea) (w 0x13f4021822d0ec2 0x1354564422d896e 0x18e4071833d0592 0x12a446b88ff0c76)) (q (w 0x33b231cc4f5076a 0x1b843ad809f06ee 0xee41db87810ce2 0x13d41da86390762) (w 0x1dbc39787150f22 0x12e427e8043045a 0xb24372422d896e 0x23fc31d80e3067a))))) (q (q (q (q (w 0x1dcc1d384a50952 0x18e62e3898a876b 0xe3431c87ef1611 0x1d7c1d389f10e92) (w 0x292231cc7931a12 0x18dc4cb83eb08c6 0x18e43db8605120a 0x129434a83b509f6)) (q (w 0x1e4c38c87b5074e 0x12e411687730e66 0x22ca116c04309fa 0x8c44e743b58412) (w 0x13ee1d38b0c894b 0x177227ec1710241 0x34243b6871118d6 0x10c27d8615045e))) (q (q (w 0x16141f7870a8bbb 0x291438542218442 0x159c110873d184e 0x10942aa85d90e6e) (w 0x2c7c253863b044e 0x1cac1d384f519de 0x886021822d0bba 0x2c0468484f50d09)) (q (w 0x1ee427d80ed0efa 0x31aa110c0430442 0x30cc584874119aa 0x31aa1f7c3770c2a) (w 0x102c07e84a30322 0x2edc351860d0c1e 0x15f427a863b1842 0x1c445ba8b1c81fb)))) (q (q (q (w 0x143a2eec36103b2 0xe642ee8191186e 0xccc1f7877501fa 0x185450a876d06ee) (w 0x32402184f50ef6 0x8b4021872b0eae 0xfbe3dd80fd8442 0x1b1c374847f0d15)) (q (w 0x2914390447f8bbe 0x8841f787670eaa 0x11fa1f7c0fd074e 0x18ec28882c90aaa) (w 0x183c19e87db094e 0xe9c5b785f10c1a 0x1d54385819109ea 0x88407e83ef0e52))) (q (q (w 0x1a241ba884281fb 0x1dd444d8c0c87df 0x1a241ba833307de 0x3244c08711184a) (w 0x1eec3be87570c0a 0x1dec38987d087df 0x88407e87b907de 0x163c42940fd8086)) (q (w 0x10e02187788443 0xd9e1b084fd06cd 0xfbe3f788dd0c59 0x30e227dc4fb0085) (w 0x13ec67187650192 0x167464044fb8e72 0x17761d3877889fb 0x25f231cc65f1089))))))) (q (q (q (q (q (q (w 0x1e6411680fd09f6 0x79c18f40fd8f66 0xddc413422d91d6 0xbd617a8c0289f7) (w 0x46a342c21104d9 0xa5c031411b814a 0x4dc09c80b908b6 0x1a0434e867d023a)) (q (w 0x2d240468b470d0e 0x28c20a41378a26 0x2c7c5468a4512de 0x3b41d383090642) (w 0x227c3b240438086 0x10e07e8043052f 0x24b415782fd00e1 0x1c62e3837b050a))) (q (q (w 0xc82021c0430f31 0x10c3d944158156 0x116e2a6842e8087 0xe9c2fa8553163d) (w 0x2a22a9c6050612 0x3142054c3f10dc2 0xfb43528089057a 0xbb41f8467d87d6)) (q (w 0xee01d8b268d2b 0x244a021c0430f9d 0x28c33e469d903a 0x17233ec0130d9a) (w 0x16c00380470842 0xcb4062811880bb 0x118c29e4119865e 0x3457b46a388ba)))) (q (q (q (w 0x173c31646c7810a 0x1ba62c6874e8dcb 0x1c4e2e38285055d 0x1132390c6bf0821) (w 0x287239ec1f503da 0x2baa3aacafd14be 0x172431647619666 0x1dee16385588ecf)) (q (w 0xcbc19680270fc1 0x1d9e27687668f0b 0x1e2c1bb878506c1 0xf42c0825e8f0b) (w 0x1e4e2be8a6c8f1f 0x23a23cfc3731065 0x72c60b47b586ea 0x1eee0c986828f73))) (q (q (w 0x1f1e3ee813b0e4d 0x26ac02681bb0225 0x14942b98a128f93 0x109c319855c8fa7) (w 0x20f2319cb350aea 0x21421c47d98486 0x337c1a447db811a 0x164003807b048e)) (q (w 0x12fc0d88113003a 0x12fc58148339026 0x21164b589fa9073 0x44a439c04d0225) (w 0x91c4088223003a 0x2b9c13748758492 0x21f609d874e84df 0xcba456c0ab064d))))) (q (q (q (q (w 0x1d2c1ba805b0196 0xdd40c040cb8e36 0x32c3cf870d0303 0x1c6e25d885e8197) (w 0x217e60f8af30f79 0xe2c3e3c7c70659 0x9fc18348b38e4e 0x22d601e825c860f)) (q (w 0x23261bc805b17cd 0x22b43f988cd8f16 0x1ef44df889b0e9e 0x294246ec71f0eca) (w 0x1e407548e38306 0x23d610d897e91db 0x1eea496c4e511a5 0x12ec43247bb8306))) (q (q (w 0x109c4c28844929b 0x25ae51080f8908b 0xfc2189c313067d 0x3143f0418d831a) (w 0xddc197836110f6 0x25ee1878320818b 0x32aa4c5c04d04d1 0x261e2b687d7130e)) (q (w 0x92125c2d50495 0xe0c435402588e2 0x21ae2978a3a88e3 0x2faa478c38711e1) (w 0xdcc1da498d8372 0x1c4e1bd8712876b 0x1632252c5730949 0x113c038458d86fa)))) (q (q (q (w 0x1ba61be86e880e3 0x302209bc2bf026d 0x81c03249a78c16 0x1d86172876080cb) (w 0xcfa4d9c587114d 0x56e0af815b11fe 0x1e120afc7e302a1 0x25fa3c2c3990742)) (q (w 0x90c1a849cf841e 0x1534128885e93eb 0x1d3c09d833093f7 0x1c0c06489fb1417) (w 0x27ee38180c91052 0x186a509c46314e1 0x44c04c82030996 0xf4c03f85051022))) (q (q (w 0x21d41c98349176a 0x1f1450088330276 0x1854128862f07ca 0x324198832f0c0a) (w 0x1c0c4fd87cb097e 0xf9407e8703188a 0x3f638182510c5e 0x1f3209dcc5d0f99)) (q (w 0x12e408340fd81fa 0x18bc1f280fd18ba 0x3f63e5870304a2 0x3f4083c89f0e71) (w 0x27c450540fd8e06 0x1c0c07e80c90bba 0x20fa07ec703020e 0x5a40744107898a)))))) (q (q (q (q (q (w 0x8862d882208407 0xdf4514876708a1 0xf4e48880068727 0x12fc02147678b22) (w 0x21d663e89209067 0x23724fdc0c7196d 0x1c7c271871f0362 0x18bc1f280431a12)) (q (w 0x3f438187390eca 0x24dc55587c891bb 0x11c66347c98732 0x226c3a789d9000e) (w 0xf940218bc91022 0x2ea40e948118c5e 0x1b24354835512c2 0x16e45b3830b1622))) (q (q (w 0x5220e9c605120a 0xf542518933004a 0x74c38f81b10186 0x20443c589970996) (w 0xcd44a687a70f92 0x18bc1f2804304a2 0x74c2a9877883a7 0x1f1431783e51066)) (q (w 0x1c0c3b288dd18be 0x10a0e9c7bd01fa 0x1c0c31783e50276 0xd401d413b83a6) (w 0xba40f682588077 0x74c43a874e83a7 0xd2c1a4822717c6 0x15341cc83a10f16)))) (q (q (q (w 0x1b5c22843d58ada 0x320425180c7000e 0x154c2e28cbe8aa7 0x16b443a834a8f93) (w 0x179e3e485e71396 0x91414185ed0b5d 0x1524210800717ea 0x179c2a98a9b0b8a)) (q (w 0xf544f8874f188e 0x18bc1f28833106e 0x1d9416887650a9a 0x1ce407e87030276) (w 0x195449f40fd8f9a 0x10c62e80fc8507 0x3f6381862f07ca 0xf9402188390f89))) (q (q (w 0x88448240438c5e 0x1c0c07e80428443 0x20cc09d8b190276 0x10e31783e50e06) (w 0x128a07ec1e70fd9 0xbbc0c6413b818e 0x4ee210813a831b 0x3252168c28b1901)) (q (w 0x10c3e540c7818e 0xcc405580fa87ab 0x235a2f3c3d50312 0x131425345ed874e) (w 0x20462dc8ae88f93 0x1d7c38c8a5912ad 0x20e60c480f89067 0x21d64b48bfd1019))))) (q (q (q (q (w 0xf456f80d51071 0x128a41cc3d50312 0x33c271833116ea 0x12c4614871f192e) (w 0x2b7c06a80f891bb 0x29624e5c03d141e 0x1e2c1d089f10ff6 0x272c1ea895706ea)) (q (w 0x9441ea80ed11ba 0xfb241cc8390eca 0x62446ec779074e 0x297401281509397) (w 0x138c0bd89f10946 0x1c7c46e83a7019e 0x272c25887790eca 0x1de461e87b29397))) (q (q (w 0xf5441c89cb13b3 0x2ebc44e48398f4e 0x12c461489651397 0x1eca51dc7651443) (w 0x226c4194a4f96f6 0x29461cc87fa9067 0x28ec52788330572 0x20ce1ea80ed0a9a)) (q (w 0x3b451d87d90e71 0x28ee5bd87b08fb3 0x28ec5be8b7b0e65 0x1ec468c89569477) (w 0x22ca38ec7630e3a 0x22ce5be870b1136 0x1ca412189430ff5 0x28ec38e88b30ebe)))) (q (q (q (w 0x20e41ea88330fb2 0x255c1ba878a8e3b 0x26043fd87170742 0x3b42a68a210f42) (w 0x1e923ecc60507aa 0x1cc43ae87d916fa 0x1c7a38ec8390e3a 0x6243b287391182)) (q (w 0xdd44ab47d991ba 0x1f663ec83d49067 0x12c4459cb730f89 0x20e43ec48dd8e72) (w 0x1c763e687bd0e3a 0x1c7a2f6c6b30bd9 0x1e2c3a78aff18fa 0x12c40fa83990742))) (q (q (w 0x57a359c3d50afe 0x239400380cd00da 0x1e2a0afc37900b6 0x1c7c0af87d98fe6) (w 0x1acc4a28c470e9e 0x1c740fa83d50afe 0x7d43aa457f8f4e 0x1fec3d946b387aa)) (q (w 0x15fc1ea86b30eab 0x15022bfc7bd0e3a 0xf542bf85418bba 0x138c0af457f8e3a) (w 0x2bfc0afc74f0e3e 0xf541d0878b1136 0x25140af87d88d67 0x1ace1ea889b0d66)))))))))) (q (q (q (w 0xae61cc82b911b9 0x57c3c5830b0be9 0x14940fd8605128a 0x1acc15c83d511ba) (w 0xae62bf871d0f4e 0x2bea359c48115d1 0x2f3c65148398c0a 0x1c642658b8906f2)) (q (w 0x24dc57f89970696 0xf9441c87330e92 0x20e644d839901da 0x2376399894b0f61) (w 0xf541d088390f15 0x3ea41cc3d50eaa 0x2ba43368039015e 0x176c26980398d92))) (q (q (w 0x65c2788b710c36 0x181421385710f66 0x13345b380389287 0x23740cb861b09a6) (w 0xf541cc86051286 0x20e40ff81eb0eaa 0x23ac2fa403987aa 0x149457d8bbb03fe)) (q (w 0x1fec1cc894b0f4a 0xae401c87310f42 0x15fc38e860507aa 0x1ef438e83d50a82) (w 0x73 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32038231518424479794610180),(13,990910678431768709),(18,125357748953229),(24,184665178854596613),(25,328791912003870725),(27,184665178586136593),(28,623997043844718756579691659329),(29,22064925534484117701410825),(32,21762361988639290457923588),(33,1121466134257213464),(45,102815948365981),(46,8449451054008391409817),(47,1866127774364896639550436046700560),(50,76775239019109756154749091),(56,626468691170166277785617924228),(58,69520245237368733740368022),(59,222654191878160),(67,53332622319625),(79,9298023774103567597597),(84,19647000130797662296588317),(96,563006585048506409),(98,1139515171880214681),(99,990910678767444101),(101,842272642831843356),(107,16624427273292065200537604),(109,32439284260889),(110,1697253590914048327684),(114,69825498456095),(126,262470491963585762160642506756),(127,53198971810228306418278551),(130,109961968525449),(131,32040039520038227819085840),(139,292768063659778080),(140,103366241132697),(141,10404368998033204142101),(155,132044846312848512661307997512521381814290),(157,1031445275443667077),(169,549474892626935839),(172,69827175915551),(173,571991241227755547),(175,1013412732776841244),(192,125906632220829),(198,35736879603729),(202,436871705521209361),(205,31435650401693764931584017),(206,29016618026728600356749336),(207,29016581061176261829951504),(224,1008911880453062808),(225,10134282313),(227,16979959965),(233,3837215530447444189222),(237,69825498497046),(242,486445941138989091),(251,3837377657284981891077),(256,20771398479256599329133785817098108932),(257,10805772439),(262,1031427680908894356),(266,99517144965253),(272,1121522214786556029),(274,8449581673792694198408),(278,1787958192144408580),(279,572010483352559669),(283,30829600855720030204313616),(286,1040434329870999715),(288,77078356111406828315222185),(293,100067035119783),(311,70125076996477583451422869),(321,1139547610292166857),(324,1058452027922145455),(325,1058448727910678691),(331,11342651444),(340,71636086715060426458071173),(341,126452360814665),(347,71333560125763489614766213),(352,468430992672432175),(360,8449496097701045239971),(363,55528894341140),(366,140754602549415),(367,8449581673792694198425),(376,309514328670831210080892157968),(378,56826413392396192471875724),(379,7121285482900595490973),(386,70124781871093701105991844),(387,58035339221018021035573392),(393,1769948742108233732),(402,32439150084116),(405,869294244891959449),(413,38487135281191),(417,463904850170945558),(423,855784545655709849),(429,37783433305385602482683920),(431,584365431650461100515561529484),(435,103366643761308),(457,1139536614571597981),(470,1783460091014864912),(474,8707705475438841536675),(477,19345137664825822487494672),(478,38083524784860919274651664),(479,38083487868852574695440400),(481,7121289991997915218074),(482,106115691405456),(489,127558718136482),(490,69827041959960),(496,887268507200036900),(497,15906676909),(499,1040457420286271624),(500,2398342472200047796249),(503,139103925928109),(508,563003283292266516),(519,3837377684774920298501),(522,9999654962),(525,3837386691973973581859),(539,4649079464413601824814),(546,125907303309477),(550,4021867644610805334060),(557,1630311),(568,1139516820744904867),(570,465517444485211665817465389188),(575,274854729019146898384798203934),(589,283744370790965268),(594,495452590638030889),(612,10404391531424638001170),(621,3911142140323983622172),(632,6510305350),(637,139100771754153),(638,15369543787),(677,584366035965796955240942272669),(681,8634107671771513987225),(688,128106528039079),(690,130857387237542),(692,8560329690579020873893),(710,1139515171880149149),(744,138554371768492),(747,3837359656632313913361),(750,100064081485887),(755,54709944441641274624417800),(758,4685909879624370151449),(769,9335174025161087656089),(785,824251650810232981),(789,9335174027361385980077),(793,4686017986906886234150),(794,38387896255756103330775116),(796,628949711471127907417156419776),(798,8707800064226497896588),(805,141304359002208),(807,141304358969440),(812,1157564200911634496),(818,30224768984008544149979140),(819,213862125879372),(820,216056316706820),(821,27202085455049552476389380),(822,218255339962372),(823,191871893323852),(824,217706389553168),(825,224852409729028),(826,468429891147571245),(829,3252489),(830,19647332212729983120162837),(831,3219725),(832,213858098855952),(833,215507366297616),(834,70124191570778093303955589),(835,220455168622608),(836,837769594772398143),(837,224853215133712),(838,152284642295812),(839,3350805),(840,4697792531),(841,38387232159456449800847398),(842,35737148063761),(843,9371810715761507786807),(844,3219739),(845,1058441031329284259),(846,127008962584757),(847,3350811),(848,1787958191875989522),(849,468429892825489444),(850,34088551882790),(852,3252519),(854,3350823),(855,3219755),(856,33549388792942766262992900),(857,2576128492271862548880960891920447),(859,14905257468874591666192),(860,218256615219220),(861,842273747243344016),(862,2804229396312455528452),(863,3252549),(865,3252551),(866,131403519107230),(867,131236455202807695007899918345),(868,217710416576588),(869,3837138964855463813125),(870,34088551882774),(871,224307486343244),(874,6715335505642343530632),(875,125907840114851),(877,217711691792413),(879,463906499706937385),(880,218256615219229),(882,1139531665762648237),(884,1139515171880017964),(885,57430913249735399829643408),(886,62870636635070970534658181),(887,1148521271623344298),(905,9335110950025614958756),(909,136904567431369),(912,1787970838340345860),(926,32947139699608022897991717),(938,123149664895001),(944,37782252619199738525622302),(947,136904566972578),(957,4058752127208773902383),(959,136354744041577),(962,1139510220050407487),(963,16980025501),(964,95668317429913),(967,4464440855001540362265),(969,544994385562279977),(975,125906632220845),(986,102816485286045),(988,571989591960363043),(989,1765446791144415257),(995,103366240075816),(996,6241869894),(1001,486445391383207977),(1003,126459139006569),(1004,12482682916),(1005,468414498118967313),(1006,12148088997),(1007,54429986775078),(1008,11476967556),(1009,123706736386205),(1010,1807988108998335512592),(1011,8389492795),(1012,1153060608667033781),(1013,140754468831457),(1014,3911115109376611991556),(1015,16980459741),(1016,3691421716),(1017,3959857188),(1018,1697253593662491852804),(1019,17181909145),(1020,3959857172),(1021,53330676531225),(1022,55528894382121),(1023,123708011561121),(1024,55528894382125),(1025,29140413947945),(1026,563003286043754525),(1027,869299194237894807),(1028,4058752127205888016406),(1029,102816485245085),(1030,103366241058973),(1031,1062977070776623154),(1032,2576175537620723238065341880328208),(1033,12148048025),(1034,125906229469337),(1035,125905424130180),(1036,15905824890),(1037,16322195845417702990692356),(1038,15369412773),(1039,16980484325),(1040,139104060145821),(1041,69825498677280),(1042,1071983720276500646),(1043,12617949353),(1044,15369412756),(1045,129757741351045),(1046,1121526064956645539),(1047,139101174407316),(1048,139101174407321),(1049,12550840477),(1050,129757741351061),(1051,16712007833),(1053,127558718529700),(1054,12282282136),(1055,3911115109377417396240),(1056,14966554779),(1057,125906699329684),(1058,100612226981961),(1059,905323041172668552),(1060,990910678432129177),(1061,129757741654185),(1062,139101174407337),(1063,141303955062848),(1064,106113677860960),(1065,129757943210185),(1066,106115020202148),(1067,127558718398628),(1068,125907571646628),(1069,125907571679401),(1070,95119098552452),(1071,69521647099812252888703017),(1072,97318120980524),(1073,136904567234713),(1074,136903694819497),(1075,136902687924377),(1076,1148524020469555354),(1077,130307496837164),(1078,106114751733918),(1079,8560158545546373832840),(1080,869295345141883030),(1081,7969754636150751002769),(1082,103366241132701),(1083,100616119697552),(1084,12819243169),(1085,139100771754148),(1086,12148056108),(1087,106114550341785),(1088,11476983940),(1089,139104932602009),(1090,544992186539212836),(1091,30240126828564),(1092,6752301057431852834952),(1093,6494042136800291741832),(1094,8560050448707338371116),(1095,100067638231065),(1096,16712007881),(1097,11208532100),(1098,140200686051478),(1099,8389361723),(1100,68727664844845),(1101,69827377799213),(1102,12148088980),(1103,12148088985),(1104,8560329682331811217544),(1105,140754468577477),(1106,140200014766230),(1107,1139538264442904745),(1108,846776247359135892),(1109,1139510223138218132),(1110,9999654948),(1111,103366643687583),(1112,1139515171880018074),(1113,136903694557286),(1114,3837251556495415623705),(1115,106115422937238),(1116,16711753897),(1117,1044931881915932808),(1118,140200686117008),(1119,140754468479133),(1120,12148088989),(1121,49571972792241068836315186),(1122,1031445275444060308),(1123,1139547610023428253),(1124,8117409660681015500948),(1125,1040434330542137494),(1126,8117346603139205333050),(1127,1148521271623278762),(1128,140200283398294),(1129,1153060607593242781),(1130,140754468429981),(1131,69827176439870),(1132,140200551866512),(1133,125906229469332),(1135,16980484269),(1136,139102986404013),(1137,1783461189653897241),(1138,846779546565206189),(1139,103366241099924),(1140,103366241099933),(1141,218256615301124),(1142,12215050385),(1143,788223404620939427),(1144,1148557008569901229),(1145,127558718357613),(1146,842272647731642501),(1147,1148520721598988442),(1148,8389361715),(1149,572024230066839646),(1150,69822948237334),(1151,69825297104947),(1152,571991241496346666),(1153,653663775507530689626870317060),(1154,8523849836),(1155,16712007879),(1156,1153027620029669533),(1157,1044945627757355141),(1158,1062976521021759651),(1159,824254399589310608),(1160,127558718136453),(1161,127008962584740),(1162,1254504710997364850692),(1163,97318457319582),(1164,106115422920868),(1165,9445602264932320223377),(1166,869298094726373530),(1167,3800358072196287201288),(1168,855786744947376279),(1169,3800484172986323378212),(1170,563009334029361188),(1171,1040457419816509606),(1172,463904850171019305),(1173,32439150157865),(1174,1153060607928787101),(1175,4612172464368527310884),(1176,328785314464317460),(1177,12483518615),(1178,71334187369106840803901597),(1179,104465886945443),(1180,71636972302900499246719124),(1181,1062976521021759652),(1182,328785314934104084),(1183,1153058409174278345),(1184,3578997135614385790996),(1186,35738288889881),(1187,125906699329705),(1188,53330676416541),(1189,127006345191593),(1190,136904298799273),(1191,140754200109209),(1192,71334187369105191335133341),(1193,1153058409308422345),(1194,14966800539),(1195,12617949341),(1196,12617949337),(1197,35737148137504),(1198,436899746758762521),(1199,106114751766686),(1200,56631627423782),(1201,34088551858201),(1202,100616656674968),(1203,752176461297090601),(1204,99517413482653),(1205,7010586928184062844936),(1206,454893802491289620),(1207,3691421732),(1208,3800475185030400983044),(1209,3837359656632314044433),(1210,1013420430231576724),(1211,35738087776281),(1212,30240126844950),(1213,3556933651),(1214,9372081033454781399232),(1215,842272647731773588),(1216,68727664812061),(1217,68725986779165),(1218,1237062),(1219,68915524019091294072545385),(1220,30238247649288),(1221,6494015113553259995281),(1222,7121204404911619604625),(1223,69827377741886),(1224,68725651185684),(1225,842268249215500451),(1226,8486321998861926047785),(1227,8523849820),(1228,563000534513328169),(1229,125352715067437),(1230,140200551833744),(1231,1035937876733272169),(1232,30240126902313),(1233,1026913077574344741),(1234,106115691372688),(1235,562982392571469850),(1236,9445602263832204599433),(1237,855784545856987280),(1238,12483272827),(1239,55529028624425),(1240,77077322904563323418026144),(1241,1139537714687090857),(1242,463904850171043881),(1243,1026915276597567525),(1244,139642205069367),(1245,19344510362924130330935312),(1246,1153061708246114494),(1247,125356406538277),(1248,1058450378654703789),(1249,1058450378587480221),(1250,7969898756287098986644),(1251,855787295844180131),(1252,486445941139071012),(1253,12148088994),(1254,6308683801),(1255,842272647731814548),(1256,1148548761762881719),(1257,544994935452770340),(1258,7121298999746791547040),(1259,7121285486199130292377),(1260,1008906380612476953),(1261,97318390276254),(1262,1148547663124029610),(1263,65288156192370657375739954),(1264,9999671349),(1265,12215083159),(1266,4612122903327317114900),(1267,1148547113166889158),(1268,32439284391977),(1269,797232803100295327),(1270,16624242828369326241873924),(1271,140754602672223),(1272,35738289020969),(1273,103366241132707),(1274,1040435979809530006),(1275,3800295016303744548899),(1276,436871705521192977),(1277,972865490711093381),(1278,463926291654434857),(1279,3763460089245669244944),(1280,136904701649097),(1281,131407344877745),(1282,76472675527300427052908684),(1283,1144042963783704774),(1284,1121526065091354788),(1285,12147916844),(1286,1035923583082487973),(1287,1008892082800304153),(1288,131407546204334),(1289,20272937948650815519543333215136874514),(1290,69825498456123),(1291,139104127590604),(1292,3911115112128210075664),(1293,486445391383273513),(1294,1783495275789672464),(1295,29140078370836),(1297,9445602263833748283552),(1298,147891428212812),(1299,571992890763616281),(1300,1139539913710731452),(1301,1135006622973657132),(1302,1139536614571606189),(1303,141304224292990),(1304,141304223744064),(1305,35738087710761),(1306,35738087579673),(1307,797194311400996900),(1308,141304224292960),(1310,141304223744096),(1311,3837251552646923583513),(1312,571992890763747369),(1313,468400752277372933),(1314,53330676531229),(1315,12752183390),(1316,4095668132804037279793),(1317,468400752277348360),(1318,35738288906265),(1320,105009870544921),(1321,18740379571077383293370372),(1322,3837170491702391414819),(1325,103915996815404),(1326,103915995889692),(1327,35736879570961),(1331,69823350825001),(1332,68726725287965),(1333,53332488216599),(1334,481942341511651369),(1335,67077659254834),(1339,125906229502109),(1340,69827176546401),(1341,7121294495048188510236),(1342,9445602257236007321757),(1343,842272647731773593),(1345,34088551759897),(1346,1040437629076840592),(1347,29140413816857),(1348,4058752127208773689379),(1349,102816485318825),(1351,128654404575399),(1352,53330676531231),(1353,53330676473887),(1354,486445391383437348),(1355,1135009372893569078),(1356,140754468741308),(1357,15369347237),(1358,140204713124056),(1359,3726571092053158297625),(1360,139104932864188),(1361,436865108451442708),(1362,140754468438189),(1363,17181909217),(1364,29015916919841163728584713),(1365,10872889493),(1367,6912811030),(1368,56629748228121),(1369,16980582625),(1370,35737349365785),(1371,53330676416537),(1372,140754200355017),(1373,12147916837),(1374,140754200354985),(1375,3578997142212260896793),(1376,129757943210201),(1377,7969880733091825352837),(1380,4686026979260921790480),(1382,14647169698224553762867),(1383,139104060022941),(1384,9445602261084298027165),(1386,1040435979809480854),(1387,140204444229785),(1388,29319956290787428287234064),(1389,1148547662855372970),(1390,6678387946808316567650),(1392,1031426580322664492),(1394,563003286043729945),(1398,563005482315579421),(1399,4612172464368527310916),(1400,140754200338601),(1402,486445941139087396),(1403,16019964363487499526471684),(1404,855784545655701656),(1406,218256615178265),(1407,29139474292761),(1408,53330676359185),(1409,136904701681880),(1411,869299194305052705),(1413,468430990994866184),(1415,1783494180103602273),(1416,8389353501),(1417,8389402715),(1418,118760410349661),(1419,972883632921452694),(1420,136904567357609),(1421,68726725288027),(1424,8302034751047790231709),(1425,8389492787),(1426,14646867932857311076356),(1427,16624242828372074685399044),(1428,56631157661718),(1429,314470321470415540719135735824),(1430,34088551882777),(1431,8412553061708635938874),(1432,549499084701319205),(1433,8389484589),(1434,6912983113),(1435,9445602263833278390425),(1436,106114550341789),(1437,14647169687227289714692),(1438,468429891147571236),(1439,3557007379),(1440,55531981414441),(1442,262470491963585756112791707652),(1444,14610258206123582955552),(1445,1459226207484157956),(1447,15034212503),(1448,7969817686545936883848),(1449,68725651185700),(1450,4021714505177285935108),(1451,140754468479149),(1452,68726255165485),(1453,563000534513197081),(1454,563003283292266521),(1455,1148557008100139198),(1456,7121267468501817540761),(1457,572010485097168925),(1458,55529028624429),(1459,8389484645),(1460,125906699329699),(1461,247725469846380563),(1462,97318457319579),(1464,4685968447862754517065),(1466,13221798050),(1467,9372067512760630034615),(1468,15369314469),(1469,69827377766429),(1470,136904701305001),(1471,1153060608600219836),(1472,972865490711134341),(1473,534850549461091679044652630148),(1474,127005875265686),(1475,990902432094724249),(1476,10403119255),(1477,141303955857534),(1478,572024229395415071),(1479,140204713124072),(1480,9445602263834016800944),(1481,16980484140),(1482,141303955308608),(1483,141303955292224),(1484,869297544702009501),(1485,12953493661),(1486,141304224751742),(1487,141303955308668),(1489,125907571744937),(1490,114912388489360),(1491,572024229798068271),(1492,572024229798092847),(1493,140200014897321),(1494,1044961022195302549),(1495,12148031637),(1496,495453140528414793),(1497,69827377872990),(1498,12282282143),(1500,32040260867454665727688722),(1501,1783494180103561313),(1502,436900845800652817),(1503,1139536614571597997),(1504,1071984270166532259),(1505,9445602264933595422877),(1506,1139540462862295197),(1507,102816619552934),(1508,102816619552937),(1509,106115422937254),(1510,1040457421292904614),(1511,10872922261),(1512,76473007546184552854880396),(1513,1040457421293019305),(1515,436879402371063828),(1516,1153060608599883949),(1518,900812295256481924),(1519,7969813179097481904264),(1520,972861642219094049),(1521,126455314186407),(1522,14610258191279907536926),(1524,32439150026777),(1526,1067482317055287450),(1527,855786745148711066),(1528,3837377660033761067016),(1531,38388006913699795450445840),(1532,68726725288013),(1533,68726255525965),(1535,66498041368780108037496965),(1536,1067482317055295675),(1538,201763470950416),(1539,69827176415279),(1541,3911142140323043704859),(1543,1148524020469555370),(1544,30829600855720030204215300),(1545,10604470301),(1547,69822948237350),(1548,140754468577468),(1549,125357748199465),(1550,15905841277),(1553,12214247475),(1554,69827377766462),(1557,17114800353),(1559,1153060608667033787),(1560,436884901003075609),(1561,1031427131153162388),(1564,139100771754132),(1565,3837386664484639416328),(1567,68727664795739),(1568,100616388239512),(1569,75264229359068208665256101),(1570,15369412761),(1571,14832099453),(1572,140754468380829),(1573,7121298999746992775321),(1574,1769944892408258564),(1575,68726725124125),(1577,1842001386934575125),(1578,58337681405925716353327257),(1579,35738087776304),(1580,1139540462862295213),(1581,139104932864216),(1583,136904701190297),(1587,53332622811168),(1588,16980353052),(1591,756693258285949060),(1592,15089675361768039424004),(1593,1026932878649893001),(1594,66498889738836572392669220),(1598,972881985667440797),(1600,15705350341),(1601,127558718169252),(1603,1081379),(1604,155996465025001866579073433604),(1605,283744370790965256),(1606,17181909088),(1607,109959283810345),(1608,1139536614571483293),(1609,129757741613093),(1610,990910678767403141),(1611,127005875265688),(1613,140204712665245),(1614,140754468774093),(1615,1026930674324283433),(1616,140754468774113),(1618,11073445941),(1619,1148520721598955670),(1620,3837341646082565283910),(1621,125357748330601),(1622,1139539913710534820),(1623,1148547113099509926),(1625,7969898749689559416977),(1628,1148518521636069520),(1629,125907236135076),(1630,1153060608666984621),(1634,129757741424773),(1636,1058471819668201636),(1639,977381735259152537),(1640,1035932380182175912),(1641,309517956961089724291509600300),(1642,436884901003075613),(1643,572010483352559645),(1649,102263105003585),(1657,10134478945),(1660,572025878998687789),(1661,8486358061202238005416),(1665,138546988720157),(1667,1783461189653897245),(1668,571992890361061405),(1673,69825901371465),(1675,102263104741439),(1677,563003286044024861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467905,get4 s2467905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3215cc0cd02a1 0x60438f40398072 0x2d407d45418eca 0x2bc35c457f8312) (w 0x2874350cafd0d42 0x60438c46b994be 0x6244ad41818ebe 0x1e7c2a0874f0e33)) (q (w 0xe43b2873907aa 0x1e9c01e85e68a83 0x29dc10e871f07aa 0xe43c58a410e9e) (w 0x15062a087650e72 0x179e3bc8ab10f4d 0x150438ec4b11631 0xba412f45418072))) (q (q (w 0x15e42bf815f03da 0x1ce43e287a7007a 0x10ac5bb47a587aa 0x1ce23d2c62f0f4a) (w 0xe43d28b03132a 0x10e23d2c5410962 0x263c2778b2108f6 0xf41d083ed02f6)) (q (w 0x342438f8579084e 0x12c439c87c50f4e 0x171454d8a0888f7 0x1d3c2158583140e) (w 0x18bc23d87391256 0xe41ea87a50f16 0x11ee01c871d0a82 0x15061748a0f07e1)))) (q (q (q (w 0x1d7c399879f0e92 0x32a3d2cb7b0e3b 0x1e94387870b0a82 0x11f435940cb8a5e) (w 0x2dc427885110bb6 0x1d8c2bc84f5084e 0x65c419875d0e52 0x32e06581270302)) (q (w 0xfb22edc7fb0301 0x176a359c0cb141e 0x32e06586b3024e 0x49c38e860514f1) (w 0x176c53c81808bb7 0x160c2b185d90c0a 0x15fa065c42b0196 0x14ac2ab457f807a))) (q (q (w 0x2ef441f45db8b3e 0x186c27884d311f6 0x1cdc0cb84f5084e 0x181435c87310e66) (w 0x2dda359c3a90756 0x1c76359842b0c5e 0xfb45d386a111c5 0x20e63fd86050f62)) (q (w 0x18da46ec7fb0e65 0x20e42c185630bb2 0x1814065871d11ba 0x120459540cb8856) (w 0x13c42888b7108fa 0x120627a84270af2 0x15a62c185691075 0x1dcc0cb84810eee))))) (q (q (q (q (w 0xeac1d4872b0ee2 0x1ec238ec42b074e 0x1fec3d087731562 0x32c2b480cb0e3a) (w 0xe843aa40cb8856 0xf5406585698f16 0x1e92065c47b0072 0x6063af81811066)) (q (w 0x1c7a38ec1270f49 0x12043b147779066 0x65c38e87770eba 0xfb41d483ab0302) (w 0x20e20c0c181032e 0x18e439c81810d66 0x32c2b4862f07ca 0x32e23d803907aa))) (q (q (w 0x180410b8bad0661 0x2bc2240c5910303 0x32c1f2862f0cbe 0xe63e6803908f6) (w 0xe641a580d50959 0x1212065c42709ea 0x1f2a23dc6810da2 0xc444b140398072)) (q (w 0x3444e380068ad3 0x21da31ccc3306e6 0x16dc36746b3836a 0x1d8e266871d8b7e) (w 0x265c23184c51491 0x62438747a1920a 0x1d7c32a895b125a 0x268c57f475f8e52)))) (q (q (q (w 0x11ac03c848c8f4b 0x5ec28e85230a0a 0x1fac3d2870b12b6 0x195425884e1125a) (w 0x2a3c1a847a58c5e 0xd845c48c010f63 0x13ac1be88b10c5a 0x1e942a087329073)) (q (w 0xa443c288390ebe 0x1ca22a0c0ed0732 0x2bfc385473392b6 0x65c39989a312b6) (w 0xa443c288390a82 0x231a2a0c0ed0732 0x65c388877306fa 0x1d5c0fd895b15fe))) (q (q (w 0xe9c2a087750e56 0x163441c45418f0a 0x1ce42bf871e8b1b 0x15043d387650dd2) (w 0x1c7a2a0c3990f0a 0x1d3a2bfc9bf15fe 0x32c3e246e986f6 0xe9c3d9877916fa)) (q (w 0x32e3d385411566 0x32822a0c0b5143d 0x2d407a470b8caa 0x1c2c507871f01aa) (w 0x1d94076858d0696 0x1e2c06587850ef2 0xf541cc83a1074e 0x75c5d740cb8072)))))) (q (q (q (q (q (w 0x1cce196832f107a 0x1ccc3bc85ed0f65 0x17b61bb8aa101da 0x1d3a08bc189022d) (w 0x13ac1be873391c2 0x1ce43b2857f13e2 0x335c38f457f8bda 0x2acc2f6c7870f66)) (q (w 0x1d944df87f28ebf 0x7d43f9475f8ebe 0x15fc3af878a8eeb 0x15fe065803907aa) (w 0x185438f811710d5 0x45e32a892d0fd6 0xe4a3afca2908a1 0x2514634439389d6))) (q (q (w 0x1ecc618874f177e 0x1eca08bc739022e 0x45c3c5870b142a 0x32c01c83d50afe) (w 0x15fe2f6878a822f 0xe408b8ab309f6 0xe655980388bdb 0xaae3d382ab0f65)) (q (w 0xe41558b7d111d 0x17b408b80cb07aa 0x259400340398f96 0x1c3208bc0d10197) (w 0x1cfa155c37506e6 0xaae155870f06f2 0x280439c885f0f89 0x1d3c01c87cd129a)))) (q (q (q (w 0x27c439c45ed86e6 0xe8401c84bb10ca 0x2972385c5ed0f16 0x17b43c5870b144e) (w 0x1d9401c871b07aa 0x17b425d8c5a8bdb 0x226c0af45ed8072 0x26bc3bc86b9128a)) (q (w 0x1ae63ba878a82bf 0x1f3439c87bd02be 0x1f32385c3d50bda 0x253401c870b0442) (w 0x16542fd42218072 0x1c2e2d88a1a8bf7 0x1ce43de87c50fd6 0x88432a89530bda))) (q (q (w 0x19542fd80390976 0xa0c01c84bb0442 0x197a110c0390442 0xa0e317822107ca) (w 0xa0c01c84b50bfd 0x17b611087b28507 0xa0c11083770afd 0x150438f42218eca)) (q (w 0x338c1bd837d0e9e 0x17b4141873907aa 0x88601c88b90442 0x1f416d80e90695) (w 0x20f45068283907a 0x251216dc32d1402 0x21d438f457f874e 0xe9c4f8874f0afe))))) (q (q (q (q (w 0x1ce41ea82210ef2 0x3b401c822105b6 0xe6463e42db87aa 0x12d416d897c8aff) (w 0xb6e1f2862f0072 0x1ef44df815f0fb1 0xf5416d87650e72 0x15428b801a82bf)) (q (w 0x24fc22384410132 0xa3a00dc58f082e 0x2e240ec82a71196 0xa3e600836306c2) (w 0x6a16dca9b0e9d 0x10bc3e6815f0976 0xf5401c80ed1402 0x18bc1f2897c8037))) (q (q (w 0x6e01c801b096a 0x26402a801d10ad 0x15620b84470882 0x1d3a0afcaff07a9) (w 0x88455042098412 0xa0c621442f8036 0x11061968601107a 0x15625a858f00a9)) (q (w 0x12d4220842f13b1 0xf5407680390442 0xd8c5c480748883 0x3b41cc83a10f16) (w 0x1d541ea444787aa 0x10bc11084470977 0x26fc0af871e888f 0xe843c5858d0eca)))) (q (q (q (w 0x110400d80ed0732 0xa3c2a1401b87aa 0x1e2c00d84171226 0xf5407683990742) (w 0xe422385890442 0x1fec21787b28037 0x12ea00dc01b07aa 0x6e00d842f0bba)) (q (w 0x6e00d88b90071 0x1f2a01cc4f51399 0x167c226401b8036 0x7d45a0853882bf) (w 0xa3e116866c8443 0xada1eac1f9064d 0x187a217c00713b6 0x16b454744418b7e))) (q (q (w 0x1c9c44c8734888f 0x126e0ab849a8977 0x27da28bc1730a05 0x17a229cc1e10456) (w 0x1df22c4c5ad05b2 0x24e4316458d8736 0x17b626383588bbb 0x17ee45185c90a85)) (q (w 0x93232ac3d70691 0x1b6427f42838506 0x1b6640f87bc89ff 0x1de2386c46b0919) (w 0xc2c3b6471b8fe2 0x844016473f8612 0xb643234755808a 0x2cea16cc3d906c2))))))) (q (q (q (q (q (q (w 0x37c07a478583fe 0x19042ec8bb08f0f 0x193c64647a58732 0xbc23f5c7cb0fb3) (w 0xbc63fd8ab705da 0x20e619080af051d 0x187c2f884d30d92 0x217e3048b330c32)) (q (w 0x1d22432c39b1659 0x217c30c48758ff6 0x217e5918321016e 0x17c436484cd0c35) (w 0x20e2447c31f15fa 0x1824587483991d6 0x217c3e648a38d92 0x217e3f588c10eca))) (q (q (w 0x16c42c8882d07a5 0x20b44cd87cc905b 0x1d3c39c87cb10be 0x1f140fd8a94905b) (w 0x16c43de87a70eca 0x192455e84eb0c4a 0x2bc43a78b8f0b2a 0x192462487390c92)) (q (w 0x1fc2416c7cb105a 0x16ec534485f816a 0x231e416871e9163 0x232e2c888b10f79) (w 0x604470c85f0ec9 0x6044cd861e8303 0x231c465877909ae 0x1f343a787cb0fb2)))) (q (q (q (w 0x231e23985d48303 0x1e9c3c587a50ad1 0x16543de84fb0a4a 0x17f457887c50ada) (w 0x16563248779157a 0x2d406f818901e9 0x1c7c2ca87790eca 0x1ce40c087cb105a)) (q (w 0x165605a82d68303 0x1ef44e587a58eca 0x2594578871f0e9e 0x1f2c0c0882d01da) (w 0x15c456e48cb8e72 0x1ef45d7899b0a4a 0x1f343a787c50f4e 0x22e45be84810c92))) (q (q (w 0x60407688cb12ca 0x2d743b241818f96 0x19243e6864f0e3e 0x20b43e588cb0302) (w 0x8f45d741818e72 0xcc2240c20f12fe 0x25dc3bc482d841e 0x1d9247dc78b1197)) (q (w 0x23ee47d81811516 0x25943b28baf1059 0x20b60c080ed11f6 0x1fa47dc5c50a89) (w 0x1d540a8892d915e 0x1b417a841f09d2 0x1baa3aac3790422 0xa1415682fd11b2))))) (q (q (q (q (w 0x1b417a875508a2 0xde45e780070422 0x1c7a17ac18100b6 0xbd417ec71b016a) (w 0x21943bc42f5905a 0xbd641682f50f16 0xa142f48b4f13a1 0x23444a58b8911ee)) (q (w 0x60407683d71792 0x1bae3e582f51856 0x20b60cb87e507e1 0x1f1421385710bad) (w 0xe741cf882d1296 0x1e9c3de83ed0732 0x25943f58767032e 0x1f2c3c588b901da))) (q (q (w 0xbd437581810522 0x237c65e41818e72 0x15c65f4871e85eb 0x28d41ad45d78f16) (w 0x2bc26680fc86b7 0x319c287888f016e 0x3f60cb81650936 0xefc41c80b70ff1)) (q (w 0x1fec59980fd0ce2 0x65c1f882ed05ca 0x1a1c27f84a881fb 0x30fc25444ff81be) (w 0x1a1e41f80df0c12 0x2ccc343844b09fd 0x13fe17283ea8897 0x131425446878746)))) (q (q (q (w 0x1d9e3da87108dd7 0x2141d183a50fc9 0x1ed607c83f107da 0xfb417683a50895) (w 0x1fae3bc868707e2 0x141c31786870895 0x1fac3bc81930306 0x1fae3a785070c5e)) (q (w 0x20b641c81f915f9 0x1a523f5c7eb0f99 0xe9452641938326 0x64c178844a8d2b) (w 0x1ed2178c6950d0e 0xbc43a480df032e 0x1d9a178c7eb0c5e 0xd4c1df8165100a))) (q (q (w 0x2a5c1ad444b8c5e 0xbb40cb844b0eda 0x1d5c3fd8ab705ca 0xbc43a0877301fa) (w 0x3f63e687eb0c5e 0x322a178cc050bc1 0x15d42ad435b82ae 0x75c1a4444b884e)) (q (w 0xaec14987e48bc3 0x18641aa815307d6 0x98c05042938c16 0x26740eb822304c2) (w 0x24cc1c5834b069a 0xd32050c14902a2 0x11e456d42619126 0x274126828d0ba2)))))) (q (q (q (q (q (w 0x5a443b428d80f6 0x1c015828d038a 0xe3c1c581450282 0x20cc1978331107a) (w 0x50646080cf1736 0x1f44146c60b1131 0xaee3df878b0ea2 0x1d143c0828d0f29)) (q (w 0x30c438346958f3a 0x187c3058b2e8e83 0x27c439d47518c36 0xe643a8879d0ea6) (w 0x1d0439d47678bc2 0x1d063a887b70ea6 0x1c00e81130d2a 0xcc444e881d0ece))) (q (q (w 0x13ac2658b9b019e 0x5141c5837509c6 0x12a20a2c49112ae 0xb1c1a880d5020e) (w 0x9641cc8157044e 0x97c1f580830d46 0x15f4174895b03e2 0x1334519883e820f)) (q (w 0x1d0c51a8a5f09a6 0x1a8e37a87490ea6 0x1c063808c310f5d 0x12ea083c6a3020e) (w 0x12ee396873b0c16 0x1d0e5b38b330e95 0x1d2637a8ab70e91 0x9643a481f10e01)))) (q (q (q (w 0xa3439d4701993e 0x1c0638084ba8e93 0x1e443a8c1f10f1d 0x1d143ca872f0dfa) (w 0xba439c47018e02 0x1bd643a86f48ecf 0x1bd44f888dd0de5 0x1cd43a4872c8deb)) (q (w 0x1d043a186a28e93 0x522351c7530e4e 0x5ec1a887279266 0xba438083f1044e) (w 0x1a5435186f50732 0xd4634a86a30e92 0x1d343cb89f10e6d 0x1e241a882ba8d47))) (q (q (w 0x88c2f083dd0fc6 0x108c23380a11182 0xdd40a28b9b004a 0xac197838b071e) (w 0x3a21a8c0cf0662 0x26741a684931966 0xcc42f081d707be 0xd445ba83df819e)) (q (w 0x88a1a8c0cf0662 0xcbc1c588b907be 0xd4406783310056 0x3a41ee878886a3) (w 0x88c13085e102d2 0x108c23380a11182 0xdd40a28351004a 0xcc4015832f0716))))) (q (q (q (q (w 0x33c1988445019e 0x2e2445281248143 0x30ac25c81410292 0x88c01184a306ea) (w 0x207444e832f0716 0x33c19881450142 0x22945c481488283 0x1acc0a44261834a)) (q (w 0x130c130812501d2 0x333c393810884c3 0xd440a0826086a3 0xe2c111801d0046) (w 0x128c198881d113a 0x51419783750142 0x1e4c3e04141819e 0x1d0408387430ea6))) (q (q (w 0x25d415d86950976 0x8c1a88141096a 0xdd45cd8223003a 0x2274197838b071e) (w 0x514050881d0946 0x1d1a00ec0cf0662 0x1a8c174874b108a 0x32bc34a84bb07d6)) (q (w 0xd44215806b08a2 0xd3441e8103170e 0x17840eb8399133a 0x128c44e881d003a) (w 0xdd41c7838b0142 0x2e6c0a2832f0662 0x11c003401d819e 0x2865ef810e80d7)))) (q (q (q (w 0x3f2083c5bb1249 0x204430c40fd84a2 0x506302818d1622 0x181c0b2808d107d) (w 0x186c572851308b2 0x2adc15f8b110c3e 0x2c3a046c19709ae 0x38c4ff41459666)) (q (w 0x18da111c4a9094e 0x9861d98355058a 0x20f215dc4b91539 0x2cc430c42838506) (w 0x2ce413f83c2858b 0xf14600435186f2 0xece18588008717 0x2ccc30f84d30d91))) (q (q (w 0xf762758bc48787 0x11321efc3111185 0x186430d84630bb6 0x111648888168847) (w 0x263c31b87a107d5 0x17cc63a44938c0a 0x12ee193831f0156 0x176e1b085890c81)) (q (w 0x178630385b30c2d 0xada30bc3750e29 0x22d215bc29110c2 0x7ec44646958af2) (w 0x108425146a383be 0x26141a646b3819a 0x1c060098af68deb 0x16f415084610a79)))))))) (q (q (q (q (q (q (q (w 0x118646f87448543 0x105c2a481df064d 0x21642c984448e2b 0x1c9e39f831e888b) (w 0x18dc05181cb0d61 0xec447e8c171202 0xa358c2610026 0x18dc2d381cd014a)) (q (w 0x984009890106ae 0x2b5c61287ce8007 0x1fdc3e683e5109e 0x213c55341cd9106) (w 0x1fda39bc3e50f66 0x2e045c14741972e 0x10040dc83c48e87 0xd421c47498812))) (q (q (w 0x20fc341847d0cd2 0xc2c162403592e6 0x2bc4bd42c58c16 0xb2c07080348e97) (w 0x14b429587df0682 0x13c42ae84f70be6 0x8c42138b350896 0x1e1457e40358b02)) (q (w 0xc9c36380fa89e3 0xfc41d583a9061a 0x62405a89450642 0x41e0f881068753) (w 0x97c0ab82c71551 0x18620abc3eb04b2 0x28121d5c61b0ec6 0x13ac5c3452b8186)))) (q (q (q (w 0xd440a646c7882e 0x1944321414d86f2 0xae603682b886a3 0x29c26381291425) (w 0x54c1f686190c36 0xe6c188833f06ae 0x262c65c41298c16 0x15f408341538476)) (q (w 0x2360468a448e9b 0x32a3a9ca170c49 0x1f7419880d10192 0x100c1e5886c8197) (w 0x13ec66847638812 0x13042cc477386c2 0xda260c5ff0bfa 0x140c16c4037830e))) (q (q (w 0x202c40e85d085b3 0x2cfc58881368ba3 0x34644413789ae 0xfb41f88161010a) (w 0xc9c0cb80f501f6 0xf523c9c321061a 0x20b40a243d5816e 0x1e5e1858358828b)) (q (w 0x1e861b783c11895 0xd823d7c389166d 0xbfc1e247b58782 0x1b223dbc4090806) (w 0xe1c51647bf8f0a 0xb7e25b82de8fa3 0x40643f810110e1 0x2f623efc2071111))))) (q (q (q (q (w 0x184400147e3870e 0x1fae43f89d68007 0xe1c4eb88e510fd 0x4244b383469017) (w 0xffc170895f01ce 0x1ac630886b09023 0xa40bc3cd16bd 0x2a3c1a4482d8742)) (q (w 0x211626889909073 0xc9c18681ff0fda 0x16cc2dc874b0642 0x4ec0034865816a) (w 0x100c18083c490eb 0x1a1243bc3710e92 0x179c3814045808a 0x1a1605184a88bcf))) (q (q (w 0x3e210ec21d1991 0x5541f641318262 0x166e2a6859a82ab 0x165a216c54d0859) (w 0x15343eb45978a9a 0x158e2b187c48faf 0x1f122b3c5670f89 0x15342f4456b8ad6)) (q (w 0x9362a6824c8bd3 0x1f12127c54d049d 0x162c3e245858b0a 0x161e2c387c48b17) (w 0x16622c1c5830f89 0x90c3e245998a9a 0x178e2f187c48487 0x1f122f2c5e50f89)))) (q (q (q (w 0x91c3e2455f8abe 0x92612487c4848f 0x1f12120c2410f89 0x24343e248839226) (w 0x22362a6899e9113 0x1f12447c9e70f89 0x2a143e2489393ba 0x228645087c49133)) (q (w 0x1f12452cabd0f89 0x2b543e248b59572 0x237650387c49187 0x1f12486cb7d0f89) (w 0x8f43e24913979a 0x249e49387c4847b 0x1f1249cc54d17c5 0x15943e2493f98be))) (q (q (w 0x250e65787c48acb 0x1f124a5c94b0f89 0x325c3e24825904a 0x254e5c287c4929b) (w 0x1f1203ac54d00e9 0x153467d43e787ce 0x1a7634e87c492cb 0x1f124b3c9b30f89)) (q (w 0x2f043e2497597a6 0x25f64fa87c492f7 0x2842240c4810f89 0x15342ed497f8a9a) (w 0xa0e2a682828bb7 0x16223e2c93b0f89 0x15343b945898a9a 0x13062a684c08ee7)))))) (q (q (q (q (q (w 0x5122a6c54d1405 0x2d4551493b8c0a 0x23762fc88dc9317 0x56627c81590a1d) (w 0x13fa20fc41f0c79 0xc8451a8701073a 0xe76185831f03ce 0x225c4d384c70e39)) (q (w 0x1142263c60b0c32 0x102c2098cad08a6 0x64c1ce44f98f7a 0xe762c185468327) (w 0x300454782a70659 0xa9e1b58c0f0692 0x1bbc54782d50fd5 0x329a27fc6551802))) (q (q (w 0x1bbc6008a8f1712 0xae231ec4ff123a 0x2ce4228800708e6 0x1c0c6008b5d0e3e) (w 0x18f44e388e509fe 0x1ffc4d844ff8f32 0x13fc15387648e03 0xa9447287010f66)) (q (w 0xa963cc86ef0c7a 0xa441528b930f99 0x2342152c7990c7a 0x2f2a153c35d100e) (w 0xdb415388f7151e 0xd741538bec86bb 0x1eca152c799054a 0xa3a153c65314d2)))) (q (q (q (w 0x1fc436d81f90162 0x11ac291435d92de 0x6f425988c70baa 0x1c0c32087b30b52) (w 0x16c442f82a714d2 0x1f341b7871f06da 0xf1c152877906e2 0x1e643c5836b0eca)) (q (w 0xa9e2398450837b 0x21a227fcb5d0e05 0x100a28bc7990a2e 0x1e641e385170a2a) (w 0x210409e84028a2b 0x11cc23785150946 0xf1c43489bd08a2 0x1e641e386430f32))) (q (q (w 0x145627f8764827b 0x135c28bc5b10c3d 0x1fa31ec71f0f9a 0xb660668bff05b2) (w 0x2ce43b289e102a1 0x1c02d82870ba2 0x1144239847705b2 0x16ac3d9863d023e)) (q (w 0x19343298c0f06c6 0xa943bc81bd027a 0x4f63cc878b078e 0x1f342d889050f9d) (w 0x1f2c0e68702837b 0xb665ff838a854b 0x11ce3d98a391531 0x11cc3da80390ef1))))) (q (q (q (q (w 0x14dc2bd82228ba3 0x235c31d85ef0592 0x7ec4e984f50d4a 0x18f441887648c7b) (w 0x11cc2e88703054a 0x2040de86d91726 0x1de4600838b0732 0x1f3c2d885ab0f6a)) (q (w 0xc244008b928717 0x1ed440588388ba3 0x1d942e887790782 0x2e243d8463d9062) (w 0x1de41e0891d0f6a 0x11cc38184f5139a 0xe2c36c863d11be 0x4f43e7878b0f32))) (q (q (w 0x18f642c87a68717 0x1a96140805b06cd 0x6f228fc51f0f65 0x23ba0dec13d0716) (w 0x69c4af4287850e 0x1020d3c7b70e92 0x248c5f882bf010a 0xc241a089b502c2)) (q (w 0x5a448b40418462 0x1a0b4c403059e 0x344c42746ef93f6 0x1f7448c4701972a) (w 0x17fc38087a68f63 0x1ede45983e51172 0x17f438082430699 0x35406f877907ca)))) (q (q (q (w 0x344c44a87ce869b 0x37c1a687790b16 0x12c438187a70f66 0x3543db84b9096a) (w 0x12c6215888e869b 0x19f22c5c0df11f9 0x7b40ab415582aa 0x47c436467d87e2)) (q (w 0x21b2380c3ff06c6 0x30ba3dbc3f7069e 0x269420347eb8b62 0x1d261b887488fff) (w 0x1d8c5c882cd16d9 0xdc41e08361123a 0x20e61e28362859b 0xfb2420c2c30535))) (q (q (w 0x22ce1cf886982fe 0x35a022c04500fd 0x35e07d80f7030e 0x21fc0dc83c91355) (w 0x1344d289aa830f 0x231e12189268793 0x9062fd824108a1 0x6022fdc58510a5)) (q (w 0x207441d48df84a2 0x1d0e07387429077 0x257c151811f0299 0x1c74627414d85ee) (w 0x1a2c0ce8b110d9e 0xa8e22d82de833b 0xbde23684690891 0x1952236c2c704ad))))))) (q (q (q (q (q (q (w 0x2c8c40148ef844e 0x23be477855a91ef 0x16ec0fd856f1249 0x249e0dc8898922f) (w 0x21ca220c4d90881 0xe0440641b98372 0x17c44328618901b 0xad2439c0b50642)) (q (w 0x1fca15ac2850b8a 0x55419f42c5858a 0x556184896f0642 0x176a107c20f14fd) (w 0x132c44b433f87ae 0x164c02b45db82a2 0xabc16a826b04d2 0x2eac49640578426))) (q (q (w 0xa441bf87c6925b 0x8fc07f88708f8f 0x34447a40ff90fe 0x263e0fa8aec91eb) (w 0x27f2002c00501a5 0x34e442891f0866 0x22435a88e305e5 0x118c2cf85c085e7)) (q (w 0x23ac30c85590dba 0x15dc2f885f311f2 0x17061d883de8867 0x11320d3c36d034d) (w 0x8b457b46b58f7e 0xfc41768793016e 0x27043f7422d832e 0x1efe24d8b8c8dbb)))) (q (q (q (w 0x235c0438c070775 0x1fc42f887bf09ea 0x2d40c5832101f6 0x6c3e740fb97d2) (w 0x144a3dfc7990777 0x249248fc47d09a6 0x10e22b9c1f50ae6 0x1f124cac581007a)) (q (w 0x12bc3d9499d8426 0x6de0db87b2895f 0x1eca329c6530f65 0x12fc3d9465b8cb6) (w 0x138627087b2897f 0x1eca259c4b30f65 0x6d43d944e589ca 0x6c60d887b2836b))) (q (q (w 0x1eca271c4e30f65 0x137c3d94487890e 0x140628087b289bf 0x1eca244c4890f65) (w 0x12f43d945198a32 0x6ae0d587b2897b 0x1eca0d4c1a90f65 0x6fc3d941a5834a)) (q (w 0x6ee0dd87b2837f 0x1eca291c5230f65 0x146c3d9451d8a3a 0x148629087b28a37) (w 0x702281c5070a05 0x141c24541c18a0e 0x123e283848e8917 0x1982331c5070cc5))))) (q (q (q (q (w 0x141c26146618a0e 0x71628381c48987 0x197a32ec5070cb9 0x12dc06345078a0e) (w 0x14ae0d7852a818f 0x2372130c61104c1 0x138431446518ca2 0x17fa3d9c3830cbf)) (q (w 0x28e43d944bf897e 0x2376428810c8f67 0x252c12183f304d5 0x9ae2c38217128e) (w 0x2694436805104d1 0x81411d8937176a 0x17cc19c855a80a3 0x1f603e89ea8673))) (q (q (w 0x20924cfc3830659 0x75c12648258486 0x32742708752849b 0x268e35f86c88ea7) (w 0x32408649b18822 0x1d0e03c87429367 0x177a0afc46302bd 0xc3c2fa46e38dc6)) (q (w 0x19aa298c7850a62 0x1e5c1aa815d014a 0x4c0f1873d0b46 0xfb40448292814b) (w 0x16ec4e9408998ae 0xd5633784dc8527 0x13760d581bf00fd 0x1d8a2d1c39f1521)))) (q (q (q (w 0x21b20dfc9a5037e 0x19be2008403115e 0x18245dc80e10955 0x16ec29a861916ce) (w 0x1cf6213856f0a4a 0x20223c2c3c506c1 0x20c1788683189a 0x290c52a8b33074a)) (q (w 0xfc44f8868704ba 0x20e17485770462 0x2ec23cbc39b02a9 0x138431249bd8aea) (w 0x5c00a832693a7 0x45e08b8330802f 0x26f24eccb791105 0x18642d0c5a10b3e))) (q (q (w 0x2de418249dd8c0e 0x231c5da82d313b6 0xb4e12188250b0e 0x16cc5888b3f0d69) (w 0x2ee435e43058b72 0x14d430f80b108ba 0x17bc30386090642 0x2492412c6190be2)) (q (w 0x21fc08948c783f6 0x3e40be8b2693c3 0x8a406b89ed015a 0x8a61218bca81af) (w 0x228a463c5bb118d 0x16cc18f8b3d159a 0x21b420049e7924a 0x28e43b181bf0356)))))) (q (q (q (q (q (w 0x10a436186e28357 0x235c31d860d094e 0x22c28641bf89ea 0x10ec22e83548dc7) (w 0x30940df8087031e 0x176421285670ada 0x11fc2868511044e 0xcf416484a70aaa)) (q (w 0x183425480e311fe 0x13d446b860f0c76 0xfc0008234831f 0x1aac22e843b0076) (w 0x1dc1118ac90cee 0x15b4286818f0d02 0x10942aa856708fe 0xcf425382270592))) (q (q (w 0x384307860d0bb2 0x235c31d88ff01c6 0x601c84f50952 0xee3e6838f0ec9) (w 0x1e743ee89190f19 0x11c437940e38e76 0x32406880070dfa 0x1bcc418872e831f)) (q (w 0x14c25b8112837f 0xddc1c1878086ab 0x10940c788e6884b 0xe9c1d88765037e) (w 0x2f84287418f8002 0x18b426584990922 0xdc41b181bd13c6 0xbd44008744837f)))) (q (q (q (w 0x6fc38144258cc2 0x6fc2128794837f 0x2cd43d341bf8c5e 0x13d40df870305be) (w 0x1e2c39c85f708b6 0xe9c1cc818f0612 0x63e19a80010762 0x6fe2f7855114f1)) (q (w 0x12a2212c4f5094e 0x10943498337866e 0x63c238c2310aee 0x13d44e6800109ea) (w 0x11fe2c38738831f 0x18b2288c6e30a1d 0xdc42658551837a 0x2b2423e82228acf))) (q (q (w 0x1fbc2ce85df14f2 0x1dc37381bd0c5a 0xdc42b3850d0a22 0xedc1dc878b09ea) (w 0x41d383b1031e 0x63e00083a70f32 0x88e00084f508e1 0x26ea238c2f910fd)) (q (w 0x13d42878511139a 0x41db83b9074e 0x159e53d87808a1b 0x159e2b3836b0c2d) (w 0x13342698a6f0c69 0x1ce411183370a1a 0x159c1cc84f50cde 0xe9c3cc86310762))))) (q (q (q (q (w 0x17dc32e87cd0002 0xec43c5862f031e 0x2ecc3e642238002 0x88e0c784f50446) (w 0x38e1288b7b01c5 0x1c1a286cb7b0445 0xcbc05580c91282 0xe9c071850d0e76)) (q (w 0x88c0c780010762 0xe9c1b5809e81c7 0x1e2c111818f0002 0x27e07180010762) (w 0x10942a785550d25 0xcdc1db83b913fe 0x27c25380e389ea 0x427a87650a22))) (q (q (w 0x1c1c1b589588447 0x88c5d9879d0f1a 0xe9c27a850f0316 0x1d940c780010762) (w 0x3245eb87068447 0x1e341b5832f0156 0xe9c11184d70f3a 0x1d940c780010762)) (q (w 0x1e3441987228447 0x10a436186c8884b 0x13342fa81bf0b4a 0x27c071851109a6) (w 0x419b86050eca 0x1bc204fc4f51766 0x2562071c6fb1066 0x27c0ed41bf8ace)))) (q (q (q (w 0x10940df80e301be 0x63c00083b1074e 0x1c0a04fc2230eca 0x26ec28740e38072) (w 0x63c3e641bf8a22 0x1a3c34280ba8447 0x2414009859f0d9e 0x1e2a212c31f0642)) (q (w 0x53638f874f029a 0x6fc26984cd0849 0x3b41118bb316f6 0xedc04f830901c6) (w 0x13d400083a70772 0x6fe1d38492813f 0x1b62111c4bd1389 0xe9c0aa43b78ba2))) (q (q (w 0x13845c98c588773 0x10a615187d6884b 0x124e2708b930c49 0x1c13f89db0089) (w 0xde45f78361023e 0x262c11e82270e3e 0xe641cd878b12f2 0x12bc38180df165a)) (q (w 0x1f5c2b6874f096e 0x11665585f70efe 0x217c38f857f1659 0x5d41b444a78e9e) (w 0x44414289e301d6 0x19c247851908a2 0x106417b802d0892 0x77c003856d018e))))))))) (q (q (q (q (q (q (q (q (w 0x14c3f8831f0156 0xcd411e84a70e06 0x1dfc3eb874f0612 0x19e0228cab0bee) (w 0x1b32088c17b07e1 0x444085817581aa 0x89c19e411185c2 0xc24029811104da)) (q (w 0x1fe4055839b0ada 0x1c0a088c7f303be 0x1e2c1cd8111165a 0x1dfc655804500ce) (w 0xedc31240458bee 0x44617a874e80cf 0x2524170871307dd 0x5540ef83a7147a))) (q (q (w 0x1d3c1bd8309063e 0x4463cb878b0222 0x44438f83b7159d 0x47c4ed41118e9e) (w 0x114414282ad06ca 0xde4003806d0eaa 0xc14412426d80b6 0xe64136871f055b)) (q (w 0x77c0f581ff137e 0x1fc418f81550156 0x1e5c3c581110f9a 0xc2418d87bd008a) (w 0x72443a40458e9e 0x132c26b866d0966 0x112a088c61f0db6 0x16c44ce81d10396)))) (q (q (q (w 0x77c42c87a70e9e 0x199442f87030222 0x72e022852f04a2 0x2efc41580710fdd) (w 0x1d3c0e587cd10d6 0x1c638f81df008a 0xe8c1d28d070151 0x1ce20e5c6e102aa)) (q (w 0x1c7c05881cb00e2 0x16c1e940718026 0x5541cc826c8397 0x26418341558e9e) (w 0x173420f8951126a 0x1b401682b508a2 0x1c016c3790842 0x1c402d815503a3))) (q (q (w 0x2ac022874f07ca 0x1e5c3c5404583be 0xc244b78321008a 0x15b440f8544808b) (w 0xbb4172867080e3 0x6ec244852082ab 0xb5c374878a856b 0x13b42ee42f58ff2)) (q (w 0xb7c39c42f788a2 0x245c041845b0f7a 0x1f82041c0450772 0x187c1b384cb018e) (w 0x161444188530b62 0xc1c40087bc860f 0xc2404181290f16 0x185418d8291072e))))) (q (q (q (q (w 0x341a041c04507ca 0x287c370812f1082 0x1d9c4f8895b03da 0x84442e412f8e72) (w 0x15b421480531142 0x1ce44c787bc860f 0x2d4c5558b1486cf 0x16c42a481df0416)) (q (w 0x105c1cbc6e10db6 0x1c7c259873906ce 0x7fc0f582ac876f 0x216c3de42ad95da) (w 0x1d3c1db8307055a 0xede04187790e3e 0x14c16f845b07cd 0xf4e32a878a85bf))) (q (q (w 0x245c3f387cf0486 0xb7c3de899b1136 0x20c3bc83b7025e 0x1dfc11040838e3e) (w 0xede3de85f70e72 0x2e1c462840b0446 0x20c27181b10186 0x30c46640838966)) (q (w 0x1c7c16284e30362 0x32ac463874f055a 0x1bd2156c0830f7a 0xf9e169823b084e) (w 0x81c14581290f15 0x6ec0d4807e87df 0xc241f7823913be 0x1c64083e70ef2)))) (q (q (q (w 0x12cc1f2813b0946 0x6a615680830f4e 0x2c42df8b110fd9 0xc841ae81f903ce) (w 0x1c7c022830912de 0x23bc3c541bb8b3a 0x186c44b87cf0bde 0xb4c2ba8427132e)) (q (w 0x138c22881bb0ef2 0x1e9c1f284cb09be 0x1fb20ddc2ad0106 0x8e61938b3303f2) (w 0x136426885f10846 0x2cfc1908575084e 0x1e9c21589751322 0x1c7c38d81c90a5e))) (q (q (w 0x6a400380ab0186 0x20c25981bb0276 0x268402241a9855a 0x1d9c097867c8377) (w 0x166c12343ef8e72 0x3204105869b11f6 0x30c09d84a3000e 0x10d220cc4b309c6)) (q (w 0x109c364845f08b2 0x1a6a214c7a70b42 0x1c2a9820b048e 0x10a41cb8421092e) (w 0x1c7c3708b110db6 0x1de41f7874f0832 0x6a439c8c8f0376 0x3b42598083055a)))))) (q (q (q (q (q (w 0xb9c1df40838bee 0xfb40b083a905de 0x220c3d3893107e2 0xd9c5f4832703be) (w 0x62450f804504a2 0x6a60418703016a 0xc9c0f982530865 0x14bc0d4832107e2)) (q (w 0x2d41288a1f06ce 0x6a604187030312 0x58435386990239 0x156407981330466) (w 0x2c440af800d0022 0x264433282c1128a 0x6241f886190532 0x2fa43a5885f10e6))) (q (q (w 0x17cc2f88327039e 0x18f2008c0b50642 0xc9c0ef80110aea 0x1ef40d48739016a) (w 0x46041870310e6 0xa64079800d0cc9 0x25f430c80d510ca 0xe643bc81cf0be2)) (q (w 0x217c3a583270642 0x1ce4008894507e2 0x1c0c05a81890352 0x2224003400d8106) (w 0x72c25885d48023 0x136c0ef84531106 0x1824303878b063e 0x18643f387cf0be2)))) (q (q (q (w 0x442d889050c3e 0x1c7c30a85871222 0x6d405588c881e7 0x18642f886bb0642) (w 0x23240d2842e823b 0x16c4099cbcf06f2 0x11411e8779023a 0xb145ac878b0e9e)) (q (w 0x1c7c27180f30f7a 0x287c3a740f3801a 0x2ac066800700b6 0x3cc39c800d0e3e) (w 0x3c423688e28353 0xfc44f88a1f0d42 0x1c0c078c76703da 0x2f1a0e5c7390106))) (q (q (w 0x6940da807f0492 0x1d3c02288c90ef2 0x1c7c27181a90396 0x1ef20d2c0f3001a) (w 0x72c3a741a9858a 0x6a44a68007198a 0x6943c581290ef2 0x1f9c04180f30b62)) (q (w 0x3cc0d2878a81e7 0x5c59a86bc81e7 0x1ce20d2c74b0442 0x17d418681a50266) (w 0x1b24304861b098a 0x16c08e85b10b72 0x1e2c3a584f116ce 0x1d3c02282c50ef2))))) (q (q (q (q (w 0x1ef43eb89170a4a 0x1c7c27180830e06 0x152208ec0f3001a 0x20aa099c23b05a2) (w 0x81c09941a58432 0x1de43c581a5000e 0x4ce2d883090616 0xfc430d80ef0dd5)) (q (w 0x199438e82990c12 0x2dc18f852f18a6 0x1ce43a581330642 0x321c0418703023a) (w 0x16c439c811d034a 0x4ce103885881df 0x15d448887a7000e 0x109c21a41a98ada))) (q (q (w 0x115c22e88590f4e 0xc7c30f81df09b6 0x18642f886090c0e 0x3439c80ef0352) (w 0x3c2077c11d01e6 0x2a6c64140f184a2 0x10c42cd80f10e9e 0x47404187030bee)) (q (w 0x3c607980ef04a2 0x287c079ccbb0e9d 0x231441e80ab03ae 0x12bc20b86b3000e) (w 0x6ec3bc80f10f4e 0x1c7c271811d01de 0x1522006c083001a 0x23ac45140839536)))) (q (q (q (w 0x117c2d9831f002e 0x1dfc4df83b7124a 0x3418d85f70f7a 0xb0c2bb823681df) (w 0x2c14d825f04ae 0x27c448a8185001e 0x4bc6188b0112b6 0x6ec1288767001a)) (q (w 0xc7c187830d064e 0x107c00340f183da 0x167404e809108a2 0x2324226805b0d76) (w 0x133426985b10e3e 0x2ac30c89810996 0xc9c2f888f90f16 0x3bc297831f0fe6))) (q (q (w 0x1d3c0dd877904a2 0x74208ec00d01e2 0x1c7c381805b0186 0xc744c0878b0f26) (w 0x3bc1f285f10616 0x34078874f04a2 0x7420d4c11d03be 0x2943c581b580b6)) (q (w 0x260423184cd0e3e 0x3bc1f286190c36 0x34078874f04a2 0xc84055811d03be) (w 0x346c38f41cb8352 0xf5c32184ef036a 0x181430587cf0f16 0x6a419080ab0396))))))) (q (q (q (q (q (q (w 0x1de43a7811d03be 0x94407781bb01e2 0x17dc30a800d0cc6 0x59440240ef87ca) (w 0xfc4522860b026e 0x3426b81910c36 0x5840b284a881e3 0xe64136874f0ec2)) (q (w 0x341f883ed123e 0x2ac30480ef0e72 0x1d8208ec5f10642 0x12a209bc29917f2) (w 0xfac051839913de 0x1d3c0f38137122a 0x65c0c2870300ba 0x18540068663023a))) (q (q (w 0x3bc39c83e50bee 0x18240ef80f10e3e 0xc8400986050f9e 0x216439c405d8be2) (w 0x1743d340f181de 0x2a2202ec1df01e2 0x2dc0af866512e2 0x3bc0a287930e96)) (q (w 0x3430d84d3099a 0x104c48140f18c32 0x113435f867b03f2 0x3c44ee8427161e) (w 0x18642d887c50aea 0x3430d84cd09a6 0x77c29780ef0e72 0x77c07787390c7a)))) (q (q (q (w 0x182c02e878a81e3 0x3c618f805d81e2 0x164c20b88f30c31 0x3c42f880ef0e72) (w 0x57c40d8558823b 0xcc55b8145057e 0x17cc29787fb032e 0x1334187830d0612)) (q (w 0x16c40d280110aea 0x3c42f8861b0c32 0x1e9c0778739001a 0x2c5854033823a) (w 0x15d40198915002a 0x18642d881a50022 0x1e9c30d84d7064e 0x17c4186830f023a))) (q (q (w 0x1ce4006805d01e2 0x14c4587401181de 0x134c30c85b313ce 0x1042019c61b0af6) (w 0x14c459e405d802e 0xc1c57e870281e3 0x1de402e80f10a66 0x1d3c02286bf09a6)) (q (w 0x2d645dd861b0c32 0xcc3d380ef0e72 0xce00680110f7a 0x1c7c26b83050c3d) (w 0x77c05583d704da 0xc843e7878b0ef2 0x182c3a78045063e 0xcc5ac85f10c0a))))) (q (q (q (q (w 0x3bc39c80110f7a 0x2e4c410400d801a 0x1f3438f83910023 0x32e2019c74f001a) (w 0x1f3c3f287390102 0x8bc45987750e06 0xafc022877917d2 0x1ef40198a451292)) (q (w 0x27043f78732808b 0xe64022878b06f6 0x1f343a78033148a 0x25845a54033801a) (w 0x261c4a586750a6e 0x19cc381881b0d82 0x256c17082bf0732 0x291409780b9016a))) (q (q (w 0xb5c0fd81911292 0x2004187830d0be6 0x1ef40198b650ef2 0x174c22986bc808b) (w 0x14ec600857b002e 0x19842d883d715ea 0x1c7c1be88d507ba 0xc341878779008a)) (q (w 0x20045b2878b0be6 0xcc14881fb0766 0x343e683e50bee 0x77c03840338f7a) (w 0x1ce44ba877912de 0x10c42c085750856 0x116019800d0f9a 0x343e686d90a85)))) (q (q (q (w 0x1e9c20b856d0a5e 0x4ba022c033008a 0x25bc3a7877905be 0xcc42b81df1536) (w 0x1c65bc803280bb 0x252c077c81b0895 0x1de42f9830d0172 0xafc4b7831f064e)) (q (w 0x2cfc52283991292 0x1ac13940f184a2 0x2a4c3e7877902a6 0x7e43368155143a) (w 0xb8452282ed03ce 0x3c40388b3f1292 0x1d3a02ec05d0f4e 0x343e6805d114e))) (q (q (w 0x2efc3c5405d8066 0x1d3c5a485a30996 0x1ce409786e10152 0x252452282bf00ba) (w 0xcc00687cd0322 0x2c16387f480bb 0x9640c2830d061e 0x27c40f68a1f04be)) (q (w 0x1d9c580895b1006 0x2cd44ba406b8e72 0x25bc3f9877915b2 0xfc40cc83eb0066) (w 0x28c28584a880e3 0x13e401f83210876 0x79c0fc866d11d6 0xfe33d86bf03be)))))) (q (q (q (q (q (w 0x17cc163844b12e9 0x25bc18f80710ef2 0x1e2a038c3eb0066 0xfc5f280f18726) (w 0xfc40c2819900e2 0x1e9c21580ed0a5e 0x1d3c03582510d8e 0x1f3401984eb1922)) (q (w 0x3c201fc045001a 0x25e43bc40718b46 0x28c2138975046a 0x23ac27c83211206) (w 0x77c0f381f90cda 0x19ec35f82510a5e 0x1fcc07840a38d52 0x1c40aa80f18146))) (q (q (w 0x1d3c035803f05ca 0x1b1c648842b0f4e 0x3b402e871f09d6 0x11400687cd0066) (w 0x1d3c116815480bb 0x1c7c27580711922 0x1e4c1f882bf016a 0x1f34019819707da)) (q (w 0x5945944071801a 0x4760c283ed02c2 0x344c1df80a30fe5 0x10b400687cd066a) (w 0x4740aa82ed05ca 0x1742c385930f4e 0x1c0c022806b0066 0x28c4b7413780e2)))) (q (q (q (w 0x10b400687cd0ef2 0x1e9c08e815505ca 0xcc02e85870b26 0x1c4381804500d6) (w 0x2914078871e8147 0xb940aa80a3026e 0x474216800d0f9a 0x1742c385930f4e)) (q (w 0x1c0c022806b0066 0xfc38f406b80e2 0x1c4381806b1292 0x109c3ed87e4807f) (w 0x164c2c387a7023a 0x1b745df406b84a2 0x2a42d1878b06f6 0xe6415f806b0e72))) (q (q (w 0x1c7c0c88949148a 0xfc3a7886b159e 0x114038870300ba 0xce00687cd0066) (w 0x2e4c4e9882d1479 0xcc18587f30ff2 0x1f3201fc00d0f9a 0xcc3a7800d084a)) (q (w 0x11401f878a808b 0x116270862c807f 0x1f3401984e10975 0x17601f81fb001a) (w 0x1742578cab15e9 0x16c436c881f03f6 0x343e6837d1042 0x12ea02ec033007e))))) (q (q (q (q (w 0x138401f85b103f6 0x1b6400687cd0066 0xefa035c00d0f9a 0x1fc417282ed0936) (w 0x2d41d48ab5128a 0xfc01984b30e06 0x1c63c5805d0e3e 0xb7c5d480ef0f4d)) (q (w 0x1ef40ef81f90f8a 0x4bc68482f5064e 0x1c0c2f885f3061a 0xfc59f83a90642) (w 0x1384316805d0e3e 0x1c403589d3147a 0xcc00687cd0f16 0x21e411140a38ef2))) (q (q (w 0x221465589871296 0xcc3de81fb0cea 0x19400340ef807e 0x102c09780ef0276) (w 0x2ac05a84a30e06 0x1c7c01f83e50146 0x192c270862d00ba 0xcc038806b13a6)) (q (w 0x1e2c3bc800d0f9a 0x1ac4e98a3d0772 0x343e6803300e2 0xee451e806680bb) (w 0x343e6803309c2 0x1740c9803e80cb 0x1b64055871480cf 0x1384259852f118a)))) (q (q (q (w 0x1c61d987bc80d7 0x1c0c02e803f00d6 0x343e6803300ce 0x4ec1f3800680d7) (w 0x200c39c88010f7a 0x1c0c259806b0f4e 0xc2c032877900ce 0xcc270803f00ba)) (q (w 0x361f2800d0f9a 0x44a02ec37108e5 0x1962518ba50132 0x184431b85d90ac9) (w 0x252c1cc83cd0f9e 0x19e12182290f16 0x9a407f804d0ffd 0x225432e84b280d7))) (q (q (w 0x140c32340a38bee 0x8fc4bf84b30cba 0x28c073810304d2 0xff403385f70c42) (w 0x69400340a387ea 0x28c1fe81030fbe 0xd2a051c3f50696 0x165c13940ef87ea)) (q (w 0x17dc05180ef0206 0x28e25b83fd00ce 0x1bb4245846b0a91 0x42400380290042) (w 0x9cc11d83450b2e 0xffc4d2804d04d2 0x12dc05185f70202 0xfdc4d5402180ce)))))))) (q (q (q (q (q (q (q (w 0x8625980210602 0x9cc2fc8aaf0f51 0x354073810310da 0x8601080670696) (w 0x8ec1a28aab1319 0x26941fb804d04d2 0x28e2010c4b70042 0x1e9c3e680299a26)) (q (w 0x1edc1e482688147 0x6e4487810c81df 0x8ec55540f190fe 0x3bc11f802101e2) (w 0x3be23880fe8043 0x39c1a2891b00fd 0x2aac00380470212 0x84077823f0476))) (q (q (w 0x21b41f9834e81e3 0x84077876300d6 0x26941a3402181e2 0x1ae0108263009a) (w 0x21fc03586230211 0x81c2cb406b90e2 0xe640e640ef800e 0x840138007126e)) (q (w 0x3bc45d40f18226 0x10c403380f1000e 0x9c03580e710da 0xf240c380210226) (w 0x422035c7cb0972 0x1e9a077c87110fe 0x1ae03587cb1172 0x19c03585f70b2d)))) (q (q (q (w 0x3fe010820701e3 0x3fc003821901e1 0x12cc08940f18042 0x11a424740ff90a2) (w 0x31c07f81b90886 0x116c0158027096e 0x269449b80068057 0x1d94192878a8203)) (q (w 0x24dc1e0802103be 0x1c0dc80ab113e 0x3c401584b70202 0x22ea015c0670042) (w 0x242c5a8800710da 0x116c437887f096e 0x2d8445d40f180ce 0x28a080c02103ae))) (q (q (w 0x1d1c3d187ad1136 0x17a432340a3955e 0x28c245844f0a06 0x9c437683451236) (w 0x354073886d00fe 0x8c10880ef01fe 0x3c40038219004e 0x21bc43f802100ce)) (q (w 0x861e4802b0202 0xf82011c5750f4d 0x10ac2b5402783be 0x19e0648a0a8057) (w 0x28e44a8177102d 0x1372077c38717a1 0x3c61ff84010cba 0x101a080c2030695))))) (q (q (q (q (w 0x147208ec65309ba 0x4be0d884b309c6 0xd4209bc4b311b9 0x2e4c3134153879a) (w 0x57e1eb807482ab 0x2d520b2c4990e65 0x2bd4186830f002e 0x274200bc31f167a)) (q (w 0x3a44ba81770bd2 0x21641438ca70856 0x3a6103823b0516 0x155c2ad82c90465) (w 0x61652f8af682ef 0x2f2a0c3cc930fe5 0x64e3da8b3905aa 0xad20b4c1690801))) (q (q (w 0xf341e589a50a0a 0x66642884bd0806 0x2daa0d2c581147d 0x4c12d41a9862a) (w 0x1824364400b8016 0x1ac43f940138c0e 0x4be280812e836b 0x8020ddc4ef1669)) (q (w 0x19429141cb8162 0x73e3258c9c839b 0x61e3058819030d 0xd040cf80b301ad) (w 0x3dc18880db13d2 0x5d408440d781f2 0x5d6118897881ef 0xc7a0cfc5ad0ad5)))) (q (q (q (w 0x74630289051662 0x5d20ebca390925 0x13c4f0420381be 0xcdc1a042078192) (w 0x135c4ae42119506 0x88623888768433 0x1fe2111c4730f31 0xe2c410422d8156)) (q (w 0x492116c22d045f 0x53c0d18b390512 0x10c4275802502a2 0x644998108804b) (w 0x660d7814b05b2 0x23c09287a10da9 0x6403980790126 0x130c29581af0296))) (q (q (w 0x13ac2e980250946 0x6621888bf0cae 0x11dc251852b0985 0x1d7a012c4eb08de) (w 0x9400c809389d6 0x208421888bf0cae 0x663cc8223045a 0x64012cb9b0ec9)) (q (w 0xe243cc40198f32 0x1c0200cc0190447 0x8ba0c9c1930782 0x6f2116c7650ff2) (w 0x11dc0a7812506a6 0x13ac17b88210346 0x33c1164125889e 0x4963cc81250156)))))) (q (q (q (q (q (w 0x1d92116cb9b0f31 0x24c41081bd00e2 0x1c611681250e9e 0xc2c30883b106ad) (w 0x1c611180708127 0x1702092c09f0edd 0x67c0ee42238c22 0x1c215859b048e)) (q (w 0x152464084170842 0x43a0cfc81d0a8a 0xc7a11ac10d17ba 0x186414785f103f2) (w 0xb2c3bd42378786 0x12ac0b18b34847f 0xb240bb86ab00ee 0x1dca0b1c4270aae))) (q (q (w 0xddc32f424386ee 0x7a439e81628493 0xbb43e685bb124a 0x15ec292896107e2) (w 0xbb40b141e992b6 0x25bc18f83f1061a 0x256c4b0857b03f6 0x272c39c42538a4a)) (q (w 0x7244ad82530eca 0x256c4b0852502c6 0x58e2bd83f105da 0x482129c9a30825) (w 0x24740c983ff02ce 0x1ef2090c2fb0782 0x1d3c381871f0f4a 0x64c11482430242)))) (q (q (q (w 0x1bfa12bc0210782 0xf943b2802901f6 0x170c425871f145e 0xd2412b8121151e) (w 0x8a412187b50326 0x6ac01082cd0782 0x3bc0a1854a8053 0xbec10985cb0fa2)) (q (w 0x21b2038c3e500e2 0x3be201840907a2 0x19ca090c3870e9d 0x10020a1c6cf0392) (w 0x3bc43f83cf05f2 0x5cc2c4836881df 0x5ce46c86430c82 0x18a0d5ccbd0e9d))) (q (q (w 0x14044364243944a 0x98e1b6874e84af 0x20fa134cab10ead 0xf5c63e426d96ce) (w 0x301c288868284e3 0x17bc19d844a84e7 0x2ccc0ce4287884e 0x101a0cec3eb05da)) (q (w 0x190a145c8510ca6 0x1df208ec11d04ae 0x306a12bc70712ee 0xa9c462429b916a) (w 0x82e105874e854f 0xab6517809f1471 0xec4302830906ad 0x2ce413f8784856b))))) (q (q (q (q (w 0x2dfc3f742c18366 0x276421542c38c52 0x131426d42c592ea 0x87610e874e858f) (w 0x292164c5d91379 0xe6c04440a589a6 0x269420040898622 0xb462818642859b)) (q (w 0xa20e3c1c70e9d 0x2e2403a402986e2 0xb563e8874e80eb 0xa0a16cc38d0e9d) (w 0x12d42cc42839882 0x6a434680bc85bf 0x6a448a40bd8016 0x1de03b86b685cb))) (q (q (w 0x8c42bb80df1011 0x200c3a742ed8e06 0x77c51b42f5870e 0xbde1c0832b1896) (w 0x19c2182c3830ec9 0x290c12e866d010e 0x7d40058040810f 0x106213855c8017)) (q (w 0x25bc3a781df1975 0xf8c04143079342 0x1e9c20b83068107 0x8c402084a50f7a) (w 0x12943de40418aee 0xbb46228764860f 0xa9a020c041060e 0x77c05585490b8a)))) (q (q (q (w 0xa9e20b831f0fe2 0x10da176c39b0d2d 0x186430d859f09b2 0xbc2183c60b1622) (w 0x37c38142f185d6 0x8c418ac3110682 0x7cc0f182e4863b 0x1dac172c7f90fe6)) (q (w 0xc1c192c72505ee 0xe6460b89e905da 0x7c02c433781da 0x128c085843d0132) (w 0x12cc27180c30a46 0x2644d9870e8133 0x1e6432988510966 0xd0406a825105ca))) (q (q (w 0xcdc18380ed0622 0x1b7c0208577063a 0x8c44948c1713d2 0x194c3ce40998622) (w 0x26cc3b2431d8cb2 0x354259879910a2 0xc4436f82310682 0x28e417a8aa4866f)) (q (w 0xbd43e6433b8faa 0x1914280895f080a 0xc44428833b063a 0x1e64495874f0732) (w 0x1b7c02085d9066e 0x8c41888929182e 0x37c38340998132 0xc7606f86fc85eb))))))) (q (q (w 0x26611880990629 0xc561188c170f9d 0x1042ec864d0c81 0xc5418889290732) (w 0xc44118834105ea 0x1b7c18e80991306 0xbd618882310682 0xc5618880df0681)) (w 0x203437b431d8462 0xcde37881df05ca 0x8c412d86df0dfa 0xcee17a831d0aee)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498431543),(1,38385682434769485039968277),(2,810737553594581141),(5,17282053283478733099583598636134760469),(6,8120705077),(8,139100838666284),(9,217711691915340),(11,468429891416006692),(12,1139505274261413952),(13,8523808833),(14,140200014946461),(16,106115154387097),(17,109959283810407),(18,12953296948),(19,887299843549888613),(20,1139516821147672745),(21,130855306838118),(22,4645147224734983510237807119597701),(24,184665178854596613),(25,66526963572789),(26,4464575989930543996969),(27,184663529318694929),(28,69825498374169),(29,103914385932340),(31,66524815990828),(32,544996034964021289),(33,1121466134257213464),(34,139104060145760),(40,7416460412976784285859),(42,9187509983536232071320),(43,39216871012972908447695060697384878212),(45,102815948365981),(46,139101174456416),(47,1866127774364896639550436046700560),(50,66498890013606731157020820),(51,12147957804),(53,869295344739098744),(56,9335083931726855348381),(58,470474041341872926701439352935),(59,2361403943108284235792),(62,97318323159199),(65,15369535661),(67,17281931571682696752552605157154865170),(68,562985691509088296),(70,563003284097572889),(73,571989591960494106),(76,4464575989379848658985),(79,69827109330999),(80,972877585339023496),(81,1148557006153900191),(82,11419342035484020169942923789689017408664268668949),(84,19647000130797662296588317),(94,257508152820024850473688432661),(96,563006585048506409),(98,1139515171880214681),(99,120959769190533),(101,12282405033),(105,36573806527525414932652068),(107,1947269796109274055199341683015688),(109,32439284260889),(110,1697253590914048327684),(113,83571407331383),(114,69825498456095),(116,77077470451492115837116568),(119,9445881489759759835289),(120,628949711434063261041004249262),(121,125907236061228),(123,48362678154879237913763893),(125,4685909879074010144793),(126,77078318979195461024882713),(127,869278850655256672),(128,104465886879896),(130,109961968525449),(131,563007134804320297),(136,69216648439633404370239492),(139,824258248953856152),(140,103366241132697),(141,10404368998033204142101),(142,77380661164113052417990752),(144,139101174472748),(146,7084369449263758581824),(148,68723839295543),(151,9445881471065981657184),(152,3431225015844542259208),(153,125907571646627),(155,869278850789572704),(157,1031445275443667077),(158,140203637866554),(160,314474552821514189913232580637),(161,6014115999072938770436),(162,4612235510911798190105),(166,8117436684470956949532),(169,1148554809076883639),(170,140754468438060),(171,2109608302914132157939473117839384),(172,572024229395660831),(173,571991241227755547),(175,77075957818478071586668647),(177,299612623073488204626716368928),(178,139100838600748),(180,9445602264933595406487),(185,9445881486459278590055),(186,463901001746030614),(187,727940178971584252433408524322),(192,1148483880039546905),(194,160948225071494450633163087876),(195,1031432075196457013),(198,35736879603729),(199,1139480532834066487),(201,7121289991998452080797),(202,436871705521209361),(204,77378668915751992878637152),(205,31435650401693764931584017),(206,309514026439371797875900268568),(207,9150648035978360823976),(210,4464440851153048338457),(211,1153027620029702297),(212,30239120072723),(213,1153060608666984492),(216,88521223381088),(218,38385571736292293943328789),(219,106113677893728),(220,7969862727489610219665),(221,14966120521),(222,130304744882234),(223,572025878998425655),(224,864779649611399265),(225,10134282313),(226,7084274890716094791777),(227,16979828780),(229,1393944955634237967765460213855209483244052484),(230,633891799004087753092159930464),(231,1148557008569999456),(232,572025878931218482),(233,3837215530447444189222),(235,139101173710892),(237,69825498497046),(242,486445941138989091),(244,623958353606359183964762382368),(251,3837377657284981891077),(256,20771398479256599329133785817098108932),(257,463901001746030617),(259,65289410719601852236898449),(260,99516876611628),(261,125905155678252),(262,1031427680908894356),(263,842272647731814553),(264,423368604092932118),(266,99517144965253),(268,563003285104205849),(270,1058471819668267052),(272,77380587377135108513669273),(273,738679957609734199),(274,8449581673792694198408),(276,869297544702009446),(278,12147990592),(279,1139514070354362426),(282,65289373713508319360090244),(283,37782916796575728408043538),(284,309512213456430212606607917074),(286,842268249416818790),(287,468430992672546863),(288,633902378470212595675856969830),(289,32039854976018702858821636),(291,100616522457190),(292,1153060605378601056),(293,100067035119783),(294,783718705347731559),(295,819750800968704103),(297,3911160153072286081028),(299,9297978751853001187387),(304,69822948196399),(305,106115557187628),(308,6715425547392951681049),(309,8449478081104519176294),(310,37782658510625802031448080),(311,70125076996477583451422869),(312,9408812357928002887837),(313,118479416344720868509450270),(321,824251101859741799),(323,4538444034317209821239),(324,1058452027922145455),(325,9408708776785370882144),(326,68726255214637),(327,1787958192144269316),(329,4612231010613926928420),(331,11342651444),(333,9445854487397878513705),(336,3837377673228370419748),(337,1031434826929086567),(338,106110925651992),(339,69218973071695999326920754),(340,71636086715060426458071173),(341,851283137400242204),(342,1157564205408133175),(346,4686035977114931863578),(347,71333560112250490903896128),(348,8117414164280642871429),(349,140204713123993),(352,7121289991997780926621),(353,140754468774076),(354,125906363687014),(355,3911142141423696576540),(356,1076426838308044873),(358,9445602263833748308112),(360,1153061705091367009),(361,1031429880066416742),(362,1139536614571647020),(363,55528894341140),(364,139100905971756),(365,15369281580),(366,140754602549415),(367,9187528012779423596647),(370,17833685219877211166965784),(374,1144019862696714295),(376,311994441502340580534131171358),(377,14610042008051426533401),(378,45943645721324947253829661),(379,477902285819016984940834529318),(382,100066027544601),(386,139101174472756),(387,4649142517555083460637),(393,1769948742108233732),(394,32439284318233),(398,463903200903503897),(402,2832457369772920524022264781052891700316569624),(405,869294244891959449),(411,3914881405110400313257755135934488),(412,3837386676579804274711),(413,45943645721324947253829640),(415,9445881487010913771623),(417,463904850170945558),(422,136902151053335),(426,905316444572688532),(429,34636696854536),(430,4612172437427270819869),(431,584365431650461100515561529484),(453,1139541010469617722),(462,1121522214451314790),(469,1837537375631974445),(470,1783460091014864912),(473,55529297059885),(474,8707705475438841536675),(477,17046634561),(478,38083524784860919274651664),(479,38083487868852574695440400),(482,106115691405456),(489,140200014823482),(490,29140078239749),(495,6051266209990364848183),(497,15906676909),(500,2398342472200047796249),(508,563003283292266516),(519,3837377684774920298501),(522,9999654962),(525,3837386691973973581859),(529,309521885896230007989437251628),(544,68724644487197),(546,15369576617),(547,131403183644839),(550,4021867644610805334060),(557,1630311),(560,1139541010738053164),(569,139101174464608),(570,465517444485211665817465389188),(573,3542139695506580029456),(575,128108473401384),(576,842272647731814502),(579,114912724066400),(599,14564270176),(601,14563876960),(607,140754199715936),(608,9445854487402106789991),(611,1837537371403755565),(612,10404391531424638001170),(621,3911142140323983622172),(622,106114550341728),(623,14832738400),(624,16980353120),(625,14832345184),(626,139103053258848),(632,1787984580960264210),(636,11954629660636179111940),(637,139100771754153),(638,15369543787),(639,684615869347045405),(640,140202699120736),(641,14966571105),(643,1157564759123951713),(650,810731504199802909),(651,15905824860),(653,8191345279406278180960),(654,9445732885817342558304),(655,9445732885816805687392),(656,9445732883617782431840),(657,9445723876418527690848),(668,463903200232415267),(672,238715522013962265),(678,131407344443495),(680,1139531664620781626),(687,131407277252710),(688,128106528039079),(689,130857454583910),(692,34088820334617),(693,130855172620390),(696,85765866823705),(697,4612172463818771177513),(705,136904835899494),(707,128108473950310),(709,69822948237337),(710,9297978736455878959163),(714,454892702442692633),(717,1117020814115668071),(720,544995485477036105),(721,53330676506655),(747,102265050800153),(749,56825417187137673021595707),(752,68726658211932),(753,140203773485158),(754,140203772993638),(755,109963377836135),(758,4501424438782214946858),(765,129757741654118),(769,9335174025161087656089),(789,9335174027361385980077),(793,4686017986906886234150),(796,1031428780823322797),(805,141304359002208),(807,141304358969440),(808,77682671442750254937022566),(809,141304358510688),(810,140200283398310),(813,141303955857504),(814,1157564759124410465),(815,140754468438112),(816,1157564758855516257),(819,213862125879372),(820,216056316706820),(821,27202085455049552476389380),(822,218255339962372),(824,217706389553168),(825,224852409729028),(831,3219725),(833,215507366297616),(835,35737819275309),(836,837769594772398143),(837,224853215133712),(839,3350805),(840,4697792531),(842,3800358068347996520473),(844,3219739),(845,1058441031329284259),(846,125907571744870),(847,3350811),(849,70123933149690484916396069),(850,103366643785891),(854,3350823),(855,3219755),(858,269902968419188923580549472274),(860,102261359812649),(862,2804229396312455528452),(863,3252549),(866,131403519107230),(868,217710416576588),(869,3837138964855463813125),(870,34088551882774),(871,224307486343244),(875,125907840114851),(876,16980484196),(877,217711691792413),(879,463906499706937385),(880,218256615219229),(882,1139531665762648237),(884,139100906020908),(887,972866590692548753),(901,1067409743314067497),(902,130306155282576),(908,292758717542408217),(909,12214247444),(910,1837537374759501869),(912,1787970838340345860),(915,102266795630628),(921,139102986403884),(923,16711688288),(927,102266795630643),(928,136899466330176),(929,65289373781070560779034777),(932,9445872482560438042777),(933,3556974611),(934,563016480653156393),(936,36573732614434585961635865),(937,140754468773984),(944,37782252619199738525622302),(954,55529297059881),(955,12550840348),(959,136354744041577),(962,869298094726267024),(963,30238717452308),(964,95668317429913),(967,4464440855001540362265),(975,125906632220845),(976,7121285486199331594393),(983,9445872482559699689625),(984,106115422920873),(985,139101174407264),(988,571989591960363043),(989,1765446791144415257),(991,17047224440),(994,1062975417483559014),(995,106115020202024),(996,6241869894),(1001,486445391383207977),(1003,125352446599271),(1004,17114800224),(1006,12148088997),(1009,1153060608599924909),(1011,8389492795),(1012,1153060608667033781),(1013,1153060605781303405),(1015,16980459741),(1016,3691421716),(1017,3959857188),(1019,17181909145),(1020,3959857172),(1022,55528894382121),(1024,55528894382125),(1025,29140413947945),(1026,563003286043754525),(1027,869299194237894807),(1029,9334921798841735159961),(1031,1062977070776623154),(1032,32071479521656558762029357520277798953),(1033,12148048025),(1034,125906229469337),(1036,15905824890),(1038,15369412773),(1039,16980484325),(1041,69825498677280),(1042,309517654655852323745789353988),(1043,12617949353),(1044,15369412756),(1047,139101174407316),(1048,139101174407321),(1049,12550840477),(1050,129757741351061),(1051,16712007833),(1052,869298094726135952),(1053,127558718529717),(1054,12282282136),(1055,3911115109377417396240),(1057,125906699329684),(1058,562999984757383188),(1059,905323041172668552),(1060,990910678432129177),(1062,139101174407337),(1063,141303955062848),(1064,106113677860960),(1066,106115020202148),(1068,125907571646628),(1071,30240126771225),(1072,97318120980524),(1073,136904567234713),(1075,136902687924377),(1076,35738288906269),(1078,106114751733918),(1085,139100771754148),(1086,12148056108),(1087,106114550341785),(1088,11476983940),(1089,125907571605606),(1090,544992186539212836),(1091,30240126828564),(1093,6494042136800291741832),(1094,900812292571865191),(1095,1148547113166618726),(1096,16712007881),(1097,1148547663123529830),(1099,8389361723),(1100,869295343665283174),(1101,69827377799213),(1102,12148088980),(1103,12148088985),(1106,140754199847014),(1108,846776247359135892),(1109,1139510223138218132),(1110,9999654948),(1111,103366643687583),(1112,563005485268443165),(1113,35738087579677),(1114,140754200109158),(1115,106115422937238),(1116,16711753897),(1118,140200686117008),(1120,12148088989),(1121,855784545454309478),(1122,1031445275444060308),(1123,563007134804385837),(1125,100059920687129),(1127,1148521271623278762),(1128,140200283398294),(1129,1153060607593242781),(1130,140754468429981),(1133,125906229469332),(1135,1148510821765619737),(1136,98959737724953),(1137,1783461189653897241),(1138,846779546565206189),(1140,103366241099933),(1141,218256615301124),(1142,12215050385),(1144,1148557008569901229),(1146,102816485318789),(1147,563009330606350377),(1148,8389361715),(1149,1058473471150235812),(1150,69822948237334),(1152,571991241496346666),(1153,653663775507530689626870317060),(1154,8523849836),(1155,16712007879),(1156,1153027620029669533),(1158,136901479964774),(1160,127558718136453),(1161,1031433177661751398),(1162,1254504710997364850692),(1163,4612231010613926993965),(1166,869298094726373530),(1167,563003284903239712),(1168,855786744947376279),(1169,3800484172986323378212),(1170,563009334029361188),(1171,869295344202227814),(1172,463904850171019305),(1173,32439150157865),(1174,77075957818478071653867664),(1175,4612172464368527310884),(1177,12483518615),(1179,104465886945443),(1180,94019519832167),(1181,4686035998005518508057),(1182,328785314934104084),(1183,136900540309606),(1184,3578997135614385790996),(1185,1148547110884655206),(1186,35738288889881),(1187,125906699329705),(1188,53330676416541),(1189,104465886945382),(1190,100616253931622),(1191,140754200109209),(1193,100616253915238),(1194,14966800539),(1195,12617949341),(1196,12617949337),(1197,35737148137504),(1199,106114751766686),(1201,34088551858201),(1202,7010609527556194762855),(1203,1139536611417333862),(1204,99517413482653),(1205,7010586928184062844936),(1206,454893802491289620),(1207,3691421732),(1208,3800475185030400983044),(1209,3837359656632314044433),(1211,35738087776281),(1213,1071984266005733478),(1216,68727664812061),(1217,68725986779165),(1218,1237062),(1220,30238247649288),(1223,563005482315620381),(1224,68725651185684),(1225,842268249215500451),(1226,4464472393944773500953),(1227,8523849820),(1228,563000534513328169),(1229,125352715067437),(1230,1062975417752035430),(1231,139101174407332),(1232,30240126902313),(1234,106115691372688),(1235,562982392571469850),(1236,9445602263832204599433),(1238,12483272827),(1239,55529028624425),(1240,3911115109379162546180),(1241,972877036053012630),(1242,463904850171043881),(1243,1026915276597567525),(1244,139642205069367),(1246,544996034964373577),(1247,125356406538277),(1248,1058450378654703789),(1249,1058450378587480221),(1251,855787295844180131),(1252,486445941139071012),(1254,6308683801),(1255,842272647731814548),(1257,140754468831328),(1258,7121298999746791547040),(1259,7121285486199130292377),(1265,12215083159),(1266,4612122903327317114900),(1268,32439284391977),(1272,35738289020969),(1273,103366241132707),(1275,3800295016303744548899),(1276,436871705521192977),(1277,972865490711093381),(1291,139104127590604),(1292,3911115112128210075664),(1295,29140078370836),(1297,9445602263833748283552),(1300,1139539913710731452),(1301,1135006622973657132),(1303,141304224292990),(1304,141304223744064),(1305,35738087710761),(1306,35738087579673),(1308,141304224292960),(1310,141304223744096),(1312,571992890763747369),(1314,53330676531229),(1315,12752183390),(1317,468400752277348360),(1320,105009870544921),(1321,18740379571077383293370372),(1325,103915996815404),(1326,103915995889692),(1327,35736879570961),(1331,69823350825001),(1333,53332488216599),(1334,481942341511651369),(1342,9445602257236007321757),(1347,29140413816857),(1349,102816485318825),(1359,3726571092053158297625),(1368,56629748228121),(1370,35737349365785),(1371,53330676416537),(1373,12147916837),(1375,3578997142212260896793),(1376,129757943210201),(1377,7969880733091825352837),(1384,9445602261084298027165),(1387,140204444229785),(1392,1031426580322664492),(1394,563003286043729945),(1398,563005482315579421),(1399,4612172464368527310916),(1402,486445941139087396),(1404,855784545655701656),(1407,29139474292761),(1408,53330676359185),(1411,869299194305052705),(1413,468430990994866184),(1415,1783494180103602273),(1416,8389353501),(1417,8389402715),(1419,972883632921452694),(1421,68726725288027),(1426,14646867932857311076356),(1430,34088551882777),(1433,8389484589),(1434,6912983113),(1435,9445602263833278390425),(1436,106114550341789),(1438,468429891147571236),(1439,3557007379),(1442,262470491963585756112791707652),(1449,68725651185700),(1451,140754468479149),(1453,563000534513197081),(1454,563003283292266521),(1457,572010485097168925),(1458,55529028624429),(1459,8389484645),(1460,125906699329699),(1462,97318457319579),(1469,69827377766429),(1476,10403119255),(1477,141303955857534),(1481,16980484140),(1482,141303955308608),(1483,141303955292224),(1484,869297544702009501),(1485,12953493661),(1486,141304224751742),(1487,141303955308668),(1489,125907571744937),(1493,140200014897321),(1495,12148031637),(1501,1783494180103561313),(1505,9445602264933595422877),(1509,106115422937254),(1524,32439150026777),(1531,38388006913699795450445840),(1533,68726255525965),(1536,1067482317055295675),(1541,3911142140323043704859),(1544,30829600855720030204215300),(1545,10604470301),(1547,69822948237350),(1548,140754468577468),(1549,125357748199465),(1550,15905841277),(1553,12214247475),(1559,1153060608667033787),(1560,436884901003075609),(1564,139100771754132),(1565,3837386664484639416328),(1570,15369412761),(1571,14832099453),(1577,1842001386934575125),(1578,58337681405925716353327257),(1580,1139540462862295213),(1588,16980353052),(1591,756693258285949060),(1592,15089675361768039424004),(1593,1026932878649893001),(1600,15705350341),(1606,17181909088),(1607,109959283810345),(1610,990910678767403141),(1613,140204712665245),(1618,11073445941),(1620,3837341646082565283910),(1621,125357748330601),(1628,1148518521636069520),(1634,129757741424773),(1641,309517956961089724291509600300),(1642,436884901003075613),(1657,10134478945),(1660,572025878998687789),(1665,138546988720157),(1673,69825901371465),(1675,102263104741439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c30583ab00ed 0x21434586fd1936 0xbd418e86f10132 0x27a41888929075e) (w 0x962042c33b0dbe 0xc7437e8085066e 0xbd42bb82310dbe 0x21418a8708810b)) (q (w 0xc92042c231182e 0x2641cc8c171306 0x21407685770462 0xbd6188892905da) (w 0x24a417688310ed5 0xbb61188c170622 0x1eb4153c4b7054d 0x7d43a787c3006a))) (q (q (w 0x1f5417687f303da 0x2641888c1705ea 0x1ef2176c0850462 0x1eaa17ac79911e2) (w 0xd417a87c1054e 0x1fcc0f681f50e9e 0xbb404283110dbe 0x462153c0991306)) (q (w 0x4b402f411986fe 0x4241ac829f02f6 0x2f430985a70b3e 0x27dc17882eb005e) (w 0x305c4f4825904b6 0xd0406a8929075e 0x2aec07682310622 0x1e7406481190e9e)))) (q (q (q (w 0x260c36f80410ed2 0xbac1d6405f8aee 0x7bc0f0866d010e 0x2414f4087875e) (w 0xeb42d3859f0cda 0x96c4fb819b05e2 0x13bc070808704b2 0x1042ec864d0c8a)) (q (w 0xe641a08c1713d2 0x2641888929075e 0x1e6417685770462 0xa9c02f86df0e9e) (w 0x1e62004c099010a 0x19345ab40878dbe 0xa9c02f8009010e 0x2617680850132))) (q (q (w 0x211c0178abb04b5 0x1c3c06480350e2e 0xc441a080d505ca 0xbe07685770462) (w 0xbdc3b280ed05c9 0x8c418889290732 0x240438577005e 0x8d2004c099010a)) (q (w 0x1e441c402f9586 0x72a01ac9e301d6 0x187c58881eb03fe 0x135c57685e11322) (w 0x2c4b6405f922e 0x1a3c05d400b8462 0x21e32680ee810b 0x1d3a04cc2210e91))))) (q (q (q (q (w 0x1fdc38140bb84fe 0x2e5c5bd8b8a817b 0x3be0a987ce81c3 0x11d2084ca8b0e9d) (w 0x44c4ea89e3008e 0x12e41cc81b9021a 0x1ac0d782a50186 0x1232096c5f70e06)) (q (w 0x54e290851d08d2 0x1e2c1528ad71371 0x1ac3bc812d06de 0xa92035c5f70e06) (w 0xc442fb83b112c6 0x1e9c5588702825b 0x2e5445c87f7114a 0x3ba096c3e5025a))) (q (q (w 0x323425681db09de 0x1e9c4868427069a 0x76c32d40ef9172 0x243421380ef1716) (w 0x3be45c87a7069a 0x1c6a096c12d0ef2 0x1ec43b280b501de 0x4b43c589090e3e)) (q (w 0x38438f40bd817a 0x2f432d83e500d6 0x218416083fe80d7 0x3861b783e50e9e) (w 0x2e2c32d803900d5 0x1ae0778779017a 0x237c38182bb0f99 0x1ac3cc85f70f7e)))) (q (q (q (w 0xe6c30583de81df 0x1d3c00389930f16 0x231c023826504ce 0x2862b683350142) (w 0x32e40268985021d 0x109c25c80a10ef2 0x24fc3de80ef0f4e 0x20dc2c8889f0eca)) (q (w 0x1efc46f870310ce 0x28603587990bee 0x2ac06183f90e3d 0x193c44f87650142) (w 0x1efc46f87030fee 0x3bc03587990bee 0xce019876480d7 0x1f2c010889f0f32))) (q (q (w 0xe1462a40a180d6 0x43e5b2874e81df 0x354366839901de 0x1f2c0068799162e) (w 0x286050877900d6 0x284096c89d0ec9 0x1e641c2810e8143 0xe6462a410f801a)) (q (w 0x43c400874f0d9a 0x1e6401087790612 0x43406a812d001a 0x1ac3e580a10362) (w 0x11d40b7886c8143 0x1b341cc80ef07fe 0x843bc80d5035e 0x1ac3e5800d0f32)))))) (q (q (q (q (q (w 0x269c34f811a81df 0x43e38d8b13098e 0x194c145812f10d9 0xe641d787cf021e) (w 0x1de409386cd11fa 0x1f2c00687990042 0x1f343a7878b00d6 0x3bc1c4838506de)) (q (w 0x343cc804701aa 0x434089806b0f96 0x343cc81af0372 0x1d92023c06b0f96) (w 0x2843de804711b6 0x341988764808f 0x1d943ee806b0f96 0x28603587cb001a))) (q (q (w 0x2843cc87dd0655 0x89c213891281df 0x79c48a81a90d22 0x1e9c21587bd03f2) (w 0x1c6c25b8801063e 0xc2402380ed024e 0x843bc80ef0eca 0x4da087c0a10f32)) (q (w 0x40c02688bd0cba 0x315459b839901ee 0x43c3a78861070a 0x1ac30a80ef0eca) (w 0x843bc81af008e 0x1de2023c0a10f32 0x1f2c01080ef831e 0xe2404387cf00d6)))) (q (q (q (w 0x11c3e680a10f32 0x52c0b8886c81ef 0x28e427287af0806 0x11c3e6838901ee) (w 0x30c0508799035e 0x2860068798808f 0x7e463840f78eca 0xc7c3fc84c703ce)) (q (w 0x314c38e82368207 0x2c4c19081e7015e 0x2cb2087c309063e 0xf3c5e1411b8732) (w 0x1e645188b390712 0xec4ab412d8c5e 0x1854096800d0eca 0x1de2096c06b0f96))) (q (q (w 0x20cc00e878b0112 0x1f34116801d84a2 0x15c3de4089825a 0x16c435a82b716ce) (w 0x1f9c589874b09a6 0x3843c587f3112e 0x343cc82f90e9e 0x11c381806b0f96)) (q (w 0x182c496878a80af 0x6cc08781450ef2 0x1e640db812d0f9a 0x1f2c0448765001a) (w 0x384023870300d6 0x1e6459c83cf06de 0x1f2c0448765001a 0xe1402b412f80d6))))) (q (q (q (q (w 0x1e2c30581450e9e 0x6dc0d983cf025e 0x1d9400687991672 0x1f2c09687cd0112) (w 0x15e023870300d6 0x1a419080ab0bb5 0xf3445e87650e7e 0x21841c283ff11d2)) (q (w 0xd4c1f280570e9e 0x226185810280af 0x1c0c47481038eca 0x269a096c057008e) (w 0x186c2db85bf1816 0x1c0a097c60b0fce 0x4b41c080470206 0x15e64d87cd00ae))) (q (q (w 0x1d94070810f0ef1 0xdbc1e381930ca6 0x15c3c589091066 0x11c3818c9b0f9a) (w 0x7401d88e880af 0x15c3cc800d0eca 0x1e2a00ec06b0f96 0xee38d8b990ff2)) (q (w 0xffc0a880691349 0xf943a78861070a 0x52c08a809280af 0x1d3c02b83850ef2) (w 0x138c3e78127025e 0x7430a865d036e 0x38601d80ab00d6 0x47c436811b07fd)))) (q (q (q (w 0xdbc0c9814b0ef2 0xec05580e10f16 0x1c0c32e84e3036e 0x1ac00e8615008e) (w 0x1d3c4308a7c8077 0xf9409381b7025e 0x38601d89090f16 0x24c0ad87b90cd5)) (q (w 0xc8405780b70762 0x2b4402b40938616 0x24c04487790e9e 0x2c4c4cb80ab0996) (w 0xc2c070831f0642 0x49c01d89090f16 0x11c381801d0f9e 0xe6408080568077))) (q (q (w 0xc7c055800309d6 0x1ef41d9830b0642 0x1f3c01d87cd00e2 0x1f340778047003a) (w 0x1f2c00e87cf0076 0xe241f2822f00d6 0x18a2001c03b0f9a 0xe240018a3909ca)) (q (w 0xe012803b0f9a 0x1e6400688c10ec9 0xe03587cb0006 0x1e6400680cb0ec9) (w 0x1e2c465806b0f96 0x3414b401d8f32 0x9603587cb0f32 0x76012801d0e05))))))) (q (q (q (q (q (q (w 0x194c1e68bab0239 0x1e2c1888320804b 0x138451c81cc8077 0xad2023c8510966) (w 0x22f43e788970256 0x26a41ca82fb080e 0x12cc0dc831b0f16 0x3fc02387cd026e)) (q (w 0x2d4381885106aa 0xec05580030e3e 0x23f43e74047803a 0x4dc06a80470ca6) (w 0xec05580b50e06 0x1e2c00e80030e3e 0x236c1ef8bae8077 0xec414687bd042e))) (q (q (w 0x1f3430586530f9e 0xdfc3a7878b109a 0x7401d8765104e 0x147c3868548808f) (w 0x14040a9849d093e 0x15e203886d0602 0xfec26e81051115 0x15c1cc83de80e3)) (q (w 0x216411187cf00e2 0x1f343058827175e 0x11c3c5801d109a 0x236c01d8765042e) (w 0x1ef2023c03b0eca 0xdfc3a78047051a 0x7442687cd104e 0xee3c5803b0eca)))) (q (q (q (w 0x8400180510009 0xc2eb4005803a 0xec3bc80210e06 0x145d78765003a) (w 0x15c2002c03b0ef2 0x7401087030006 0x109c0bb40478f16 0x1ab413581c90be6)) (q (w 0x184430d84d10e3a 0x1d3c4cd80030e3e 0x15b448282510f8e 0x1e2c010823b04de) (w 0xca442687cd0f9e 0x11c3b28baf104e 0x1400e87a7004a 0x18ca028c03b0ef2))) (q (q (w 0x14413089010466 0x9ac0ee86ad04ea 0x1344482899b0e3a 0x1d3c0e4823b0c36) (w 0x209c5d783290f9a 0x11c3b2884d0f8e 0x1e9c01287cf0c22 0xc38f8251000a)) (q (w 0x1de403587cb0f16 0x1ef2002c01d0076 0x1f343a780519136 0x1d9441787c711b6) (w 0x1f3c0028251008e 0x7401d8779004a 0xee4c187cc800b 0x1c7c002801d109a))))) (q (q (q (q (w 0x902023c78b0006 0x1d3c1d987bd08fe 0x944043864d070e 0x11c3b2878b003a) (w 0x1f3c1d8800080af 0x260c3e680570003 0x1e2c00280030e3e 0x15c543870280af)) (q (w 0x1e2c18580030e3e 0x240a02bc0470eca 0x1e9c27c8575084e 0x19a442c86c10cf2) (w 0x77c0f387bd0ce6 0x1fcc1d980b10172 0xc38f82510fe2 0x1f2c02387650f16))) (q (q (w 0x21c1c3874f00d6 0x14000801d0e06 0x1c7c01d80570f16 0x217c002878b0006) (w 0x11c3b280030e3e 0xf3405182d08003 0x3ec3e687cf1462 0x1de4010870316ba)) (q (w 0x1402387650002 0xc38f801d07ca 0x1627d87648003 0x403587cb001a) (w 0x1d9407d8a2e8077 0x1741c5884d185e 0xdc41a980030e3e 0x11e000803b0f32)))) (q (q (q (w 0x3b4074863901f9 0xe9c49b877880af 0xe6400080570f9e 0x1c61da874e80af) (w 0x15e023805707d9 0x15e02b8baf11b5 0x21e3cc836b128d 0x1c6a02bc00100ae)) (q (w 0xc38f80b5004a 0x1ac3e5800d0f32 0x136418682388113 0x265c1908b3f09a2) (w 0x2d45ae80890f9e 0x1f34001871f0eca 0x940784089808e 0xabc13f871b0782))) (q (q (w 0x2d45ae8353037a 0xdb43e680030e3e 0x1f2c3b2800d0f32 0x2184109800100d6) (w 0x1d9400680890e9e 0x96023806b0f96 0x9402b8189010d 0x9600080030e3e)) (q (w 0xbf202bc0b50e35 0x1ec400040878006 0x187c22e87208113 0x266c0fe85350db6) (w 0xdcc3a7829303d2 0x2243cc8189104e 0x1f3400080030e3e 0x1ac3e587d7008e)))))) (q (q (q (q (q (w 0x24e01287bd0a4a 0x1f3c329833f010d 0xb5c3a7836d16ba 0x1f3401287bd016a) (w 0x1e64001871f008e 0x1f2c0498765001a 0x1ad2043c00100d6 0xc3c2dc85b3108a)) (q (w 0x21c0e8890515da 0x24c3b280b505ae 0x11c3e680250f7a 0x17d2012c0030e3e) (w 0x2c444cb84d912e2 0x18143f880b10172 0x1de418480030e3e 0x1f2c00687990042))) (q (q (w 0x11e012870300d6 0x12cc42886530399 0x21b2043c4cb09ae 0x194c145804d02e6) (w 0xf1c012870301fe 0xa3c009404d8002 0x2c1c48f40938b7e 0x1d3c430844d06da)) (q (w 0x186c303804d0126 0x2c400083c71622 0xa8c04387a70172 0x11c3e787bd0156) (w 0x1ac3e5800d0f32 0xc38f80250e06 0x1c0c01087790fe2 0x1f2c0068799004a)))) (q (q (q (w 0x2184145404d80d6 0xf1c02685bb00be 0x1c7c12880470f9e 0x343cc80010006) (w 0x94381806b0f96 0x21e1078000809b 0x21c3a788151335 0x94381804d0eca)) (q (w 0x940648702809b 0x1c0a043c2050662 0x1a051c025042a 0x1f3a043c0a3010e) (w 0x17c02380a38ca6 0xc38f82510f7a 0x21c3b2800d0f32 0x442023c06b0f96))) (q (q (w 0x11c3f880b10172 0x134000874f034e 0x843bc80030e3e 0x21c3b2800d0f32) (w 0x94381806b0f96 0x134001871f06ba 0x343cc80210ef2 0x1ac3e580870eca)) (q (w 0x262023c0250e06 0x1de403587cb055a 0x343cc80010052 0x1c0c014c06b0f96) (w 0x1402387cd004a 0x1600080470f9a 0x16c43de847f101d 0x14128861903a2))))) (q (q (q (q (w 0x14c35140258c0a 0x1f2c00687bd1956 0x92023c56d00d6 0x1e6401087790612) (w 0x1f3c03587cb001a 0x2d9c1008824804b 0x1ef40238b6503d6 0x1fc405c8b3f04a2)) (q (w 0x1de45888309063e 0x1f2c00687990042 0x1c7c01487cd00d6 0xc7c0ef87c50006) (w 0x843bc8309000a 0x1f34012813d0f32 0x1ac3e5800d0052 0x9614b800106a6))) (q (q (w 0x2014c3d71295 0x15c381404789f6 0x1e641148025009b 0x1d9400080050076) (w 0xee001871f008e 0x1f3a023c48101f9 0x419a8047037e 0x1d9401d87cd000a)) (q (w 0x1c0c03587cb001a 0xb4c0284047804a 0xa454587cf0e9e 0x343b280470ef2) (w 0x1f34002800107ca 0xa603587cb0076 0x238401480890f31 0x8a43bc80030e3e)))) (q (q (q (w 0x400280290f32 0x1862000c0250e06 0xf40d2825d0532 0x161e089648007) (w 0xa614a87e704f5 0x1d3a01dc37f0e9d 0xe143a7404786f2 0x14e17f874e80a3)) (q (w 0x1d3a02bc21f0e9d 0xdcc3a7405f8436 0x21e148839480d7 0x1d3a044c35f0e9d) (w 0x173c3a74099855e 0x32e2e6874e815f 0x1d3a037c06f0e9d 0xac43a740e18566))) (q (q (w 0x3be148830281d3 0x1d3a039c29100e5 0xa043a740f18722 0x1b6036874e81fb) (w 0x1d3a080c2910ba5 0x171c3a741038b8a 0x44614885d4820b 0x1d3a08ac2850e9d)) (q (w 0x1a43a7411b84fa 0x476455874e80d3 0x1d3a095c8e50e9d 0x270c3a7412d8c56) (w 0x4de4e0874e825f 0x1d3a09ec9d70e9d 0xaa43a7414592be 0x56e14889b682a7)))))))) (q (q (q (q (q (q (q (w 0x1d3a0b7ca230e9d 0x1b5c3a7417190aa 0x5de4e3874e82e7 0x1d3a0c7c9690e9d) (w 0x16c3a7419387c6 0x66e3cf874e80b7 0x1d3a0d3c9670e9d 0xa4422341a998b2)) (q (w 0x6e647d874e8363 0x1d3a0e4c8a90e9d 0x20443a741cb8d36 0x76e15c874e83a3) (w 0x1d3a0f0c80b0e9d 0x8f43a741e78fc6 0x7ae4f9874e83d3 0x1d3a0f7c99d0e9d))) (q (q (w 0x23d43a741f98d4a 0x1f6148807c83fb 0x1d3a016c02d0e9d 0x1b943a741ff998a) (w 0x8164e7874e8403 0x1d3a00cc2910031 0x2d5c3a7420f84e2 0x20e041874e8427)) (q (w 0x1efa08cc1190e9d 0x1a10ac5f70cb6 0x197a10dc1fd03f2 0x854646421f85b2) (w 0x17c00342158fb2 0x7260e483330443 0x95a111cab10f55 0xb640aa42298c92)))) (q (q (q (w 0x19c1148257045b 0x86e035821a8453 0x8a6114822f8f16 0x8ce0038baf1929) (w 0x2ebc02f8a5d0665 0x25dc3b84235800e 0x8ee03581f88473 0x1bc411d89770f15)) (q (w 0x8240c787111026 0x260c10a4209846a 0x82611782090452 0x63e38f818f0469) (w 0x8a6068894d000d 0x82443e88130662 0x1e2c46587028413 0x1df41118706845f))) (q (q (w 0xf94084801c8447 0xb741268330803b 0x1fdc2ff883d092a 0x8d606781c88213) (w 0x424117423b94b6 0x8243fb801d0436 0x42626b871e803b 0x2e7a104c897042a)) (q (w 0x1e2c10485f70036 0x7611d801d0436 0x17e068805f0665 0xb6402f811d000d) (w 0xb640b2c16500bf 0x7ae0f582208413 0x7600e85f70775 0x21f400e81710f31))))) (q (q (q (q (w 0x8560008738803b 0x3a649c824d01d1 0x11c1b18b8902bd 0x2fec009415f87ae) (w 0x1142009c4f11776 0x1d2c009412f825e 0x225c05287f28027 0x29618587e70c16)) (q (w 0x2ccc1478093161d 0x2b407a4093846e 0x22c24240d981b2 0x3ce10580f28117) (w 0x8be0f885bb125d 0x12fa11bc9270279 0xc3418f423b8c9e 0xb9c61d423d83c6))) (q (q (w 0x93606481c88483 0x7a610281e9175d 0x274a12bc06b0391 0x115c65442598c96) (w 0x1a12ec7c909b6 0x28d40c2426182ee 0x1fcc0f981e31466 0x1c60388bae830b)) (q (w 0x24a0f1c07b040d 0x262049c74b07aa 0x98c07e878500a6 0x3f651c89d28133) (w 0x1c7a02fc0c900bd 0x8d438f41b7836e 0x81e05581c883e7 0x21fa067c0cf0e3d)))) (q (q (q (w 0x4ae09e82630256 0x77211ac42704b9 0x1a08dc2450236 0x138c38f424580b6) (w 0x484517815484bb 0x99646a871e82ab 0x1c7a133c05b0e3d 0x14438f40118022)) (q (w 0x9ae061871e80a3 0x9be26584d70946 0x3ac0a487a11265 0x16403c8097011e) (w 0x44c00f8837087e 0x42406181af162e 0x1f3c4cb84cb04de 0x1fdc30a8507004a))) (q (q (w 0x6c42787f6803f 0x12e43e7801f0bee 0x17dc00d8740803f 0x1e6200fc01f0f9e) (w 0x5fc0ce40258036 0x16634383ed128a 0x1d82047c41701e5 0xe941f88b110882)) (q (w 0x6c3cd405980b2 0x5fe17487988213 0x2bd20cec2ad0ef1 0x56c393427183f6) (w 0x149c2da853682b7 0x9ee296841a84eb 0x1fe213ec48708a1 0x22620dac309036a)))))) (q (q (q (q (q (w 0xa06493827f93f6 0x1f32142c09f0ef9 0x15e43d3428b8db2 0x92e12585ae851b) (w 0x220a147c10303fd 0xdac600429185b6 0xa5e5cd871e852b 0xa720a8c1510e3d)) (q (w 0xc5c0f281d504aa 0x7560f8852904ee 0x6605a80190e3d 0x7a0f2c1c70e3d) (w 0xf9407b425595ae 0xa6608a85ae84ef 0x90a14ec509058d 0x90e5888b6717f6))) (q (q (w 0x1e2a14fc0bb119d 0x1c7c3ba84e111a6 0xa9e14e84a8854b 0x1c7a154c3750e3d) (w 0x5a41a542ad808e 0x2e45a241698692 0xb602b802c855f 0x80202bc1db000d)) (q (w 0x19243e5420189ce 0xfc00d82b18f9e 0x80422881050356 0x2fa4381403f8dd2) (w 0xfc0e3878b0e3e 0x912082c0ed007f 0x1f2a0d5c71f019a 0x115423d41c7801a)))) (q (q (q (w 0xace3ec87ce8403 0x71e006801b038e 0x287c3c58b5d0355 0x3400d87cf0302) (w 0x6ae05587f90156 0xc9c0ef839d137d 0x6ae0d581c6856b 0x94418d82b50f95)) (q (w 0x3400d87cf0302 0x1c7c0af871a856b 0x94407682b516ba 0x6c3e78181143e) (w 0x1f2a0afc00d0f16 0x6c0af82b58566 0x30c40c0415f801a 0xade006801b0f9e))) (q (q (w 0x2260448479025d 0x2240a98a5106c1 0x22bc0e28095013a 0x1b40ed814f16da) (w 0x16c07683e5000e 0x2d438f8047053e 0x3400d87cf0f16 0x57c0e381ab056e)) (q (w 0x3841708ab68113 0x454003806d0a2e 0x1144265804700b6 0x224618809589d2) (w 0x57c05a871f038e 0x6c3e781810f16 0x6140c04089801a 0x224006801b0f9e))))) (q (q (q (q (w 0x14fc44088928113 0x2762108943111e 0x71a097c2b7038d 0x1ef4009c7cd0026) (w 0x1f340448c81029f 0x3a416d81ca82a7 0x10ac04e8c310326 0x71c0c08251000e)) (q (w 0x1084006801b0f9e 0x1ec3e68089082e 0x3b40e280910136 0x53c0a981c707ca) (w 0x11c08a836480f7 0x225c66987e68123 0x4bc048878b1626 0x4c3de8c810b3a))) (q (q (w 0x70403d816b02ce 0x71c04480ed07ca 0x14bc22640138f9a 0x225c26987e71626) (w 0x60203dc1c70f9a 0x3400d87cf0eea 0x1ef427e807a8123 0x1ee3e680890122)) (q (w 0x11c02d809500ad 0x71c3e6807b0f16 0x2d7438f40138026 0x1f340e3812f0026) (w 0x4144ad81808027 0x3400d87cf0026 0x2bfc1524047832e 0x60408281ed0f7a)))) (q (q (q (w 0x1f3c00980470c96 0x285a02bc00d0036 0x11c12c8057039e 0x3400d87cf0026) (w 0x1fdc009c703001b 0x17dc02187cf0c92 0x1a40a44047801a 0x16e11d87ce80af)) (q (w 0x4c00685f70086 0x160c41b801280f7 0x24611383d28113 0x195446889391241) (w 0x1fa04ac20f07ae 0x46c073878900ae 0x1c7c003802f1266 0x135c13780ab0276))) (q (q (w 0x225c0ef87f90996 0x12e404a878b0fe6 0x43e6808910c6 0x10c3e7807b008e) (w 0xbe00985f7001a 0x7b40e987f30121 0x1f3c431828d005e 0x17dc009800d0086)) (q (w 0x912017c089042a 0xb600080c3005a 0x29141d183a50151 0xf94016871f0322) (w 0xbc3bc89a10026 0x1e2a016c07b042a 0xbc3bc802d0dbe 0x2122016c2150112))))))) (q (q (q (q (q (q (w 0x37c108402f8966 0x7600e87ca8087 0x1dfa023c001137d 0xaec00f40578002) (w 0x7e11d801e80f7 0x46a044c52f0515 0x15f410a40918416 0x2661058098812b)) (q (w 0x9e204dc00d01f5 0x56413940298052 0x2a61eb87ce813b 0x1f3a061c3cd0f9d) (w 0x17943e740e9878e 0x4161e787ce81f7 0x1f3a08ac3d10f9d 0xf643e7411b87b6))) (q (q (w 0x5262f187ce825f 0x1f3a0a7c5010f9d 0x19043e741538c8a 0x57e32187ce82b3) (w 0x1f3a0b3c63f0f9d 0x18bc282416b8c8e 0x61631785ea8303 0x19820d5c62f0cb9)) (q (w 0x4fc38f41c18c5e 0x47e08f871e827f 0x1c7a0e2c4e90e3d 0xe0438f406f80de) (w 0x73e1c4871e838f 0x1c7a0e9c38f0e3d 0x6bc38f41db86de 0x6b60d6871e835f)))) (q (q (q (w 0x1c7a0d9c1b30e3d 0x2fc38f40cd819a 0x1b6036871e817f 0x1c7a034c0690e3d) (w 0x68438f41a38346 0x83e272871e8343 0x1c7a078c0f10e3d 0x51c38f414b8296)) (q (w 0x48e0938122828f 0xcb2043c127010d 0x52401541278506 0x12405f81128057) (w 0x2fe28181668093 0x6a2108cc690c51 0x2a40b5422788c2 0x8ee055898882d7))) (q (q (w 0x916135825d0945 0x1a12cc0a902b1 0x1a40a840cd819a 0x9ce0e7821084df) (w 0x1354030840d08c9 0x24ac37d40618b7a 0x56213cc6f30dee 0x30c0af42838186)) (q (w 0x454082807e8517 0xa560748294851b 0x24f202bc5f700ad 0xa7e05580cf0312) (w 0x1e2a152c177175d 0x17c1bb82151482 0x18a202fc0c9065e 0xae663482b78382))))) (q (q (q (q (w 0x74c15dc7190429 0xb0602f870305b2 0x65c41184cb056d 0x17c38185f707ca) (w 0xade00d87cd0582 0xccc2518095004d 0x256c10a4027819e 0x9c15d8164858f)) (q (w 0x6c3de805f0e06 0x1142d884e1095e 0x9e3e682b70582 0x1160e980cf065d) (w 0x69202fc2a50409 0x1c0a0b2c03d12d6 0x882102c0c9053e 0xaec1bb836103b2))) (q (q (w 0x31438183770666 0x88602283991a2e 0x58c07a80d51185 0x5dc4ad87310e6a) (w 0x62411080ab175e 0x345c1bb80c50e06 0x1141d383990036 0x1a241028c38818b)) (q (w 0x406287710e56 0x31601387cd074e 0x7220b1c24d0e05 0x27c416c87a7040a) (w 0x31401387cd042a 0x31622a89b0804f 0x9e00d802704ed 0x101a102c0bb06c1)))) (q (q (q (w 0x3ba110c0c30146 0x3be0ac840701f6 0x3ee0a4824b0ad5 0x1de2125c00d0ec9) (w 0x16343c641298252 0x4a6094878a849b 0x96a030c47d00c1 0x19b4213822b04f6)) (q (w 0x17e035805e84b7 0x143a13bc18b1045 0x1a403f427b8316 0xab408f8362853f) (w 0xade0368006854b 0xa92097c12f0409 0x2e74313411b8236 0xa960d88348840b))) (q (q (w 0x59c0ac81150a05 0xb0632b87e882cf 0x68c0d981450599 0x30c0b4416f82de) (w 0x20e408f807e82d3 0x7140378150823f 0xb360a4845080df 0x5620f1c4b703c5)) (q (w 0x53c0a242d181d2 0xada169c15f080a 0x5120fcc15103f2 0xade2048403022a) (w 0xb5e5c58051035e 0x68c16ec12f00fd 0x1440b742e58366 0xbae054813682df)))))) (q (q (q (q (q (w 0x68403f82ad025d 0x53c07541a1835a 0x6b6054834881d7 0xfc2176cb8b129d) (w 0x7c3e5415782ae 0x4bc14f8150803f 0x63c07b412f8236 0xba40ab429f803e)) (q (w 0xa7c04a821503e2 0x3b43de801f0f32 0x83c0e98628812b 0x4c3b240ed947a) (w 0x74e3cc818f02af 0x74a107c18f0ec9 0xba43a84095812a 0x3dc07687cc83a7))) (q (q (w 0x1ef404a82b50e9a 0xa941b44095842a 0x1f2a076c2590152 0x304c076405b80b6) (w 0xa7e4c7875681db 0x187a152c0f700b5 0x21f2178c4d90b72 0xa940648331020e)) (q (w 0x16e3de805b0afa 0x1f32152c0f7003d 0x7c429e405b80b6 0xbc2d88b930816) (w 0x16c51e84e113a6 0x1ef400f82a50afa 0x28cc588826c803f 0xbc437d818d1166)))) (q (q (q (w 0x20fa017c7bd0436 0x18641cf85b31622 0xbbc30582f107da 0x86c3c58ab505ce) (w 0x55c01781890f7a 0x41c3cc801f012a 0xbe3de82b50afa 0x1f3202dc21b0251)) (q (w 0x87c3e64107947a 0x7c017879902ae 0x1ac0fe82608437 0xbc083821a80d7) (w 0x14f40ea86bc83fb 0x74c01880d90542 0xba40f8857d0312 0x9244e9878b0b62))) (q (q (w 0x41c3de87030f9a 0x55c01782b503fa 0x7e04a8799003e 0x852017cb11055d) (w 0x46c16e401f803e 0x4c3cc4095855a 0x41e55881e88027 0x6dc02880a3056d)) (q (w 0x7c0518c8c8237 0x119c21e8c7283a7 0x9ac122852301fe 0x75612e81b70966) (w 0x26220e9c1d30f95 0x5e2098c0df0262 0xec0b44179829e 0x3be14680ee83d3))))) (q (q (q (q (w 0x214425988ed1365 0x21c03e80ec83fb 0x214406184070806 0x53c609407d8146) (w 0x28c1b5815f06c6 0x137c02082cc810f 0x3b60a9851d0bb2 0x1ef410dc9af0ec9)) (q (w 0x214415b421f842a 0x87c381803b0146 0x5240ac421f803e 0x1d92130c4510493) (w 0xa34463833503fa 0x1ef40e9857d003e 0x231a0fec21f0e06 0x3ac4d9426d8afa))) (q (q (w 0xcd4051876501da 0x9b4259801f10a2 0x7f438181d30f7a 0x3ae3e68215043e) (w 0x101a076c0c30ef1 0x2144051814f028a 0x7f4145877883fb 0x7f600f80ed0146)) (q (w 0x87e0db80510809 0x7f607581fd0e05 0x3b607580ed003d 0x75600f80a303a9) (w 0x1fc04b80c901fd 0xd241a582cf01ce 0x7543bc807d080e 0x7f407580a301da)))) (q (q (q (w 0x25e381801f10a2 0x27a403b81f714a5 0xf943c5831101b6 0x20407483990afa) (w 0x1ef400f8779051a 0x7d405a888680ef 0x2ac3c34081843e 0x2043b2803b0392)) (q (w 0x53c0a2840702f6 0x1dc0af87790146 0x1de3de801f0146 0x51410f81f515fd) (w 0x1dc05180c3029e 0x1ef400f81d3012e 0x25c03b81e90eca 0xa2c00f80a303a6))) (q (q (w 0x74c00f80a300ee 0x1de203bc215012e 0x16ec4e4808192c6 0x30c1cc81f10afa) (w 0x13bc4e6877881b7 0x1ef405180db02be 0x13bc52340eb803e 0x3ac3de801f01b6)) (q (w 0xa2c0e9809700ee 0x74c00f80a301d6 0x1f3410a8077012e 0x16a408040778002) (w 0x197a04bc6271832 0x36e03b801f0146 0x36a075c5b104e1 0x3ac03b801f060a))))))))) (q (q (q (q (q (q (q (q (w 0x4840e9805701fa 0x7c03b87bd01b6 0x1d944d78778803f 0x684377809480ef) (w 0x15b4463898f04ce 0x1ef43e584b90c02 0x36e3de87650d72 0x5436784d70109)) (q (w 0x2cf4589830f11f2 0x16cc2dc87fd064e 0x562be81f5124a 0xbac042c06f08a1) (w 0x3ae13582ab0342 0x279409c800f0485 0x2fec173883f02ba 0x2c442f083f11602))) (q (q (w 0x3e26b8191148a 0x2c4c51985a3107d 0x1d645808b6717f6 0x543a6800f01d6) (w 0x55c00f87bd01b6 0x3e3cc87bd00ee 0xaa200ac7e70f15 0x742dd80151162)) (q (w 0x324197801f0f7a 0x1d340334015801e 0x1c0c00787bd002a 0x83a007c2150f9a) (w 0x5600f8c31001a 0x144c2f080c515dd 0x543cc40679636 0x23400f4015801e)))) (q (q (q (w 0x1f340078799002a 0x684097400f842a 0x1de0a48298802b 0x1f2a062c03f0ded) (w 0x314019800f00f6 0x1ee0078799003e 0x3c03d82d902c5 0xac413286b880f7)) (q (w 0xcc3de800f0eca 0x7c4a48799003e 0x1143cc807b05d2 0x1e6403d8cd5001e) (w 0x2a7c3d3407b803e 0x7c417485ff096a 0x343b282b1045a 0x3c3cc87cb0f7a))) (q (q (w 0x82401940c580f6 0x314007801f0f32 0x3c6188798801f 0x3e10a801f00f6) (w 0x114200ac26b0029 0xaa4197407b838a 0x36e12a87ca818b 0x1f32075ca2f04e5)) (q (w 0xbb43e540ed918e 0x7c42b7801681ff 0x85421887650f7a 0x256207fc00f01fe) (w 0x78c1464101838e 0xe0c49182e10802 0xe0c0b48779145e 0x3043e6412f945e))))) (q (q (q (q (w 0x1ef410a81f1025e 0x3a060c0ff001e 0x1fac0ad40ff81b6 0x1ef40078a2f0fa6) (w 0x17644de87a6825f 0x304292812f0506 0x1d943de800f145e 0x15ca060c0ff042a)) (q (w 0x854097c7cd0b76 0x4e414987688273 0x30409cc21503e2 0x3a060c7bd01fe) (w 0x1302060c0c11062 0x1f320abc00f1716 0x55c3e5815b8526 0x30410a825103e2))) (q (q (w 0x5b436240c18f7a 0xb440af84030802 0x25920abc0e903b6 0x58e074815d83b6) (w 0x73c3e5870b0409 0x3c10a87650f7a 0x5ee2a0870282d3 0x3040b481918eca)) (q (w 0x1d9410a812f042a 0x6400b412f8f7a 0x1c0c0f8856f064e 0x3c06083e50f7a) (w 0x6609782150eca 0x3061de83130d05 0x1ef409780190271 0x17f416f85fe8033)))) (q (q (q (w 0x4be10a82510f96 0x85209cc1b30519 0x28bc3f485b10fa6 0x6600c800f0f7a) (w 0x71c20081390811 0x4bc5c587ca8273 0x7c40ad412f801e 0x1ef400c812f042a)) (q (w 0x2fe08a80be8033 0x5aa08ac0eb001d 0x3b2097c5030362 0x1f2c5c587bd0536) (w 0x643b28215022a 0x5ec10a4115801e 0x45607f8765022a 0x1fbc1248149017d))) (q (q (w 0x7c57a85b10c4a 0x15c51787bd03f6 0x2fe08a8019001e 0x45410a857d01d9) (w 0x2fe3b280bf0f7a 0x28bc1c1809702cd 0x2fc007801f0f9a 0x4e4170825e812f)) (q (w 0x45426b822e822b 0x22d42b687a7007a 0x25c3e58b8b0bfa 0x3c00f80ff0e06) (w 0x8540f880bf0032 0x1d3410a40198f7a 0x6600c80970f7a 0x1f3400c8155001d)))))) (q (q (q (q (q (w 0x2fe01d81f2812f 0xb9208ac0530129 0x14407483ff00a2 0x3fe07f87028273) (w 0x7d42be80d30015 0x1bc03b84508017 0x1de413581bd0016 0x6bc1f2878b027a)) (q (w 0x2e0fa87f300a2 0x2c37d81150271 0x2d4a005c1f50fe6 0x1d940fa800b09ae) (w 0x7c3de821501fe 0x2e04b8019001e 0x14e02980950f15 0x4e204ac13f06c9))) (q (q (w 0x7d43f9878b00a6 0x1ef400c800f042a 0x8540fa832680a7 0x2c02980b50f7a) (w 0x2fc007400b8eca 0x1c0a029c0190016 0x3c00c800b0232 0x6400e800a817f)) (q (w 0x34e43e8170803b 0x18c09a80a70991 0x120c369867f0d32 0x3d453580670b72) (w 0x225c018894113f2 0x8640c5880509ae 0x14c01d82070afa 0x2c05f8215003a)))) (q (q (q (w 0x7c0078019012e 0x2e5c108400b8f7a 0x1e643e681cf0f96 0x306a007c00b0036) (w 0x1854076856d1122 0x85400787cb0f7a 0x9540bd400f8eca 0x6c3cc87cb042a)) (q (w 0x3e00787650016 0x6600580270f31 0x760e78c690aa1 0x9c49580190f9a) (w 0x73c23940198016 0x6410a401f8f9a 0x14e13682148033 0x1d9400787bd0032))) (q (q (w 0x13cc267809c8033 0x9d405c82af0cd2 0x2cfc11e85f1064e 0x85400b80611006) (w 0x7ec007800b00ae 0x1c0a02bc0190f7a 0x15c3b240618136 0x18e4d0877880af)) (q (w 0xdc435c4067842a 0x25e51c82150332 0x13843a181810a39 0x28e403380970966) (w 0x21443de80010f9a 0x15c00580270f32 0x3e3de800f00a6 0x643de85950e05))))) (q (q (q (q (w 0x1e62007c765001e 0x66005801b01b6 0x14e3de889b0015 0x2c00d82970f31) (w 0x49c1144057801e 0x6f42c58779105e 0x43e683830582 0x6c3cc800f0f96)) (q (w 0x2dec00c87030016 0x1be200cc00b00ae 0x8ac592401b81c6 0x1b244d881a51282) (w 0x29b43e988850b7a 0x2c5b180310afa 0x15e3de81f10316 0x1e643e68831001d))) (q (q (w 0x1de204bc00b004e 0x33c417409d813e 0x2fe04f800a814f 0x2ebc07a80d512a5) (w 0x2fc3bc882f0156 0x1c0c053818b00ae 0x9c3e68799012e 0x3c00c82150016)) (q (w 0x1ecc3e6401980a6 0x2c013879900af 0x3e00c800f012f 0x3a00cc7370f95) (w 0x9bc1e2400f80a6 0x1dbc2c5878080a7 0x29c3448944814f 0xaf447582f2817f)))) (q (q (q (w 0x1e3c0d2893d081e 0x15f40fa85f3001e 0x1ef40fa83230f7a 0x3b60eb87cc81c7) (w 0x20438140ff801e 0x14461183ff0732 0x1fcc007814d036e 0x3fc4c7825d03ea)) (q (w 0x212040c7bd042a 0x4dc3d380e30156 0x3c02882150782 0x204381878b036e) (w 0x3fc4c781f50fe6 0x5a040c7bd042a 0x15f40fa80810862 0x63a00bc2150f7a))) (q (q (w 0x5c3b24081801e 0x2060408764802f 0x6400b800f01a5 0x46410d829e802f) (w 0x8543de800f002e 0x1ae43b2401981fe 0x214410a87bd027a 0x6400780170232)) (q (w 0x1e2c02387f28033 0x9ac0fc81190102 0x14400b885104ba 0x1ae200bc00f0032) (w 0x1d6c3de800f044e 0x9c3ce84e1012e 0x6610a80170016 0x21a2023c08b0061))))))) (q (q (q (q (q (q (w 0x1ef4005883f0282 0x16cc533818d1622 0x1ef43cc890505e2 0x6410a80170016) (w 0x63c00b80f68033 0x5c0128019001e 0x36c38140178016 0x5c04e800a8033)) (q (w 0x14402983fe8103 0x66040801880a7 0x31a400780510e65 0x5bc12a81aa8103) (w 0x1c0c00780170016 0x2a00cc0810032 0x21201cc0170072 0x2540704081801e))) (q (q (w 0x5141e2807f0176 0x1fe02881a30366 0x6600c80390ef1 0x53402981bd00fd) (w 0x33201cc05107ca 0x1fc5e58081048e 0x3c02883c1026e 0x3c02883e5037a)) (q (w 0x1d940fa87f30f16 0x1ef400c800f01a6 0x1444b24053842a 0x1e2c128800f0782) (w 0x34c3b281f50fe6 0x3c3de821500a6 0x14400840198032 0x2c013879c8023)))) (q (q (q (w 0x1fe04f872a80a7 0xae2040c0190f31 0x3945fb408581e2 0x2c3de8a671602) (w 0x640298215002e 0x2c2fb80850102 0x9400c8017001e 0x2dec00cc00b0032)) (q (w 0xcb2029c0170016 0x3c3b4803b1456 0x7ac4cf403b80a6 0x3c01d81210eca) (w 0x184005403b8f32 0xee01d8019002e 0x14e00781190ec9 0x5c00581250076))) (q (q (w 0x8544d787bc80c3 0x852030c77900c2 0x4ac35c40818d72 0x640078b7b0e76) (w 0x1ef401080170016 0x784040408580a6 0x1ef40078053010a 0xee3cc80610076)) (q (w 0x2c00c8b7b004d 0x1f2c013c03b002e 0x2bc273812c8077 0x2c0138025001e) (w 0x14e32b81e708a2 0x2c00c8d03002d 0x2c012803b00a6 0x14bc005c027001e))))) (q (q (q (q (w 0x5e148800a801f 0x21a00cc19303dd 0x4c44cb402781d2 0x2cc0be80c08077) (w 0x262401b80d701f2 0x2a01bc03d01be 0x26400340539086 0x76441a406183fe)) (q (w 0x14c0de8361175e 0x260c3c5836b01d2 0x14e00583e516f6 0x1e9c01dc03d0075) (w 0x2063bc800b0d3a 0x1e9c3c589e9006d 0xf9404080270ef2 0xa5c00580530d3a))) (q (q (w 0x63a013c2150eca 0xde005819b017e 0x14e39781bf0e55 0x14c10b88190f89) (w 0x27c2029c00b0c0a 0x31405380818d12 0xec3c84085819e 0x1c643b7403b837e)) (q (w 0x14c042869d0076 0x2c0138765006e 0x10740a48110806f 0x85c3e285470ac6) (w 0x1e6201dc00b0b0e 0x14e06780c50252 0x1f1202dc05b0f31 0x135c39782170a2e)))) (q (q (q (w 0xea042c00b011a 0xee005869d0856 0x1cbc395818900b1 0xcc201dc0850076) (w 0x1a743c8803d0476 0x1e3a02cc00b0ede 0x1e4402c81df02fe 0xec38c800b0d3a)) (q (w 0x1d9401b805300b6 0x9e3e687cb004e 0x146a00cc0190015 0x52c0fc895500ca) (w 0x12cc135805104ba 0x184005403790a2 0x14e16d800a8077 0x320407d85610055))) (q (q (w 0xae00585490a8a 0x1c0c02ccc450015 0x2a013c765004e 0x3ec640405b8d3a) (w 0x1a030c00b0a92 0x1b403489a51186 0x6dc0a581511712 0x6142b5406580a2)) (q (w 0x1d0c0a240698396 0x21640e800a80db 0x163c0054087865a 0x25620b800a8117) (w 0x2a04bc5490015 0x150c00540af8a8a 0x2ee210800a8167 0x2a05fc41d0015)))))) (q (q (q (q (q (w 0x32c00540c58b92 0x35e00784128197 0x2a06dc5470015 0x40c00540e18b86) (w 0x396488800a81c7 0x1132078c81f0015 0x28a400540f9801e 0x40e570800a81ff)) (q (w 0x2a08acb690015 0x3204005411982e6 0x496112800a8243 0x2a093c13b0015) (w 0x2e8c005405580aa 0x4ae0dc800a8253 0x108a096cac10015 0x160c0054131801e))) (q (q (w 0x3ce079800a826b 0x2a09bc8c50015 0x1f1400541399106 0x4fe2c3800a8277) (w 0x2a0a0c2a30015 0x11fc00541499076 0x5360c3800a8297 0x94a0a8c19f0015)) (q (w 0x17ec005400f801e 0x4ce099800a82b7 0x2a0b3c2c30015 0x874005416985aa) (w 0x5c6105800a82d7 0x2a041c0830015 0x7fc00541738326 0x5f60d3800a82f7)))) (q (q (q (w 0x2a048c0910015 0x20a4005408f811e 0x616222800a8303 0x2a0c3c2c50015) (w 0x264005418d841a 0xb6016800a8133 0x2a044c0890015 0x1d4c0054193851e)) (q (w 0x25345d781808017 0x9e013876500b2 0x6540b285bf1431 0xcc430f851303be) (w 0x186c05586090c0e 0x354069818b01ea 0x9da06ac4d70696 0x72c22840f58996))) (q (q (w 0x1144065809682cb 0x33c19841818242 0x4d40a486008333 0x9e01387650293) (w 0x66e2d887e70379 0x67e02883e5012e 0x67c0d0c0bb000d 0x68e60e8096833f)) (q (w 0x6963bc81b50f15 0x1340cf81730132 0x67e3e68053004e 0x16c405780630295) (w 0x52e013819f120a 0x52c0ef8c23063d 0x1a0a5c7cd004e 0x323c10a419f82e2))))) (q (q (q (q (w 0x1c2ce8142834f 0x265c588812109b2 0x2ec3f880b90162 0xde09c80370346) (w 0xdc058c9a10429 0x2e60588052806f 0x52c013809f006e 0x44201bc7cb0ef2)) (q (w 0x4ec06d85a9017e 0xdc3e640bb827e 0x4e0138013006f 0xc6c05fc0f70049) (w 0xe201bc027006e 0x1e2c0de807700f6 0x1443f88b13014a 0x10541f2804d042a))) (q (q (w 0x38c22840398612 0x2ec4bd4077812e 0x1bcc09f80e5000e 0xdc01c89a1021e) (w 0xe601380b9004e 0xe403dc0a1004d 0x1c14006879a8173 0x9c01c80b90177)) (q (w 0x24e58980928073 0x46a01cc0390ef1 0xc6c07b804d809a 0xe601c8027006e) (w 0x1f2c01c80b1004d 0xb43b240398ef2 0xe205cc799005b 0x128408e40398c2a)))) (q (q (q (w 0x2e4c16c862d000e 0x38e0b4879881b7 0x36c3b2803f092e 0x2e4c04b8b9302f6) (w 0x38c05a8c6881b7 0x2afc00840e3910e 0x38c39587710ede 0x56c0be8765007e)) (q (w 0x25bc37b40119726 0x21f40ef80110df2 0x92c053401181b6 0x138438180fd0352) (w 0x36c43e8b930022 0xfe2a087648023 0x1de410a89a10ec9 0x66206dc011014f))) (q (q (w 0x1e643c5817f07d2 0x44381887b042a 0x4c04e80db0f66 0x4c06d80850ef2) (w 0xe43e640118f96 0x3dc51882128027 0x59a019c2090066 0xe651787650706)) (q (w 0x1d943cc8cd50089 0x2c410a80330072 0x2a019c0330ef2 0x440098033147a) (w 0x241404440118f96 0x40a009c15b0b62 0x91c0344033994a 0x67c01cc0070122)))))))) (q (q (q (q (q (q (q (w 0x4c008817b0856 0x24ec3e6401382e6 0x4e38180270026 0x1fe400380990f15) (w 0x5ec12e80650156 0x1674090809680cb 0xc9c26c86c903be 0x2d6c05a86e11622)) (q (w 0x1e640b9821500ca 0x9c00680130022 0x91c0b881648027 0x4c3e640658232) (w 0xb8c05b8c108027 0x7b411e878f064e 0x69c3d382150006 0x181419a815b0e96))) (q (q (w 0x4400987cd183a 0xe3e58703004e 0x1892009c17b000d 0x77c04b40698382) (w 0x2460c381508113 0xc07880998eca 0x73c316409d8022 0x3f404d80b198d2)) (q (w 0x2de06284508137 0x343cc80f10135 0xe0018703013a 0x1a048c0f10121) (w 0x1960b9817b00ca 0x32c228409b8022 0x9c04987cc813b 0x157c57c40cb8136)))) (q (q (q (w 0x2cc1458283029e 0x30c05182490242 0x76a06dc0110006 0x24ac0de878b0a82) (w 0x32c00680db042a 0x343cc809b004e 0x4204dc703004e 0x26604d80f10132)) (q (w 0x2c431284cb04f5 0x4406182608163 0x314001809b145e 0x28bc0af84ef0162) (w 0xc04d87030186 0x2dc4e940b18022 0x1e6451780c30492 0x343cc80b1001a))) (q (q (w 0xc04d87030132 0x16a409640038022 0x241c30085630ca2 0x52405c81350bfa) (w 0xcc01c40038006 0x10ac0bd8237004e 0x3601b800302b6 0x32008c0950105)) (q (w 0x2f2c3c5400d983a 0x854003892b048e 0xc259885104fe 0xdc013800d19f2) (w 0x1ec084400d8f9a 0x135c00a400d801a 0x4c2d8861f0996 0xc074826302ee))))) (q (q (q (q (w 0x1e2c4c180a48027 0x2c4c009873f0642 0x98c1694013842a 0xaa00ac0a301d2) (w 0x1e2c00b87f303be 0x4c428801502e6 0x3407b80030032 0x1f2c3e680270636)) (q (w 0x4c03380268027 0x5605087ca8027 0x14404a81a703a1 0x26040a680ab035e) (w 0x1e2c185860b0642 0x1440e84019842a 0x8dc00c402b84d6 0x9c3e580c30006))) (q (q (w 0x663e68013001a 0x22dc073812f100d 0xce0618003035a 0x85401bc92b0f15) (w 0x6401980270073 0x1b200cc00d0026 0x5e0018187002e 0x91400b805900f9)) (q (w 0x214412484070242 0x30c00c84b30146 0x4c0c3800d0006 0x64c04e817a801b) (w 0x9c00680148027 0x561048764801b 0x5540d28b930075 0x3da00ac00d002a)))) (q (q (q (w 0x3400a87cb0412 0x674617401580ca 0xd4c1b881bd001a 0x1d9200bc00d07ca) (w 0xc41880198072 0x5e00b800d002a 0x3da013ca390015 0x25243cc4033802e)) (q (w 0x5fc078862518d2 0xcc44f807f0382 0x5c00a800d0006 0xddc04082148077) (w 0x324003818d0f32 0x138425981270066 0x5400680030076 0x3fc05b4017802e))) (q (q (w 0x38407d403b8c5a 0x214062806080cb 0xc44f806508a2 0x34019805b0856) (w 0x3c40344017802e 0xfd4679834a8067 0xcc01d80f10c4a 0x62019c00d002e)) (q (w 0xa0400382471796 0x5c01980150922 0x3ba019c0f70006 0xa2c281816d00f2) (w 0x340c38015145e 0x5600b803301ee 0x3da019c0910019 0xcc00a800b1472)))))) (q (q (q (q (q (w 0x363e5800d002e 0xc0068135106d 0x1d9404982848007 0x24ac3c6400d8036) (w 0x48c0738178802b 0x4c0034017828a 0x13dc16583bc8027 0x37c02181950686)) (q (w 0x1ca400482310082 0x6e00187570dee 0x24c37c89a10de5 0x1d62006c00d0036) (w 0xc3ab87290012 0xf9400680108037 0x1cea006c7cb030a 0x1c1c3b4877d0406))) (q (q (w 0x360018185001a 0xc0ed80751239 0xee04982788067 0xec021c3c10065) (w 0x16e00987650077 0x16c3b2803b011d 0x24ac021878c8077 0xec3b4873b0022)) (q (w 0x3614b8185001a 0x9ac037805300ed 0x460d78051012a 0xa24085804f023d) (w 0x4dc0e28451006a 0x640d784b704d6 0x76c031801a806b 0x6e10a8251006a)))) (q (q (q (w 0x24cc0278073028d 0x4340898005038a 0x12dc13581370092 0x6c10a8251035e) (w 0x76c00c401b8006 0x1f2c00680110036 0x128a006c00d0202 0x12bc12e808f019a)) (q (w 0x22b409b4011812a 0x1d940f684af04ba 0x4600682150022 0x12bc12e80cf026d) (w 0x3600680110037 0x494099804b000d 0x116c008c4b500aa 0x954001800d006b))) (q (q (w 0x1f3428a800d801a 0x65416580c08077 0x10406f80310686 0xc0c58779042a) (w 0x260c572882309ee 0x340c584d707ca 0x2dec06180d48087 0x10e0068043042a)) (q (w 0x21a024c115175d 0x10c44b86fb06d6 0xec3e5800d09ae 0x2d4c3b2403b8f9a) (w 0x187c2d8809703be 0x164006809509ae 0x98c4b2403b8076 0x3ca021c0030186))))) (q (q (q (q (w 0x4dc00380ab143e 0x1e25b8095018e 0xa01dc03b0f99 0xec12a803b006a) (w 0x25404281a2806b 0xc9c0b980888077 0x1d9438180b50a82 0x12e04a800d042a)) (q (w 0x414127403b8076 0x16a40ee828302b2 0x148a027c0030b56 0x13c13e844318de) (w 0x8cc04280d1012e 0x4a42578095026e 0x26b430e404f8146 0x21404b85b1052a))) (q (q (w 0x132c26f809508a2 0x116c025803b009e 0x1a01dc003006a 0xec3b28215188e) (w 0x20c03e8066800f 0xd404a81410eca 0x5a006c003001a 0x30c03e8221027a)) (q (w 0xec003800c802f 0x21440108016800f 0xec02c8006801b 0x27c3e540078f9a) (w 0x24ac00e40178ef2 0x7610a83e50a82 0x740f280f502d1 0x7600387030eca)))) (q (q (q (w 0x3ac0aa81910429 0x20ba00ec007003a 0x7400383830092 0x9e0138006803b) (w 0x29c0aa401d803a 0x1200bc007002e 0xc003801906e2 0x5c01080950106)) (q (w 0x9c00e8059003a 0x22c3018010800b 0xc002800708b6 0x1c0c55f87a6800b) (w 0x5c40574007842a 0x1e9a00bcc1d0023 0xc6898019800a 0x440d080b2803b))) (q (q (w 0x9443e6859b0336 0x141f28051042a 0x13fc3e640118006 0x1c0a008c0110eca) (w 0x443b287cd0126 0xef421389728023 0x1044da82cb02c2 0x1e9c0d3800902ea)) (q (w 0x141f28779042a 0x5439d40098006 0x740048764802b 0x14011802a8013) (w 0x8e0018215035e 0x84011815d0071 0x1e2a011c0030186 0x135c4cc89830086))))))) (q (q (q (w 0x1d9401187cd042a 0x7400880090042 0x17cc4de40118f96 0x8543d385d91006) (w 0x1400482830eca 0x4400e8a2f02aa 0xca004c7cb0006 0x58c00140118186)) (q (w 0xc00285e68047 0x166c00b8012804f 0xc002821504a2 0x1f2421387a68027) (w 0x186c11e802f09b6 0x23dc19385b70b7e 0x243b2801303da 0xc00282150c0a))) (q (q (w 0xfc004801e8027 0x5e004870301da 0x3b43e6805d006d 0x2410a80130eca) (w 0x17cc16482588027 0x1d7413486f6803f 0x18c026402b8006 0x2400982150056)) (w 0x4ac2a6402b800a 0x1e3c0a781df02a6 0x28c10f82e1028a 0x17c0030186))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,169),(1,102),(2,1646785),(3,900803494867804189),(4,136352395329633),(5,17181941856),(6,623980117222947127438556790813),(7,477431043625361412),(8,58337570702940526038990876),(9,136352395329663),(10,9297996775047603593261),(11,9150454354254268170281),(12,1581128),(13,110513066082332),(14,12953051233),(15,633881824148257535720379981875),(16,106115154387097),(17,7121285486198794469404),(18,12885942392),(19,12953501848),(20,90069585724715153058209826),(21,1116998822675251352),(22,16711581761),(23,315814107840022160121149190445281302511641),(24,184665178854596613),(27,102258138521641),(28,12482682925),(32,544996034964021289),(34,16980025372),(35,831924723608161131886966677509),(43,106115019800672),(44,1482905),(47,855786745685680172),(53,104466155479084),(56,8707705475438841339948),(66,1482917),(70,563003284097572889),(74,1646789),(81,141300197212256),(83,12215287853),(84,105015911309438),(92,16711680180),(93,1116998270905679925),(94,140754200043689),(95,12886376575),(97,106115691372670),(103,12147925020),(105,12953493548),(107,178125984538628),(108,17594132406291),(110,1697253590914048327684),(123,12886376569),(124,490950639540076588),(131,56523960549487069666574361),(139,824258248953856152),(152,37783433336942138975895596),(169,1153052361390276734),(171,1153027620029317148),(181,129205771083820),(183,1153027619760209948),(192,15704817708),(199,12147064860),(221,14966120521),(225,10134282313),(230,633891799004087753092159930464),(256,3542139691658289332240),(260,16980025388),(266,40),(273,9298059833140847804519),(282,32040371606478549135466524),(284,7379517324202783236121),(287,468430992672546863),(288,3837386673830488252424),(294,9297996782744185086015),(298,16711688345),(299,102816485113900),(301,982955827064259983126609068036),(302,14831845404),(309,10268876828),(316,6862999535722057539608),(323,4538444034317209821239),(331,12953493532),(334,3911137636723416375324),(339,3911128620175427076118),(345,16711139424),(349,35737148039193),(355,4362444832),(363,9187347827556534812700),(387,4649142517555083460637),(412,3837386676579804274711),(429,34636696854536),(479,38083487868852574695440400),(601,14563876960),(668,463903200232415267),(672,238715522013962265),(692,34088820334617),(717,1117020814115668071),(720,544995485477036105),(755,109963377836135),(758,4501424438782214946858),(819,213862125879372),(822,218255339962372),(824,217706389553168),(837,224853215133712),(842,3800358068347996520473),(855,3219755),(858,269902968419188923580549472274),(863,3252549),(869,3837138964855463813125),(910,1837537374759501869),(923,16711688288),(933,3556974611),(955,12550840348),(967,4464440855001540362265),(989,1765446791144415257),(1011,8389492795),(1025,29140413947945),(1033,12148048025),(1064,106113677860960),(1086,12148056108),(1094,900812292571865191),(1099,8389361723),(1102,12148088980),(1113,35738087579677),(1137,1783461189653897241),(1154,8523849836),(1182,328785314934104084),(1186,35738288889881),(1197,35737148137504),(1208,3800475185030400983044),(1224,68725651185684),(1226,4464472393944773500953),(1227,8523849820),(1272,35738289020969),(1305,35738087710761),(1306,35738087579673),(1312,571992890763747369),(1317,468400752277348360),(1327,35736879570961),(1413,468430990994866184),(1416,8389353501),(1433,8389484589),(1434,6912983113),(1477,141303955857534),(1642,436884901003075613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2467905 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x166c01780110071 0x85412887a70e06 0x4c01580050012 0x1ad2008c0030eca) (w 0x264430c84d90b42 0xc9c19085f11622 0xbe00180b50e96 0x200c37f801f04f1)) (q (w 0x7e00182510a82 0x7c3d3802f0e05 0x85401587650022 0x1400480130146) (w 0x4400b82148023 0xe640dd81528023 0x109c2558339067a 0x17643d380030aea))) (q (q (w 0x1de400182310082 0x4c00280a3042a 0x9740e640178012 0x185400684b304d6) (w 0x7e0518851000a 0x340b781570029 0x3600f80a30042 0x1d9400680a30015)) (q (w 0x240098011002e 0x7439b40098f96 0x5bc2f3400b8012 0x140058b8b05ae) (w 0xda006c0030012 0x1d9400680a70046 0x8540058b8b017a 0x14003400b8012)))) (q (q (q (w 0x2412a87650016 0xa5c002c0090e6e 0x9c4098004800f 0x11a004c005010a) (w 0x2c44333800f0da2 0x12005c4551666 0x70c1a5400d80b2 0x64004801d0186)) (q (w 0x2c58540098006 0x14069803d132a 0xc21385750012 0x640038703042a) (w 0x3400487370f96 0x2402b8004800f 0x8d43984005800e 0x2cd43c140078006))) (q (q (w 0x1c4ad8a41053a 0x16fc59989970eee 0xc012888d120a 0x1405f4009800a) (w 0x1e62006c18f0017 0x6c004400f800a 0x1f3410a895b032e 0x34000800f008a)) (q (w 0x95a004c00b0e06 0x16c41d0878b00e2 0xfc430c83ed05c2 0x2c10487cd0c0a) (w 0x24381800f0312 0x2c15d800e8017 0x602004c7030012 0x2e43e809502d6))))) (q (q (q (q (w 0x1d92006c00501ed 0x14007802d0176 0x63c008c00501ee 0x3c0cb82c70027) (w 0x256c44e873a802b 0xefa00bc011001e 0xc2f7860b047e 0x5600a87028033)) (q (w 0x54007808d0f99 0x19c200ec0110412 0x7e1ad80ad04b6 0x3c00e8cd50429) (w 0x1cb200ac703002a 0xc4468007112e 0x16fc06e82a6800f 0x1f9c51985390c36))) (q (q (w 0x256c59987830c16 0x1c7200ec00314be 0x1f9c30d80290bda 0xefc00c86af0632) (w 0x238c3dd868b0cda 0x1a541208a4b0462 0x60c00e803d0f1e 0x256c4f886cb14be)) (q (w 0x4446800705d2 0x1ddc004801b1666 0x3c0088013002a 0x9342b440018006) (w 0x35a003c78d0efa 0x1b2c585843908aa 0x5c51988e30d7e 0x3c17484270aea)))) (q (q (q (w 0x227439d8003007a 0x11400087ab0f1a 0x33c009801b0eee 0x1e0a000c0150022) (w 0xa1c09840138472 0x15d4588876d084e 0x168407c40178006 0x6644b87e709b2)) (q (w 0x45c02f8013002e 0x25141cc8b1110fa 0x3c00080110016 0x1ac00840138006) (w 0x25c41158558802f 0xc1c33884d90cda 0xbbc459889701b2 0x2439887830062))) (q (q (w 0xfc44a282bf1622 0xc446800f0312 0x2c4400c872c8037 0x7c49e40198006) (w 0x64018803d05de 0x4c44680170036 0xfc44a28399057e 0x2c00780010312)) (q (w 0x1a009c0030022 0x3c08b877d020e 0x2c00987ab10fa 0x5a003c0110412) (w 0x10e200bc0090152 0xbbc51a8b0b0402 0x109c2ba83f11466 0x5c3c68003007a)))))) (q (q (w 0x1eac003873b0446 0x4400582090026 0x3c00a80010312 0x3c0c482c70006) (w 0xacc3e587030002 0x1f2a000c0150012 0x16405c4003801a 0x16400180050002)) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h64 h73 h92 h105 h107 h109 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u43 := (R (R (R Z4143 u56 56) u107 107) u120 120)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2467905 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z887,(R Z1654 u92 92),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z334,Z1054,Z2029,Z3382⟩,⟨Z579,Z1225,Z2418,Z3954⟩,⟨Z762,Z1538,Z2667,Z4050⟩⟩,⟨⟨(R u65 Z66 65),Z910,(R u106 Z1758 106),Z3199⟩,⟨Z386,(R (R Z1102 u30 30) u150 150),(R u106 Z2161 106),Z3469⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2486,Z3977⟩,⟨Z785,Z1557,(R u37 Z2706 37),Z4107⟩⟩,⟨⟨(R Z163 u3 3),Z950,Z1865,(R (R Z3259 u123 123) u125 125)⟩,⟨Z478,(R u7 Z1139 7),Z2269,Z3641⟩,⟨Z692,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2580,Z4000⟩,⟨Z807,Z1580,(R Z2776 u56 56),Z4156⟩⟩,⟨⟨Z267,Z997,(R u37 Z1912 37),(R Z3315 u120 120)⟩,⟨(R u43 Z509 43),Z1182,(R u106 Z2367 106),Z3820⟩,⟨(R u7 Z722 7),(R (R Z1495 u89 89) u125 125),Z2630,Z4028⟩,⟨Z865,Z1603,(R (R Z2830 u39 39) u56 56),Z865⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z895,(R Z1658 u92 92),(R u57 Z3111 57)⟩,⟨(R u7 Z342 7),Z1064,Z2055,Z3388⟩,⟨(R Z593 u92 92),(R u57 Z1239 57),Z2439,Z3959⟩,⟨Z770,Z1542,Z2681,Z4060⟩⟩,⟨⟨(R u65 Z70 65),Z919,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z401 1),Z1112,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3501⟩,⟨Z656,Z1331,(R u57 Z2497 57),Z3981⟩,⟨Z791,Z1562,(R u101 Z2729 101),Z4111⟩⟩,⟨⟨Z182,Z961,Z1870,Z3291⟩,⟨(R u106 Z482 106),(R u7 Z1148 7),(R u37 Z2291 37),Z3665⟩,⟨Z700,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2592 u113 113) u122 122),Z4010⟩,⟨Z811,Z1584,Z2796,Z4161⟩⟩,⟨⟨Z287,(R Z1017 u92 92),(R u101 Z1933 101),Z3319⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z1193,(R u106 Z2373 106),Z3825⟩,⟨(R u71 Z736 71),(R (R Z1499 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z4032⟩,⟨Z871,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2855 u103 103) u120 120),Z871⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z902,(R (R Z1734 u33 33) u42 42),(R u57 Z3118 57)⟩,⟨(R u71 Z362 71),Z1076,(R u106 (R u105 Z2144 105) 106),Z3424⟩,⟨(R Z597 u92 92),(R u57 Z1248 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3963⟩,⟨Z774,Z1546,Z2688,Z4067⟩⟩,⟨⟨Z155,Z926,Z1818,Z3226⟩,⟨Z446,Z1125,(R u106 Z2261 106),Z3524⟩,⟨Z665,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2548,Z3987⟩,⟨Z797,Z1566,Z2753,Z4148⟩⟩,⟨⟨Z186,Z970,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3297⟩,⟨(R u106 Z486 106),(R u71 Z1163 71),Z2339,Z3689⟩,⟨Z704,(R (R Z1393 u89 89) u123 123),Z2606,Z4014⟩,⟨(R u1 Z821 1),Z1589,(R Z2801 u120 120),Z4165⟩⟩,⟨⟨(R Z295 u69 69),(R Z1021 u92 92),(R u101 Z1938 101),Z3325⟩,⟨Z557,(R Z1205 u56 56),(R u43 Z2383 43),Z3939⟩,⟨(R u71 Z745 71),Z1530,Z2650,Z4038⟩,⟨Z877,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2925 57),Z877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z906,(R u106 Z1753 106),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),Z1089,(R u106 (R u105 Z2150 105) 106),Z3443⟩,⟨Z605,(R u57 Z1254 57),Z2476,Z3973⟩,⟨Z778,Z1553,(R Z2696 u120 120),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z159,Z944,(R (R Z1843 u44 44) u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z457,Z1129,(R u106 Z2265 106),Z3610⟩,⟨(R (R Z676 u30 30) u142 142),Z1355,(R (R Z2565 u58 58) u178 178),(R (R Z3995 u56 56) u120 120)⟩,⟨Z801,Z1572,Z2770,Z4152⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z992 u28 28) u148 148),(R u37 Z1908 37),Z3306⟩,⟨(R u43 Z497 43),(R u71 Z1171 71),Z2349,Z3754⟩,⟨(R u7 Z714 7),(R (R Z1472 u30 30) u157 157),(R (R Z2616 u59 59) u179 179),Z4018⟩,⟨(R u65 Z843 65),Z1594,Z2806,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1046 u5 5),Z1957,Z3352⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1213,Z2392,Z3943⟩,⟨Z754,Z1534,Z2657,(R (R Z4046 u56 56) u120 120)⟩,⟨Z881,Z1642,Z3095,Z881⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z891,(R Z1655 u92 92),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u7 Z339 7),Z1056,(R (R Z2034 u39 39) u56 56),Z3384⟩,⟨Z581,(R Z1231 u120 120),(R (R (R Z2430 u103 103) u107 107) u109 109),(R (R Z3956 u56 56) u120 120)⟩,⟨Z764,Z1539,Z2675,Z4053⟩⟩,⟨⟨(R u65 Z67 65),Z913,(R Z1761 u97 97),Z3200⟩,⟨(R u1 Z389 1),Z1105,(R (R u106 Z2169 106) u122 122),Z3471⟩,⟨(R (R (R Z650 u69 69) u73 73) u109 109),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2487,Z3978⟩,⟨Z787,Z1558,(R u37 Z2710 37),Z4108⟩⟩,⟨⟨Z178,Z952,Z1866,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u106 Z479 106),(R u7 Z1143 7),(R Z2274 u107 107),Z3645⟩,⟨Z693,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2588 u113 113) u122 122),Z4001⟩,⟨Z808,Z1581,Z2784,Z4157⟩⟩,⟨⟨(R Z270 u5 5),Z999,(R u37 Z1913 37),(R Z3316 u120 120)⟩,⟨(R u43 Z512 43),Z1183,(R u106 Z2368 106),Z3821⟩,⟨(R u7 Z723 7),(R (R Z1496 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z4029⟩,⟨Z866,Z1604,Z2843,Z866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z897,Z1712,(R u57 Z3112 57)⟩,⟨(R u7 Z343 7),Z1067,(R (R Z2058 u103 103) u120 120),Z3390⟩,⟨Z594,(R u57 Z1242 57),Z2444,Z3960⟩,⟨Z771,Z1543,Z2682,(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),Z921,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R Z3208 u125 125)⟩,⟨Z440,Z1121,(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3505⟩,⟨Z659,(R (R Z1335 u89 89) u92 92),(R u57 Z2499 57),Z3982⟩,⟨Z794,Z1563,(R u101 Z2736 101),Z4112⟩⟩,⟨⟨Z183,(R Z964 u67 67),(R u37 Z1875 37),Z3293⟩,⟨Z483,(R u7 Z1149 7),Z2329,Z3666⟩,⟨Z701,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2593 u122 122),Z4011⟩,⟨(R u1 Z814 1),Z1585,Z2797,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z288,(R Z1018 u92 92),(R u101 Z1934 101),Z3321⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1194,(R u106 Z2374 106),Z3854⟩,⟨(R u71 Z739 71),Z1527,(R (R Z2646 u113 113) u123 123),Z4033⟩,⟨Z873,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2856 u103 103) u120 120),Z873⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z903,(R (R Z1737 u33 33) u42 42),(R u57 Z3123 57)⟩,⟨(R u71 Z363 71),Z1080,(R u106 (R u105 Z2145 105) 106),Z3425⟩,⟨(R Z598 u92 92),(R u57 Z1250 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3964⟩,⟨Z775,Z1550,Z2689,Z4072⟩⟩,⟨⟨Z156,(R Z938 u3 3),Z1822,Z3231⟩,⟨Z451,Z1126,(R u106 Z2262 106),Z3545⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1339 u89 89) u122 122),Z2554,Z3992⟩,⟨Z798,Z1568,Z2758,(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨Z187,Z971,Z1905,Z3300⟩,⟨(R Z487 u73 73),(R u71 Z1165 71),Z2343,Z3690⟩,⟨(R u7 Z707 7),Z1447,Z2607,Z4015⟩,⟨(R u1 Z823 1),Z1590,(R Z2802 u120 120),Z4166⟩⟩,⟨⟨(R Z296 u69 69),(R Z1022 u92 92),(R u101 Z1939 101),Z3327⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1206 u56 56),Z2385,Z3940⟩,⟨(R u71 Z746 71),Z1531,Z2651,Z4043⟩,⟨Z878,Z1634,(R u57 Z2927 57),Z878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z907,Z1754,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R (R Z1097 u30 30) u150 150),(R u106 (R u105 Z2152 105) 106),Z3445⟩,⟨(R Z621 u5 5),Z1288,Z2483,Z3974⟩,⟨Z779,Z1554,(R Z2698 u120 120),Z4076⟩⟩,⟨⟨Z160,Z945,(R (R Z1844 u44 44) u164 164),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z462 u42 42),(R u7 Z1132 7),Z2266,Z3613⟩,⟨(R (R Z678 u30 30) u142 142),Z1358,(R (R Z2566 u58 58) u178 178),Z3997⟩,⟨Z802,Z1574,Z2771,Z4153⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z994 u28 28) u148 148),(R u37 Z1909 37),Z3309⟩,⟨Z499,(R u71 Z1172 71),(R Z2351 u42 42),Z3756⟩,⟨(R u7 Z716 7),Z1475,(R (R Z2618 u59 59) u179 179),Z4019⟩,⟨(R u65 Z849 65),Z1595,Z2817,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1049 u5 5),Z2011,Z3353⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1219,(R u43 Z2394 43),Z3944⟩,⟨Z758,Z1535,Z2661,Z4047⟩,⟨Z882,Z1646,(R (R Z3099 u122 122) u123 123),Z882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z892,Z1656,(R u57 Z3106 57)⟩,⟨(R u7 Z340 7),Z1058,(R (R Z2035 u39 39) u56 56),Z3385⟩,⟨Z583,(R Z1232 u120 120),(R (R (R Z2434 u103 103) u107 107) u109 109),Z3957⟩,⟨Z768,Z1540,Z2676,Z4058⟩⟩,⟨⟨(R u65 Z68 65),Z915,Z1765,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z392 1),Z1106,(R u43 Z2188 43),Z3488⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z2490 57),Z3979⟩,⟨Z788,Z1559,(R u37 Z2712 37),Z4109⟩⟩,⟨⟨Z179,Z954,Z1867,(R Z3262 u123 123)⟩,⟨Z480,(R u7 Z1145 7),(R u37 Z2278 37),Z3661⟩,⟨Z694,Z1384,(R (R Z2589 u113 113) u122 122),Z4002⟩,⟨Z809,Z1582,Z2786,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨Z284,Z1006,(R Z1931 u166 166),Z3317⟩,⟨(R Z514 u3 3),Z1184,Z2371,Z3823⟩,⟨(R u7 Z725 7),(R Z1497 u125 125),(R (R Z2642 u113 113) u123 123),(R (R Z4030 u56 56) u120 120)⟩,⟨Z868,Z1606,Z2850,Z868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z899,Z1724,(R u57 Z3116 57)⟩,⟨(R u7 Z344 7),(R Z1070 u69 69),(R (R Z2060 u103 103) u120 120),Z3412⟩,⟨(R Z595 u92 92),(R u57 Z1244 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3961⟩,⟨Z772,Z1544,Z2683,Z4063⟩⟩,⟨⟨Z87,Z922,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3209 u122 122) u125 125)⟩,⟨Z441,Z1123,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3506⟩,⟨Z661,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u57 Z2503 57),Z3983⟩,⟨Z795,Z1564,(R u101 Z2742 101),Z4113⟩⟩,⟨⟨Z184,(R Z966 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3294⟩,⟨(R u106 Z484 106),(R u71 Z1158 71),Z2332,Z3668⟩,⟨Z702,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2594,Z4012⟩,⟨(R u1 Z817 1),Z1586,Z2798,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z290,Z1019,(R u101 Z1936 101),Z3322⟩,⟨Z546,Z1196,Z2375,Z3866⟩,⟨(R u71 Z740 71),Z1528,Z2647,Z4034⟩,⟨Z875,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2857 u103 103) u120 120),Z875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z904,(R u106 Z1749 106),Z3158⟩,⟨(R u71 Z365 71),Z1083,(R u106 (R u105 Z2147 105) 106),Z3427⟩,⟨Z599,(R u57 Z1251 57),Z2468,Z3965⟩,⟨Z776,Z1551,Z2693,Z4073⟩⟩,⟨⟨Z157,(R Z940 u3 3),(R (R Z1839 u44 44) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z452,Z1127,(R u106 Z2263 106),Z3547⟩,⟨(R Z674 u142 142),Z1341,(R (R Z2562 u58 58) u178 178),Z3993⟩,⟨Z799,Z1569,Z2760,Z4150⟩⟩,⟨⟨(R Z188 u67 67),Z977,(R u37 Z1906 37),Z3302⟩,⟨Z493,(R u71 Z1167 71),Z2344,Z3743⟩,⟨(R u7 Z710 7),(R (R Z1469 u30 30) u157 157),Z2613,Z4016⟩,⟨(R Z833 u145 145),Z1591,(R Z2803 u120 120),Z4167⟩⟩,⟨⟨(R u7 Z305 7),Z1023,(R u101 Z1940 101),Z3328⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1209,(R u43 Z2388 43),Z3941⟩,⟨(R u71 Z748 71),Z1532,Z2655,Z4044⟩,⟨Z879,Z1636,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z908,(R u106 Z1755 106),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z369 71),(R (R Z1098 u30 30) u150 150),(R u106 Z2156 106),Z3446⟩,⟨(R Z625 u5 5),Z1296,Z2484,Z3975⟩,⟨Z780,Z1555,Z2700,Z4077⟩⟩,⟨⟨Z161,Z947,Z1857,Z3246⟩,⟨(R Z464 u42 42),(R u7 Z1135 7),Z2267,Z3632⟩,⟨Z679,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2567 u58 58) u178 178),Z3998⟩,⟨Z803,Z1577,Z2772,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z247,(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),(R Z3311 u120 120)⟩,⟨(R u43 Z500 43),(R u71 Z1174 71),(R Z2354 u42 42),Z3813⟩,⟨(R u7 Z719 7),Z1481,(R (R Z2619 u59 59) u179 179),Z4022⟩,⟨(R (R Z859 u89 89) u113 113),Z1597,Z2824,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u71 Z330 71),Z1050,Z2022,Z3372⟩,⟨Z576,Z1220,(R u43 Z2401 43),Z3945⟩,⟨Z759,Z1536,Z2662,Z4048⟩,⟨Z883,Z1647,(R (R (R Z3100 u92 92) u122 122) u123 123),Z883⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z894,(R Z1657 u92 92),(R u57 Z3110 57)⟩,⟨(R u7 Z341 7),Z1060,Z2048,Z3386⟩,⟨Z587,(R Z1233 u120 120),Z2435,Z3958⟩,⟨Z769,Z1541,Z2677,Z4059⟩⟩,⟨⟨(R u65 Z69 65),Z917,(R u43 Z1773 43),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z398 1),Z1109,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3500⟩,⟨Z652,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u57 Z2493 57),Z3980⟩,⟨Z790,Z1560,(R u37 Z2716 37),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z181,Z958,Z1868,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u106 Z481 106),(R u7 Z1146 7),(R u37 Z2285 37),Z3663⟩,⟨Z699,(R (R Z1388 u89 89) u92 92),(R (R Z2591 u113 113) u122 122),Z4005⟩,⟨Z810,Z1583,Z2788,Z4160⟩⟩,⟨⟨Z285,Z1012,(R u101 Z1932 101),Z3318⟩,⟨Z525,Z1187,(R u106 Z2372 106),Z3824⟩,⟨(R u71 Z733 71),(R (R Z1498 u89 89) u125 125),(R Z2643 u113 113),Z4031⟩,⟨Z869,Z1614,(R (R Z2853 u103 103) u120 120),Z869⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z901,Z1728,(R u57 Z3117 57)⟩,⟨(R u71 Z361 71),(R Z1072 u69 69),(R (R Z2061 u103 103) u120 120),Z3420⟩,⟨(R Z596 u92 92),(R u57 Z1245 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3962⟩,⟨Z773,Z1545,Z2687,Z4064⟩⟩,⟨⟨Z141,Z924,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3211⟩,⟨Z443,Z1124,(R u106 Z2260 106),Z3519⟩,⟨Z663,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2541,Z3984⟩,⟨Z796,Z1565,(R (R Z2748 u113 113) u125 125),Z4147⟩⟩,⟨⟨Z185,(R Z968 u67 67),(R u101 Z1892 101),Z3296⟩,⟨(R u106 Z485 106),(R u71 Z1161 71),Z2333,Z3670⟩,⟨Z703,(R (R Z1392 u92 92) u123 123),Z2600,(R (R Z4013 u56 56) u120 120)⟩,⟨(R u1 Z819 1),Z1588,Z2799,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨Z293,(R Z1020 u92 92),(R u101 Z1937 101),Z3324⟩,⟨Z547,Z1199,Z2382,Z3868⟩,⟨(R u71 Z742 71),Z1529,Z2649,Z4035⟩,⟨Z876,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2923 57),Z876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z905,(R u106 Z1752 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),Z1088,(R u106 (R u105 Z2148 105) 106),Z3430⟩,⟨Z602,(R u57 Z1253 57),Z2475,Z3968⟩,⟨Z777,Z1552,(R Z2694 u120 120),Z4074⟩⟩,⟨⟨Z158,(R Z943 u3 3),(R (R Z1842 u44 44) u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z454,Z1128,(R u106 Z2264 106),Z3550⟩,⟨(R (R Z675 u30 30) u142 142),Z1353,(R (R Z2563 u58 58) u178 178),Z3994⟩,⟨Z800,Z1571,Z2762,Z4151⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z991 u28 28) u148 148),(R u37 Z1907 37),Z3303⟩,⟨Z496,(R u71 Z1169 71),Z2345,Z3746⟩,⟨(R u7 Z713 7),(R (R Z1470 u30 30) u157 157),(R (R Z2615 u59 59) u179 179),Z4017⟩,⟨(R u65 Z840 65),Z1592,(R Z2805 u120 120),(R u65 Z840 65)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1028,(R u101 Z1941 101),Z3351⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1210,(R u43 Z2389 43),Z3942⟩,⟨(R u71 Z749 71),Z1533,Z2656,Z4045⟩,⟨Z880,Z1641,Z3052,Z880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z909,(R u106 Z1756 106),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R (R Z1101 u30 30) u150 150),(R u106 Z2158 106),Z3449⟩,⟨Z628,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2485,(R (R Z3976 u56 56) u120 120)⟩,⟨Z782,Z1556,(R u37 Z2703 37),Z4078⟩⟩,⟨⟨(R Z162 u3 3),Z948,Z1860,(R (R Z3258 u123 123) u125 125)⟩,⟨Z477,(R u7 Z1137 7),Z2268,Z3635⟩,⟨Z680,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2579,Z3999⟩,⟨Z804,Z1579,Z2773,Z4155⟩⟩,⟨⟨Z264,(R (R Z996 u28 28) u148 148),(R u37 Z1911 37),(R Z3314 u120 120)⟩,⟨(R u43 Z503 43),(R u71 Z1175 71),(R u106 Z2366 106),Z3816⟩,⟨(R u7 Z720 7),Z1487,Z2627,Z4027⟩,⟨Z864,Z1598,(R (R Z2829 u39 39) u56 56),Z864⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1051,Z2026,Z3373⟩,⟨Z577,Z1222,(R Z2406 u39 39),Z3948⟩,⟨Z761,Z1537,Z2663,Z4049⟩,⟨Z884,(R Z1653 u92 92),(R (R (R Z3101 u92 92) u122 122) u123 123),Z884⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
