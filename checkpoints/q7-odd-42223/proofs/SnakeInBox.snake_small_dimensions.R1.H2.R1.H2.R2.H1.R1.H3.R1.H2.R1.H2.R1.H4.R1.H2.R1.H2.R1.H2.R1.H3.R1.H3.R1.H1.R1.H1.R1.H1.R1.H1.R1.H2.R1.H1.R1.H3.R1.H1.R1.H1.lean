import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2471599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12482895930) (lf 155653) (lf 155653)) (lf 11208532131) (lf 141300197695665) (lf 1135037413930598604)) (node (lf 918828891648401540) (lf 128104447402149) (lf 1679437) (lf 3187075)) (node (lf 30238650343447) (lf 35737416622121) (lf 6510288969) (lf 3260747)) (node (lf 1302559) (lf 864792845495992488) (lf 7181492323) (lf 100066027552796))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 13758963909) (lf 7449976881)) (node (lf 1695919) (lf 102816082665643) (lf 14832738445) (lf 3326221)) (node (lf 144128933447761928) (lf 864788446912544912) (lf 1567303803656044572) (lf 3309923)) (node (lf 12819095707) (lf 1564735) (lf 129757741613220) (lf 105564391079976))) (node (node (node (lf 22541129293829) (lf 15436734566) (lf 22541129293829) (lf 22541129293829)) (lf 8412490009117514285188) (lf 126457663250566) (lf 13946306040904549089338)) (node (lf 11879456905) (lf 130303739125901) (lf 6510223433) (lf 3244315)) (node (lf 7969714099905612644488) (lf 12349513892) (lf 53332690001951) (lf 12080701492)) (node (lf 53330676293661) (lf 69823216672799) (lf 127558852591782) (lf 1695916))) (node (node (node (lf 110512261111941) (lf 139653278580836) (lf 110512261111941) (lf 110512261111941)) (lf 127005338443943) (lf 8560262142083443769540) (lf 141304358756543)) (node (lf 29139004465157) (lf 7449468971) (lf 14832836805) (lf 3244337)) (node (lf 144131132739452940) (lf 855785096552431766) (lf 436900846807679008) (lf 98966247473176)) (node (lf 123705863938201) (lf 140200551866543) (lf 4501501009324950700074) (lf 126455917625396)))) (node (node (node (node (lf 1106053) (lf 125356808634426) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 1153027620231119024) (lf 8523735147)) (node (lf 647185) (lf 128104984289445) (lf 5436448781) (lf 3260675)) (node (lf 47832447049751) (lf 4362477609) (lf 15101272265) (lf 3211601)) (node (lf 6375612447) (lf 1531963) (lf 59930162520101) (lf 10469629980))) (node (node (node (lf 10000375941) (lf 123158724870216) (lf 10000375941) (lf 10000375941)) (lf 125906229436579) (lf 125907571875973) (lf 7382859824)) (node (lf 3288473613) (lf 129205167038635) (lf 663631) (lf 3260687)) (node (lf 396334361072533512) (lf 3557187603) (lf 139103322218701) (lf 3244399)) (node (lf 14966841503) (lf 69823350956091) (lf 56631493189671) (lf 11274993704))) (node (node (node (lf 22541666230281) (lf 17047347326) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 44535120453641) (lf 17181941980)) (node (lf 14027202705) (lf 792728653582860428) (lf 101553310987325458780586000) (lf 3277089)) (node (lf 7969822190145161560200) (lf 1499191) (lf 105785658228184424664121374) (lf 13422878792)) (node (lf 53330676293649) (lf 106115691405495) (lf 128108608659625) (lf 15436447846))) (node (node (lf 110512261243017) (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 1153061708313116862)) (node (lf 99516339658901) (lf 11879702699) (lf 51682952798278) (lf 3350935)) (node (lf 414348759850450956) (lf 855785096552431766) (lf 141302345490641) (lf 109961363914776)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 130857723322538) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 1153027619828400288) (lf 69826438324327)) (node (lf 1187975) (lf 8560118009301034123428) (lf 7315628109) (lf 3350935)) (node (lf 100615985504407) (lf 97318524526761) (lf 123159866572952) (lf 3195229)) (node (lf 6375596055) (lf 549473243359428634) (lf 59380406698020) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 1026932878649892996) (lf 1007667)) (node (lf 3288604689) (lf 129205167022243) (lf 1712335) (lf 3227925)) (node (lf 101715631349911) (lf 3959840803) (lf 14832738461) (lf 3252619)) (node (lf 35736342749209) (lf 69823350956079) (lf 56631426072614) (lf 16912810024))) (node (node (node (lf 9740061028098951421956) (lf 2064470) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56628540203047) (lf 360328107062231048) (lf 69827243663423)) (node (lf 3422740499) (lf 1062946280693858444) (lf 941365585509941392) (lf 3309861)) (node (lf 10404368998033204142098) (lf 34638307581975) (lf 139652943691934) (lf 15033491552)) (node (lf 88521357631641) (lf 106115691372719) (lf 128108541542568) (lf 102266661453876))) (node (node (lf 1207006482650996740) (lf 26940786663461) (lf 876621) (lf 141304359002305)) (node (lf 12147957909) (lf 11745452199) (lf 51682885550102) (lf 3342661)) (node (lf 86322065875085) (lf 101717107974297) (lf 8302034753247350751392) (lf 123155503644696)) (node (lf 8264866511433774596240) (lf 4362584112) (lf 1639370194860933196) (lf 12214517814)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 10773132748219717271556) (lf 55530236715013) (lf 1076488969238724782)) (node (lf 1302663) (lf 8560118009301034107016) (lf 14832738501) (lf 3326217)) (node (lf 18143619768341) (lf 97318390276241) (lf 6376087579) (lf 3244383)) (node (lf 10805829783) (lf 12752216234) (lf 130307766132933) (lf 11544100904))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 1468229558850879559) (lf 8523833435)) (node (lf 9731940489) (lf 97318390292645) (lf 1712209) (lf 3227927)) (node (lf 119307280490633) (lf 29140413874196) (lf 53332690034775) (lf 10201653272)) (node (lf 35736342732825) (lf 69823216705591) (lf 131407143297191) (lf 12483657786))) (node (node (node (lf 92918464454789) (lf 16913268832) (lf 92918464454789) (lf 92918464454789)) (lf 96218610196643) (lf 128107132035269) (lf 69827176546366)) (node (lf 29139004465171) (lf 4228259887) (lf 1777813) (lf 3326247)) (node (lf 12483543195) (lf 34088551759894) (lf 53332689952801) (lf 17046757502)) (node (lf 123705863954585) (lf 140200686117023) (lf 7449976939) (lf 13893009460))) (node (node (lf 112710479126669) (lf 26391030841380) (lf 1695949) (lf 141304291885248)) (node (lf 12147925125) (lf 16040452263) (lf 53332287348761) (lf 3342663)) (node (lf 990879889489084564) (lf 106115288703145) (lf 9445746396616225063072) (lf 139648178307096)) (node (lf 2617548835) (lf 4362469408) (lf 139104127590605) (lf 16912924726))))) (node (node (node (node (node (lf 286725) (lf 13893058618) (lf 286725) (lf 286725)) (lf 11476967587) (lf 141300197695649) (lf 1067481769849749676)) (node (lf 918828892453732493) (lf 101716705222823) (lf 5436448837) (lf 3195139)) (node (lf 47830836387863) (lf 3288719401) (lf 53332287234073) (lf 3293515)) (node (lf 2214846491) (lf 833265998702641304) (lf 6913024035) (lf 102265050841116))) (node (node (node (lf 10000343173) (lf 13422420040) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 125907840344261) (lf 7449747505)) (node (lf 927837191354318982) (lf 129204361732267) (lf 15906480269) (lf 3162383)) (node (lf 396334361072549908) (lf 3691421747) (lf 15101305037) (lf 3195245)) (node (lf 14966579355) (lf 35738356244535) (lf 1062977070777794724) (lf 109962437656616))) (node (node (node (lf 22541666164741) (lf 2064463) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113757855876) (lf 1646665) (lf 141304224653533)) (node (lf 14026940553) (lf 130304007577765) (lf 53331750363153) (lf 3277083)) (node (lf 7969822190145161576596) (lf 12349513876) (lf 69825498701855) (lf 12214919222)) (node (lf 35736342700049) (lf 96111964126363120197550110) (lf 1071984270166769830) (lf 1409110))) (node (node (node (lf 92919001391241) (lf 16913317990) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 7969930299079227113608) (lf 140754603065566)) (node (lf 10182728842672787832836) (lf 4228243495) (lf 14832672917) (lf 3326257)) (node (lf 3394345040695296950284) (lf 104465954168998) (lf 436899747296051232) (lf 100065759117336)) (node (lf 106113677893777) (lf 140200551866527) (lf 16040960235) (lf 16912908340)))) (node (node (node (node (lf 1335429) (lf 126456320278586) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 1153027620231119008) (lf 8523735143)) (node (lf 647199) (lf 128104447385737) (lf 6241755205) (lf 3285391)) (node (lf 10256632915856673923090) (lf 3288670225) (lf 15101272217) (lf 3244369)) (node (lf 2080595991) (lf 279255615845777434) (lf 55531981545509) (lf 13892812828))) (node (node (node (lf 11074117765) (lf 125357748158536) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 15369609413) (lf 7382630448)) (node (lf 2214731785) (lf 102816082649251) (lf 647239) (lf 3293455)) (node (lf 84122774184073) (lf 3959873587) (lf 123709890863261) (lf 3285391)) (node (lf 1318945) (lf 35738356211759) (lf 61029808136231) (lf 123156577386536))) (node (node (node (lf 40133852274697) (lf 15033172054) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 44535120437257) (lf 140754468831452)) (node (lf 7674638256168252833928) (lf 1062946280693907620) (lf 123709085556937) (lf 3178789)) (node (lf 1269787) (lf 34638307680295) (lf 105785658223678075989245982) (lf 1105999)) (node (lf 87045020344130017658339344) (lf 106115691405487) (lf 128108608430249) (lf 2064556))) (node (node (lf 7379382255801213173892) (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 1153061708313116862)) (node (lf 10537345173) (lf 11879702695) (lf 51682952798230) (lf 3178821)) (node (lf 88521223397525) (lf 104465886920854) (lf 141302345441441) (lf 10201194520)) (node (lf 123705863905425) (lf 9371810785588483047582) (lf 1941613) (lf 109963377180726)))) (node (node (node (node (lf 872488965) (lf 12885549120) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 1613893) (lf 69826438291503)) (node (lf 1302673) (lf 8560081976655523119240) (lf 14027432133) (lf 3178761)) (node (lf 86871620378758) (lf 106114751783085) (lf 6376104027) (lf 3244381)) (node (lf 6375858207) (lf 549471593488007194) (lf 55531914428452) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 704591) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 1630279) (lf 811059)) (node (lf 5436088337) (lf 1053937981860438178) (lf 1695943) (lf 3277077)) (node (lf 119307817394327) (lf 1482805) (lf 16980353181) (lf 3187075)) (node (lf 53328528793625) (lf 69823350956063) (lf 60480052314150) (lf 139649252048936))) (node (node (node (lf 9740205143287027277828) (lf 17046683734) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10846928735012546469922) (lf 396356904081195016) (lf 69827243532351)) (node (lf 1220629) (lf 1433647) (lf 1008921229322190992) (lf 3211559)) (node (lf 10404369013426501148690) (lf 34088551858214) (lf 1843297) (lf 15301927012)) (node (lf 106113677910173) (lf 106115691372703) (lf 128108541313192) (lf 105565196386356))) (node (node (lf 86321394720901) (lf 22542605918217) (lf 745551) (lf 141304358772929)) (node (lf 99516339626117) (lf 12819226795) (lf 1777753) (lf 3211591)) (node (lf 121506572230805) (lf 106115288719529) (lf 9445746397716005191840) (lf 125354526933016)) (node (lf 8265006124671624773776) (lf 4362584096) (lf 139104127639781) (lf 123157516910646)))) (node (node (node (node (lf 1409392645) (lf 125357211287616) (lf 1409392645) (lf 1409392645)) (lf 10773348921001831055364) (lf 1459208065542299652) (lf 1144045712696787118)) (node (lf 1433735) (lf 1400875) (lf 15906480325) (lf 3178765)) (node (lf 13745439023113) (lf 106114751766673) (lf 1810525) (lf 3277151)) (node (lf 12819112095) (lf 12752216218) (lf 129757943210180) (lf 98967321215016))) (node (node (node (lf 1368199) (lf 15301640271) (lf 1368199) (lf 1368199)) (lf 125905692565637) (lf 1468229559387799623) (lf 8523833403)) (node (lf 10805715085) (lf 97318390292621) (lf 53331750395977) (lf 3277079)) (node (lf 119309428007061) (lf 3557064724) (lf 69825498701915) (lf 10470088732)) (node (lf 53328528777241) (lf 69823216705583) (lf 130857454854342) (lf 12886310976))) (node (node (node (lf 110510650499205) (lf 139653010145376) (lf 110510650499205) (lf 110510650499205)) (lf 100616656707747) (lf 114912455598217) (lf 69827176415294)) (node (lf 15944596496389) (lf 7449485359) (lf 1810629) (lf 3195179)) (node (lf 1286173) (lf 105015777091751) (lf 436900847076180048) (lf 85772107743256)) (node (lf 123708011454623) (lf 105015911309487) (lf 7449960547) (lf 12080300084))) (node (node (lf 95118293049477) (lf 22542538801160) (lf 1925325) (lf 141304291655872)) (node (lf 1237015) (lf 16040583343) (lf 5973401673) (lf 3162443)) (node (lf 990879889489084556) (lf 106115288703129) (lf 6913040483) (lf 92369446043676)) (node (lf 2885984291) (lf 141300197744825) (lf 139104127590573) (lf 139650191573046))))) (node (node (node (node (node (lf 286739) (lf 12482953274) (lf 286739) (lf 286739)) (lf 11476983971) (lf 141300197630113) (lf 1957999)) (node (lf 918828892453707908) (lf 101716168335497) (lf 6241787981) (lf 3227907)) (node (lf 47832447000599) (lf 4362477615) (lf 6510288921) (lf 3342667)) (node (lf 2214846487) (lf 864792845495894168) (lf 13060772241828668530722) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 13893173320) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 15369576645) (lf 7315529777)) (node (lf 1187857) (lf 102815948431523) (lf 8707854109071898083468) (lf 3211535)) (node (lf 396330512580509704) (lf 3959857203) (lf 16980386013) (lf 3244397)) (node (lf 12819095703) (lf 35738356244527) (lf 1892455) (lf 11274936360))) (node (node (node (lf 40133852209157) (lf 2064591) (lf 40133852209157) (lf 40133852209157)) (lf 1368103) (lf 44535120453701) (lf 140754468831452)) (node (lf 11879587985) (lf 130304007577741) (lf 5436416017) (lf 3178785)) (node (lf 7969822186296669536392) (lf 101167217803412) (lf 69825364451415) (lf 12483354682)) (node (lf 53328528744465) (lf 96114251527134608856825886) (lf 130857387475110) (lf 15033794656))) (node (node (node (lf 110511187435657) (lf 139653412798566) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 8560226109437932765320) (lf 140754603065534)) (node (lf 10182836931262867980292) (lf 7449468967) (lf 120960776175764) (lf 3244351)) (node (lf 414348759850500116) (lf 104465954168982) (lf 141302345490649) (lf 102264782405656)) (node (lf 123705863938193) (lf 140200551833775) (lf 15906726059) (lf 139650057355316)))) (node (node (node (node (lf 1335431) (lf 16912957498) (lf 1335431) (lf 1335431)) (lf 55528088969251) (lf 1153027620231053472) (lf 7449927727)) (node (lf 647215) (lf 128104984289417) (lf 7315497029) (lf 3293443)) (node (lf 10256777031044749778962) (lf 4362477585) (lf 14564270233) (lf 3342673)) (node (lf 6375596059) (lf 549473243359494186) (lf 59930162274341) (lf 10469687324))) (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 13758931077) (lf 7248412720)) (node (lf 3288473609) (lf 129204361715875) (lf 778319) (lf 3326223)) (node (lf 101715094462613) (lf 3691405347) (lf 139103322218653) (lf 3309935)) (node (lf 35736342749213) (lf 35738356211743) (lf 60480052543558) (lf 125355600674856))) (node (node (node (lf 40134926016521) (lf 15301640278) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 48933703852041) (lf 16980476124)) (node (lf 1543675923) (lf 1062946280693907596) (lf 123709085524113) (lf 3195173)) (node (lf 32437539397651) (lf 34638307680279) (lf 140202833862815) (lf 1695879)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 128108474212521) (lf 17047060606))) (node (node (lf 7379454313395251101828) (lf 8486322024707295297670) (lf 647245) (lf 140203706269886)) (node (lf 99516071190661) (lf 12819243183) (lf 48384350666774) (lf 3195205)) (node (lf 88521223397517) (lf 106115288719541) (lf 141302345375905) (lf 13892780056)) (node (lf 123708011454617) (lf 1581121) (lf 7315742821) (lf 12214460470)))) (node (node (node (node (lf 1409359877) (lf 13893107776) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 55530505183301) (lf 110621361574202983892762670)) (node (lf 1433745) (lf 8560118005452542083208) (lf 14832771277) (lf 3211529)) (node (lf 100066162565254) (lf 106114751783081) (lf 6241869851) (lf 3277149)) (node (lf 3468267126628559306774) (lf 4501284809600976371738) (lf 486444291670442020) (lf 16912711708))) (node (node (node (lf 7231862348606289805445) (lf 1695830) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 56630687899719) (lf 8188084274)) (node (lf 5436219409) (lf 1053944579064430763) (lf 1827023) (lf 3162391)) (node (lf 101715094462601) (lf 3557179428) (lf 139103053652125) (lf 3219847)) (node (lf 53330676293663) (lf 34638576148527) (lf 131407277777063) (lf 12081004596))) (node (node (node (lf 9740205152083120300036) (lf 125359358771296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10847144907794660253730) (lf 396360752573235208) (lf 69826438225983)) (node (lf 15944596496403) (lf 3288719403) (lf 1810649) (lf 3227943)) (node (lf 102815008792731) (lf 34088551858198) (lf 53332690051153) (lf 15436144742)) (node (lf 123705863954589) (lf 140200686117047) (lf 128108407095464) (lf 109963242962996))) (node (node (lf 95117487743109) (lf 26940786663433) (lf 876623) (lf 141304224555201)) (node (lf 10537312389) (lf 16040452267) (lf 53332287348809) (lf 3227975)) (node (lf 121506572230797) (lf 106115288719513) (lf 9445746397716005126304) (lf 126454038577176)) (node (lf 8265006124671624741008) (lf 35738289045536) (lf 130307900350637) (lf 125356540198966)))) (node (node (node (node (lf 2483200005) (lf 126456722931776) (lf 2483200005) (lf 2483200005)) (lf 10773348927598900822020) (lf 11953940561512800755716) (lf 1144045712428351662)) (node (lf 1433759) (lf 1342130966160039970) (lf 13758931085) (lf 3195149)) (node (lf 18143619768329) (lf 106114751733905) (lf 53332555816989) (lf 3318163)) (node (lf 14966595743) (lf 104466155389082) (lf 129757943210148) (lf 100066832859176))) (node (node (node (lf 1630343) (lf 15302516836) (lf 1630343) (lf 1630343)) (lf 125906229436549) (lf 113263121064070) (lf 8255266875)) (node (lf 11879456909) (lf 130304007577771) (lf 5436448841) (lf 3326231)) (node (lf 119309428072601) (lf 101716973625493) (lf 53332690034719) (lf 11275395112)) (node (lf 35736342732817) (lf 69823216705567) (lf 130857454854310) (lf 13423181896))) (node (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 128107668906181) (lf 69826371108926)) (node (lf 29139004497941) (lf 3154468903) (lf 1810581) (lf 3309867)) (node (lf 18143888236565) (lf 105015777091735) (lf 436900847076180000) (lf 92369177608216)) (node (lf 88521223381137) (lf 105015911309471) (lf 8255299691) (lf 123157382692916))) (node (node (lf 112711552966797) (lf 26391030841352) (lf 1925327) (lf 141304157438144)) (node (lf 30238247673875) (lf 8781505959783715651750) (lf 48934106505241) (lf 3195211)) (node (lf 990878240020267148) (lf 101716973658265) (lf 7181475939) (lf 11544002588)) (node (lf 3422855203) (lf 141300197744817) (lf 130307497500845) (lf 105565599039546))))) (node (node (node (node (node (lf 141839281831940) (lf 123157785346106) (lf 141839281831940) (lf 141839281831940)) (lf 93469629776035) (lf 869299194036617376) (lf 7449960551)) (node (lf 253969) (lf 128105521160359) (lf 7315529805) (lf 3252619)) (node (lf 47832446984211) (lf 35737416572945) (lf 5973286937) (lf 3178833)) (node (lf 4228128799) (lf 864792845361676440) (lf 1876069) (lf 109961632350236))) (node (node (node (lf 13221568645) (lf 13422477384) (lf 13221568645) (lf 13221568645)) (lf 125905692565667) (lf 13490495621) (lf 7382859856)) (node (lf 1140957193) (lf 129204227498147) (lf 1695823) (lf 3244303)) (node (lf 396334361072549896) (lf 3557187619) (lf 15101304989) (lf 3211631)) (node (lf 14966579351) (lf 35738356244511) (lf 61029808365639) (lf 13892911144))) (node (node (node (lf 40134925950981) (lf 17046683727) (lf 40134925950981) (lf 40134925950981)) (lf 30239321546787) (lf 40136939708425) (lf 17181941996)) (node (lf 14027071633) (lf 130303739076749) (lf 6510223377) (lf 3244321)) (node (lf 7969822190145161576584) (lf 12148048020) (lf 69825364418591) (lf 12886007872)) (node (lf 53330676293657) (lf 96114251522628260181950494) (lf 128108608659657) (lf 15302230116))) (node (node (node (lf 110512261177481) (lf 17047715966) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 8560262138234951729288) (lf 140754602934462)) (node (lf 86321931657349) (lf 7449600047) (lf 52232641372183) (lf 3277119)) (node (lf 414348759850500108) (lf 101167352037526) (lf 123710025179297) (lf 105563317338136)) (node (lf 123708011454621) (lf 140200551833759) (lf 16040943787) (lf 102266795671606)))) (node (node (node (node (lf 10872733828) (lf 139650460008506) (lf 10872733828) (lf 10872733828)) (lf 55528894275619) (lf 9445602264933327044768) (lf 8523735087)) (node (lf 1216014783430770704) (lf 6789194545579406164104) (lf 5167947789) (lf 3326211)) (node (lf 10256777044239291965458) (lf 11215908654132681310224) (lf 123709622395033) (lf 3178845)) (node (lf 4228112407) (lf 549473243359494170) (lf 59380406698052) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 16913072200) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 15369543813) (lf 1007715)) (node (lf 5435957257) (lf 129205167055019) (lf 909391) (lf 3178773)) (node (lf 88520954929289) (lf 3691405331) (lf 16980353229) (lf 3342703)) (node (lf 53328528793629) (lf 69823350956087) (lf 60480052543526) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 15435874390) (lf 40134926082057) (lf 40134926082057)) (lf 56628540137507) (lf 396360752573235268) (lf 2089087)) (node (lf 1812111379) (lf 1062944631225090188) (lf 1008921229322191048) (lf 3227941)) (node (lf 50031738724379) (lf 30239992635415) (lf 123160269275294) (lf 1106006)) (node (lf 87046201075363972919820304) (lf 140200686117051) (lf 128108541542600) (lf 100067638165556))) (node (node (lf 1155085) (lf 1384489) (lf 745549) (lf 141304359002337)) (node (lf 10268876933) (lf 16040468655) (lf 423386749323493398) (lf 3227973)) (node (lf 121506840682651) (lf 101717107974313) (lf 9445746397716005191888) (lf 10201251864)) (node (lf 123708011454609) (lf 35738356162593) (lf 7315693645) (lf 13893025846)))) (node (node (node (node (lf 2483101701) (lf 12885606464) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 42336097181701) (lf 140203773485287)) (node (lf 1695889) (lf 8560118009301034123400) (lf 15906513101) (lf 3227913)) (node (lf 1253401) (lf 106114751766697) (lf 8255168603) (lf 3342685)) (node (lf 10805829787) (lf 105015911211163) (lf 59380406452260) (lf 139648446742556))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 1468220762757857351) (lf 8523833451)) (node (lf 2951695242168969035784) (lf 1053944579064422562) (lf 1958095) (lf 3211543)) (node (lf 119307280507017) (lf 3557179412) (lf 1826911) (lf 3309947)) (node (lf 18143888220177) (lf 34638576148511) (lf 128108608413863) (lf 12215222326))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 10847144912193109418018) (lf 396360752573218824) (lf 69827176546398)) (node (lf 29138736029715) (lf 3288719399) (lf 1777861) (lf 3309863)) (node (lf 10604478619) (lf 30239925518358) (lf 53332690051105) (lf 2064519)) (node (lf 106113677910169) (lf 140200686117039) (lf 1925227) (lf 12080242740))) (node (node (lf 95118293082253) (lf 26940786647049) (lf 1486246157188972620) (lf 141304291885280)) (node (lf 12147990677) (lf 12819226791) (lf 6510288983) (lf 3260743)) (node (lf 720662262378037388) (lf 101717107875993) (lf 9445746397715736690848) (lf 16912678936)) (node (lf 1335331) (lf 35738289045536) (lf 139104127639725) (lf 126456051843126)))) (node (node (node (node (lf 4630683653) (lf 16913006656) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 1459221259950268420) (lf 7449976913)) (node (lf 1695903) (lf 96218878664867) (lf 15906611405) (lf 3244301)) (node (lf 18143619751945) (lf 797232803100295312) (lf 53332555702301) (lf 3342687)) (node (lf 10671579287) (lf 12550750362) (lf 127558718357668) (lf 102265856147496))) (node (node (node (lf 1122313) (lf 15435874383) (lf 1122313) (lf 1122313)) (lf 8412526040113757855906) (lf 1035941177416278150) (lf 8255135803)) (node (lf 10805715081) (lf 130303739125925) (lf 6510223437) (lf 3195163)) (node (lf 6789122479188201341064) (lf 101167217803412) (lf 69825498701911) (lf 1409159)) (node (lf 53328528777233) (lf 69823216672815) (lf 1071984270166769830) (lf 1409103))) (node (node (node (lf 110511187370117) (lf 16913301604) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 128107668906121) (lf 141304358887615)) (node (lf 29138736029701) (lf 4228243499) (lf 1613973) (lf 3178801)) (node (lf 51129237069845) (lf 105015642742935) (lf 436900847076114464) (lf 11543969816)) (node (lf 106113677893785) (lf 140200551866551) (lf 7449960491) (lf 125356405981236))) (node (node (lf 918820095555379332) (lf 26391030824968) (lf 15705161932) (lf 3162371)) (node (lf 47830433718291) (lf 1450033) (lf 5973401625) (lf 3244363)) (node (lf 990879889489035404) (lf 106115288604825) (lf 6778806307) (lf 98966515908636)) (node (lf 6644080675) (lf 141300197744801) (lf 139104127393965) (lf 109963645616186))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a63f884f70fe5 0x21ae27b85050edd 0x21b642584fb1051 0x21be27b8501104d) (w 0x14e42ae486d90da 0x147c2b148718a3a 0x15042754873897e 0x18342d748758212)) (q (w 0x13e4276487784a2 0x8c40074879820a 0x21f6319835290f7 0x21ea43fc24d0b5e) (w 0x754051487b8442 0x1ccc36f488183ca 0x1a4434746df8d46 0x1494322468f800e))) (q (q (w 0x1a1439886fe9107 0x11fa442c00708ee 0xc8c19b48878a5e 0x222e19283349113) (w 0x1c342c6870d09 0x1a0c39a86a48d0f 0x1022446c007011e 0x80c15b488f86f2)) (q (w 0xcda448c2d1059a 0x71c1f94893864a 0x225e1098334912b 0x1ab2136c20504d9) (w 0x1be4348c08f0d22 0x16bc31983568d5b 0x226e07b83469133 0x15435187330d25)))) (q (q (q (w 0x75c051489d811e 0x22860f580a2913f 0x209a451c0f10689 0x6ac1f948a589fe) (w 0x8a411e800e914f 0x22ae12685ae9153 0x17ec456c5330c99 0x22c60dc83f8915f)) (q (w 0x16f2459c53f09d5 0x136c2d048b58b92 0x22e6017800e916f 0x168245dc30907ed) (w 0x3c41a148bd885e 0x230626f85a0917f 0x44a461c5330c91 0x23161b18367034a))) (q (q (w 0x11dc35287350df9 0xee432d48c7811e 0x232e0d181569193 0x1ad2466c8a9068d) (w 0x7b40a346b58e66 0x3c427248cf8a1e 0x10942e6859a91a3 0x2356337881891a7)) (q (w 0x3a46bc745001d 0x10942cd48d98e8e 0x2376212859e91b7 0x8bc2cf48df8b9a) (w 0x1b6e39a86da91c3 0x191a471c73f001d 0x1d0400748e58bf6 0x23a6115834491cf))))) (q (q (q (q (w 0x168235fc7350d7d 0x8841a048eb884a 0x23be18a80a291db 0x23c618a825f052d) (w 0xd9a479c3d106c1 0x66c05148f584b6 0xd8247cc2ed11ef 0x97c47948fb84b6)) (q (w 0xf361e680a291e7 0x164a47ec3d50cc9 0xc8c19c48ff8af6 0x240e12d828e9203) (w 0x1042482c8ff1035 0x80400749078cea 0x15b62b681f29213 0xd122dcc5b90cd9))) (q (q (w 0xdf4078890b90f6 0x1bde39586f6921b 0x1912487c2630529 0xd9224cc49b0932) (w 0x8941a0491187ce 0x24562fd859c9227 0x192248bc225068d 0x88c14a49198a4a)) (q (w 0x247617980a29237 0x28a48fc3a10735 0xf241b2492184be 0xa5c10082989247) (w 0xf5c1ec80a2924b 0x24a627b8816924f 0x502495c42509c9 0x24be286892d81d6)))) (q (q (q (w 0x24c612f83db06c1 0xd92499c3e10731 0x66c48e493587be 0x65c48ec39b073e) (w 0x24e629f865a926f 0x11fa1e6c3cb0799 0x7840a0493b8bca 0x19a63348848927b)) (q (w 0x1f6a49fc4f71009 0x87c14749418a7e 0x25161dc88209287 0x251e1f083e30145) (w 0x11fa4a4c2330689 0x19344a5c5f70bfe 0xf6c1cc494d8a66 0x254605683f8929f))) (q (q (w 0xd9237ec6fd08ed 0x96410349538742 0x255e338864692ab 0x193248ac22f1229) (w 0x182c31349598bd6 0x253e150894e92b7 0x25760aa83dd0735 0x195a4afc94f0146)) (q (w 0x7b448349618c22 0x258e1dc8354920f 0x15b24a1c3171285 0x18c432d456d8332) (w 0x259e31d838c92cb 0xfda4b4c57b0b5d 0xe624b5c0ad0156 0x178c30d82fb05ea)))))) (q (q (q (q (q (w 0x11042e5843c92db 0xc34263862c92df 0x25ce39a868292e3 0x41c128824f1119) (w 0x16424bac35506a6 0x14fc32e49778af6 0x1bec23b49798c16 0xbbc05146818d02)) (q (w 0x109c23346fb818a 0x88c2ce405f80be 0x1186212846092f7 0x28a4bec3af07e1) (w 0x10bc2cf497f8222 0x171c46e4981846a 0x19fc39986ae91bb 0x28a357c00701c6))) (q (q (w 0x26160ce8983818a 0x1b9e354872b0dcd 0x24ea1e3c08f078e 0x2c121493b893e) (w 0xf241cd423f847e 0x261e126827a8487 0xa424c4c24d04f1 0x414429498b8b92)) (q (w 0x263e1268352931b 0x22824c8c4c108a9 0x17244bd48a183b2 0x264e15482ce92f7) (w 0x4924cac62f0b21 0x5624cbc04f0a0e 0x1a2c3804999833e 0x10ac2d0468b88ee)))) (q (q (q (w 0x266e12d83628e03 0x1672097c12f051d 0x5640bc499d8b92 0x26860278128933f) (w 0xe841b149a38376 0x269e18483f8934b 0x11da4d4c1b907e5 0x13042b146ff8dfe)) (q (w 0x26b611c83469357 0x26be11983790681 0xd8a4d8c1c107f1 0xba415a49b384c6) (w 0x26de0d18158936b 0xd0a18fc31f0819 0x15ec2d649b981ee 0x23a4dec4351377))) (q (q (w 0x140c4d146a58d4a 0x26fe28189aa9347 0x1b7e18786df011d 0x28a4e0c4e708a9) (w 0x16c24e1c31b0626 0x4141aa49c5886a 0x231612d88c4938f 0x24024e4c24504f9)) (q (w 0x3f444649cb8426 0xc8c19a49cd8202 0x272601f89c8939f 0x27462c085831109) (w 0xdaa4e9c209051d 0x97c1b149d58742 0xd9417b88f693af 0x130c22a48f786ce))))) (q (q (q (q (w 0x149c28484e493b3 0x277627b885293b7 0xe8c4e349df90b6 0x278e191835693c3) (w 0x9fa4f2c24506d5 0x1c1423b49e78426 0x27a61bc833e8e0b 0x26c24f5c51109c9)) (q (w 0x128403f49ed8612 0x23ce1b988f293df 0x24ee324893b0c8d 0x13b234bc7310d2d) (w 0x1a414b49f181f6 0x27d6082812493e7 0x1bba4fbc2d70c51 0x19fc00346ef8e62))) (q (q (w 0x7740bf49f98e66 0x14e427449fb80ee 0x27fe033829693fb 0xb22500c2a5040d) (w 0xaca501c21f054a 0x1d140514a058bce 0x2826260862c940f 0x28a505c0630195)) (q (w 0x23ba506c3e507ce 0xf4405148ef863a 0x3ec2754a0f87a6 0x284e30286589423) (w 0xd941b181111241 0x12dc25985c29243 0x285619188968b87 0x201c407853f1009)))) (q (q (q (w 0x2866191898e942f 0x101a50dc2130f8d 0x139c2d84a1d8706 0x28861a884ec943f) (w 0x23a354c72b0d51 0x288e1e286e78dce 0x502512c3030616 0x1b32513c0fb007e)) (q (w 0x182c2d946cd8e6a 0x12c42bb4a29849a 0x185c3324577896a 0x1a8c39986c49457) (w 0x72e04781cb145b 0x502517c6050b89 0x11142744a3181a6 0x28b40474a338ab6))) (q (q (w 0x151c2a288c6945b 0x28de0ab839a946b 0x28e63ae82130ee5 0x281a51dc2a90731) (w 0xec1b04a079006 0x28fe0518a3d8072 0xdaa520c0110d0d 0xb32521c0390076)) (q (w 0x1b02522c49f0942 0x544342c0070d0a 0x29261538206948f 0xce2525c2a50731) (w 0xdaa526c5910c66 0x1ccc36545b98b72 0x19fe003821b0cfe 0x23e2365c6330b21))))))) (q (q (q (q (q (q (w 0xa9c16548f9818a 0x182418588c6949f 0x20e2528c6270c5a 0x1641474a538ae2) (w 0x295e05a86de94ab 0xd5a341c683000d 0x1b9c1e14a59820a 0xc9c10886868dcf)) (q (w 0x18143364a5b8652 0x1c4b986b694bb 0x1aa6354808e92e7 0x25a252fc10509d5) (w 0x12c45294a618c16 0x5cc0ab4a53896a 0x281617a8a0482e7 0x15422a7c4b50a9d))) (q (q (w 0x12dc30e4551896a 0x186e25b861a8c3b 0x1862134c03b04d1 0xec1354619896e) (w 0x9b6178826c84d7 0x44a08ac0390229 0x12c426741138072 0x134e25884d2899f)) (q (w 0x1aa268c4b109a1 0xdc036406b806e 0x261625a898480db 0x19b237dc4b70df5) (w 0x12a42644a6387be 0x152625685488993 0x18522a5c4ad0a95 0xdcc4784615895e)))) (q (q (q (w 0x258e195896291e3 0x264a2b6c0c70ad9 0x143402f49938bee 0x24de04f893680bf) (w 0x24824b6c4b712d9 0xc24512492186ee 0x28ce27a8a32944b 0x1a344c689000d)) (q (w 0x1a9c04740078d1a 0x1a8e351808e8d1b 0x11da047c6ab011d 0x1c842c244778e06) (w 0x190639b86408b0b 0x1a72351c7330d45 0x1cd4376469d8e6a 0x1aae39a87108d4f))) (q (q (w 0x1a0a376c7350e45 0x1cd437e46838e6a 0x1bd639886f48dfb 0x1ae2358c7310d61) (w 0x1cc436746b98e62 0x1b5639886d48d9f 0x1a344c72b0d11 0x1c7404740078e3a)) (q (w 0x11de38e8476811f 0x1a8234cc6e90d31 0x1ba435e46a18dd2 0x1b6637486d88d7b) (w 0x10da371c6e90dc5 0x12ac21c44378956 0x10ee255843a8873 0x10fa374c74d001d))))) (q (q (q (q (w 0x12cc21e443f8966 0x11062598440887b 0x3a136c03b04d9 0x1d2c0074703807a) (w 0x1c763a6847e8e23 0x3a390c4b312dd 0x1cf400747238e92 0x1cc63ac800e8e57)) (q (w 0x3a399c753001d 0x1d5400747358e76 0x1cee3a7800e8e6f 0x3a4b7c743001d) (w 0x1d5c0074a658e72 0x29a63a8800e94cf 0x26aa49bc099126d 0xb403f49ab8a02))) (q (q (w 0xa9437480a294d7 0xc8c1a94a6d8542 0x29c6191835494df 0x29ce3bd82130f21) (w 0xf3405181550739 0x29de2be863494eb 0x29d6189831b14e9 0xe6253cc0590195)) (q (w 0xca43434a7b87be 0x148c2524a7d864e 0x1da2265c4210996 0x1dba53fc5050a02) (w 0x1da2540c4fb0a0e 0x20d2452ca81114a 0x13fc3b84a8189ee 0x1cea541c86b1096)))) (q (q (q (w 0x20e2542ca6509fe 0x20e2543c8250a02 0x18041684a899502 0x101a300c42f0066) (w 0xd92545c31706fe 0xdd420389c30222 0x96c1034a8d8792 0x28fa547c2a5043e)) (q (w 0x15c2548c3190622 0x28c2330c5790cc2 0xc8c538833701f6 0x2a4e388888c9463) (w 0x50a54ac6170bd1 0xd5c07d8141050a 0x20dc4464285848a 0x2a6642a820f152f))) (q (q (w 0xd4a54dc19f0229 0x2a7e1958a9d8492 0x2a8625586ad0875 0x205a551c2471399) (w 0xed454f4aa5820a 0x2a8e1248aa2953f 0x2a9e02785031321 0x2aa600386dd0539)) (q (w 0x12fc4634aab8bbe 0x2abe027827e955b 0x2ac602481c50251 0x2ace29d8543118d) (w 0x1b0c14e81510729 0x1b7604786a90dba 0x93455ac57b0b61 0x1a3437a8438956f)))))) (q (q (q (q (q (w 0x2aee30586589573 0x1bf255ec433089d 0x12ec5594abf8c12 0x18ec55d4ac18986) (w 0x2b1631d89389587 0x44a563c7ef08fd 0x2b261b18367034a 0x11fa565c5e30c31)) (q (w 0xea449c4acd8fb2 0xecc3464acf8c76 0x17144204ad18762 0x2b5640a847e95a7) (w 0x104420583d31385 0x2b661d489a895af 0x90256dc5f30c99 0x171c2cd4add8056))) (q (q (w 0xef432d44238846 0x18242f6862895bf 0x18ac2ac865c95c3 0x17b42be859095c7) (w 0x2b9e305865695cb 0x299a574c6f90875 0x2bae3e58237044a 0x2b0a576c3a10cb1)) (q (w 0xea432d4aef8752 0x2bce2f786fe95e3 0x28ba57ac237067d 0x17ec3264af7848a) (w 0x2bee30285bc95f3 0x196257ec7a708fd 0x2bfe31d83bb0c1e 0x18b431484bf157d)))) (q (q (q (w 0x18ec2a18ade957f 0xc2c26380b69603 0x12b432b40b78092 0x28b40e74b03895e) (w 0x61c0c4865a839f 0x18ec0c88ade960b 0x2c1e4b9810e95bf 0x1f4a05bc1c5016d)) (q (w 0xfc2584c7e50ce2 0xfca585c301074a 0x1f12586c1b1074e 0x204a587c8550472) (w 0x1582588c8470ce2 0x2082589c4a9095a 0x19d442d48d591aa 0x14f42ae4b158ce2))) (q (q (w 0x2c5e1b683428a7b 0x9ea58cc5830b61 0x5c13e4b1b809e 0x7041f94b1d84f2) (w 0x2c86192838e963f 0x18b455f84c70d49 0x2c8e0df8562957f 0x2c9602481c30251)) (q (w 0x6cc593c18f0245 0x2cae1b683409653 0x1a92596c20d0b21 0x1eea597c3c1077e) (w 0x17dc5664b318612 0x2cce3da85ff159b 0x2cd602481b70251 0xea459bc30907e1))))) (q (q (q (q (w 0x2cee422847e9673 0xd8a59ec6050bd1 0xedc1aa4b3f87aa 0x2d0e246862c9683) (w 0x9f25a2c25704f9 0x9fa5a3c27f03f2 0x1a325a4c043042a 0x1efc4634b4b8386)) (q (w 0x2d3e2e3859c969b 0x189a596c57f1659 0x156a5a8c4a9095e 0x238a5a9c4a9095a) (w 0x8f411c8b558452 0x49a5acc34116af 0xfe25adc1b30202 0x263a5aec3070386))) (q (q (w 0x185c3364b5f8656 0x2d8e087812696c3 0x1a925b2c20b0d05 0xec41f846db8db6) (w 0x15fc3434b678602 0x4045a04b698dfe 0x15f42c74b418656 0x60e0c1838e96d7)) (q (w 0x18d25b6c21d04f5 0xfca198c3310afe 0x15720c1c3a70306 0x1a325b7c1850322) (w 0x263a5b8c3b7076a 0x2b125b9c32b0772 0x176c31a4b758772 0x2de618488b096ef)))) (q (q (q (w 0x2dee3c980f30e6d 0x9a25aac23d16a9 0x14fc32b42f985f2 0x2dfe126827c96fb) (w 0x2e0620d86a70d29 0x2e0e196832f0d05 0x2e1608180ff1119 0xd9a5c3c2b1040d)) (q (w 0x99c4bf4b8986e2 0xdd4507836306ca 0x2e2e318865892ff 0x4a25c6c0dd066d) (w 0x10da5c7c04301b6 0x16bc2d6824b0d5a 0x10dc37a86fe8d5b 0x2e4e12289a49723))) (q (q (w 0xd525cac22b0681 0xaca5cbc323075e 0x292c5334b99840a 0x2e7610b83389737) (w 0x10da5ccc2f11731 0x2e863418b9f8de6 0x1a240c786bb0219 0xfca5d1c35706a6)) (q (w 0x2e9e1d68ba5836a 0x59c0b2801b00e1 0x19d448c401b8a32 0x2ea611989e89233) (w 0x2eae113823b001d 0x221a5d6c1bb0245 0xdbc46248879006 0x19242fb8886975f)))))))) (q (q (q (q (q (q (q (w 0x10d440248878c8e 0x2ece07788d69763 0x13b24bec30912f9 0x71c1fc4bb5886a) (w 0x2ee629f855a976f 0x18aa5ddc19d0a9d 0x146c3244bbd8982 0x2f061098976977f)) (q (w 0x13aa5e1c0dd1345 0x2ab25e2c10509f2 0x18e432b4aad898e 0x2f2617f828e978f) (w 0x231a5e5c0e90685 0x18dc5594bcd8c72 0x2f3e3058abb0cba 0x2bca5e8c1c907f1))) (q (q (w 0x25941a94af38bda 0x91413187e7075e 0x2f3631b8bcc97a7 0x2afc55684910ab5) (w 0x183c3048639118e 0x197449c81b50392 0x18bc2d64bd587ee 0x13042b04bd79576)) (q (w 0x2f6e132836a97b3 0x2f7629f8541078d 0x26ea4dec60b1379 0x10d422a4bdf8c16) (w 0x2f8e066810a97c3 0x2f825f2c60d0c55 0x16ca5f3c04d098a 0x179415b4be9848a)))) (q (q (q (w 0x8b403d82d10592 0x2fb6260895a97d7 0x296e19d8a5b066d 0x2fbe3078609118d) (w 0x165a5f8c21304f1 0x31c2314bf38426 0x2fde53e863497eb 0xcd25fcc19906c9)) (q (w 0x35c19b46cb8d96 0x1a94346868314fa 0xcd406f8a7c97f7 0xc9c19a4bfd8676) (w 0x300607d836697ff 0x300e2a08539118d 0x101a5e8c30717a1 0x9e2602c3a10356))) (q (q (w 0x30261268c078612 0x302e1a982710669 0xfc2606c0eb09c9 0x16c2605c3231816) (w 0x2e0c1ab4c0f9762 0x304e5c186a49823 0x305612482471119 0x13ba60bc1c5024d)) (q (w 0x18444634c19886a 0x244608889109837 0x158260ec43509d1 0x107a60fc0af0156) (w 0x2fe437d4c218032 0x308e1ea840b0812 0x309605680af0c59 0x28a0b1c15302c5))))) (q (q (q (q (w 0x1a0a613c1e303a6 0x85c614c33701b2 0x163c2cb863303fe 0x83c3434c2b8c4a) (w 0x104c61586a4985b 0x18cc2c94c2b816a 0x13ac4024c2f866a 0xfcc0c781931863)) (q (w 0x30ae4008c2b035a 0xcdc06c80e10d0d 0xcda619c6330afe 0x29f46144c3581b2) (w 0x30aa614c20f042e 0x13ec4024c2b860a 0x2b441738614986f 0x13ec61583f10c52))) (q (q (w 0x149428584e5100a 0x200426084c5100e 0x34c394857d0af6 0x1d9461983350b12) (w 0x2034319833701ba 0x11fc12e8a48898b 0x109c4018745001e 0x172c034846b0842)) (q (w 0x1ee426287ff0a1a 0x82410987650f3e 0x18cc19b833501ba 0x11ae25c857b1016) (w 0xa4c402854717a5 0xbfc186868d0c2a 0x189c316806905b6 0x84c2c487650f3e)))) (q (q (q (w 0xcd439480dd0412 0x18cc4008c33066e 0x11ac2bd880b0afa 0x2f4e3198896898b) (w 0x202c26285cb0f3e 0x13ec21d44c58af6 0x2542615c45708a2 0x1a546158051037a)) (q (w 0x3842c586830de6 0xcdc19a80d901ba 0x11ac26287ff17a6 0x11ae319857b0afe) (w 0x1316131837706c5 0x19122c5c3230fce 0x163c40785eb0cde 0x1394343841315a2))) (q (q (w 0x162c19b80d301b2 0xfc41d0850b0a4a 0xfe40dc81bd0eca 0x85c107846b1002) (w 0x26c440382130f3e 0xb4c3464c2b901a 0x18c0d681bd140e 0xd9c14783f30222)) (q (w 0x20042c583770742 0x30ce19187e704c6 0x48c1f980fb13a9 0x30cc3b281b90a0e) (w 0xc8c53e87e704c6 0xc3434649d5866e 0x13143f383ad1867 0xb641d087651002)))))) (q (q (q (q (q (w 0x1a9261cc80b0f3e 0xfcc0d681bd060a 0x37434386831872 0x30ac17f89d501b2) (w 0x8243ff88011016 0x84c3cf8217041e 0xb6c16b85ae93ab 0x30e653e8c349857)) (q (w 0x6f4615868d0d0e 0x163a61dc3f3035a 0x14540a94c3d8c42 0x6f4054816102d2) (w 0x145437f40a9810e 0x6b4303816102d2 0x105405486a500e2 0x1b5c12985af187a))) (q (q (w 0x1c341869f0d82 0xcdc191832914fa 0x30ac10b820f0426 0xeb41298c0e82c3) (w 0x84c40086a51876 0x11ac6158217041e 0x2ec65d884548a2b 0x1b5c28a80b5015a)) (q (w 0x58406c80070d06 0x85c107846b1002 0xeac3464161986e 0xfe41f881ad037a) (w 0xcdc06c86868a2b 0x14561918515181f 0x94c61ec6d50d19 0x10d42d685b105ce)))) (q (q (q (w 0x6b40de8515100a 0x58440083f907e2 0x84c107821713aa 0x20320b0c7ff08d6) (w 0x145628584e50a4a 0x34c06e84130eca 0x26c4403833b0b26 0x1a324eac16108d6)) (q (w 0x158c2ae80b50326 0x2b9437f4c3f85b2 0xfcc61f851d1883 0x200428a88070382) (w 0x104c20a86870eca 0xca406980dd01c2 0xcd419d8593064e 0x27540b087ff08d6))) (q (q (w 0x106a0b0c7ff186e 0x1bac2c98591091a 0xc9c19480e113f2 0x11ac28ac3350676) (w 0x5124eac1610886 0x51a61bc1490332 0xf1a621c3770222 0x2b45fd4c45815a)) (q (w 0x3742828b290252 0x1a32594c2d90382 0xb641918ba7181e 0x303e0e083f907e6) (w 0x188c1e381930ac1 0xa3c12285af0c16 0xc3460787e706ee 0xbfc1f982d91002))))) (q (q (q (q (w 0x24fc03481c107f2 0xfcc1fc8b290eca 0x58423588010382 0x1e7c10b820f0412) (w 0xfe2594c9d50426 0x311e0de8c0f861a 0xcdc06c86870d1a 0x200419183ad0756)) (q (w 0x22845d981489893 0x200c3a2825f04b6 0x22846214bb386ee 0x2ecc14783111522) (w 0xe8462487e706ee 0x1a428488030e8a 0x2a4661d83f09143 0x1545fd818f0241))) (q (q (w 0x1a0c36086950152 0xfe41948a7d1856 0x1d9406e81b9066e 0x2ca44038a911142) (w 0x584221846b1002 0x1e7c10b820f0412 0x2a64ea87b90426 0xa4c07d803f0241)) (q (w 0xc8c3f3826306d6 0x3740b085cb0412 0xfcc1fc82ff0742 0x1e7c054880b0372) (w 0x37419b89d50426 0x1b061bb890e88d7 0x143445088a71461 0x1a436087e70f72)))) (q (q (q (w 0x5842e5846b0eca 0x84c3cf80a91016 0x275410782170412 0xfe41d58c329143) (w 0x1f9c4008ba707e6 0x228440381c10d82 0xc8c19b80d90d0e 0x1d9403486c10fce)) (q (w 0x2a440585cb08d6 0x84c10782170f3e 0x2a60b089d50412 0x5864fc86eb0835) (w 0x84c2218bd30a29 0x145629c8a3288d7 0x1644450c5eb0c8d 0x156a487cbd30426))) (q (q (w 0x1bfc4eac51d0a76 0x2b9407085ef14fa 0x130419a833b0b22 0x19c4403880f0a02) (w 0x20045e9890f0cea 0x1ffc10980a90ffa 0x11ae3cf880d08d6 0x1ee2487c4ff1009)) (q (w 0x2a43fe8675110e 0xdfc18b89069463 0x28c6518880c920f 0x310c47d805d11ad) (w 0xc5450780a30222 0x28ce4018745063a 0x26aa342c68502a5 0x29bc3ff8b2f037e))))))) (q (q (q (q (q (q (w 0xa3c14c82450b96 0x14fc21d4a919002 0x1404260855b08aa 0x2a4401f80690ffe) (w 0x173a548c6f31016 0x914148828f00d2 0x16942bd860b0b5e 0x221c338880f1522)) (q (w 0x3643dc8683062e 0xcdc104820f042e 0x201c2c38323066a 0x1ff41bf880d1462) (w 0x2ec2548c46b0152 0xfc03487ff0982 0x8b446b4b29927e 0x16bc122828f1286))) (q (q (w 0x221c338880f0c16 0x15ec59487b9062e 0x28c4403837f101a 0x221e05487fd08d6) (w 0xa5c18e889f1465 0x172c034850d11e2 0x98c1bf88030e8a 0xda60888368913f)) (q (w 0xc7418a8a0f0146 0xf5450b494386fe 0x130419a855b0b16 0x227c3ff828f0412) (w 0x28c4403837f127e 0x221c40582631286 0x1ff42358a910fce 0x162e3a288030152)))) (q (q (q (w 0x162c0318a0f0989 0x2a443f388871016 0x2a43fe88030e8a 0x1464342446b88d6) (w 0xc9c194821716de 0xcec09181650aba 0x3740dd8505171a 0x28c4403846b0eca)) (q (w 0xb7c0c983c288d7 0x17b432c86570bc2 0x1bfc338880f0c12 0x85c53e86490dca) (w 0x146c05487fd1002 0x28c4403851f0a3a 0xc8c3198631101a 0x38453e8c4085bf))) (q (q (w 0x147440082df0676 0x28c4403846b0a3e 0x131631b863485bf 0x19242be8671101e) (w 0x38410786870dfe 0xb7c19b833501b2 0x146c05487fd1002 0x201c235851f0a3a)) (q (w 0x2da2054c80d1462 0x13042ad42df8afa 0x162e122828e88d7 0x1572262c4c50dfd) (w 0xce2342c51d0a76 0x1d16109832901ae 0x255a443c2290681 0xbdc103489f8bf6))))) (q (q (q (q (w 0x140c094493f85e6 0x65c4c14a31809e 0x28ce1d7865a9307 0x14fc2d6862f0cad) (w 0xcc0074a91886a 0x2da63c5847e9653 0x8d411187030b81 0xa4406082949763)) (q (w 0x10fe2db843e8183 0x4a22dbc26506cd 0x13925d9c0df008a 0x44a619c0eb0a1a) (w 0xb544464c3b833e 0x7241f7838d03f6 0x2ab431185e09883 0x12dc25a86629893))) (q (q (w 0x31362a1865a9897 0x1022627cb2f0d4a 0xee45614c518792 0x309e613840698a7) (w 0x1cc262aca050cd9 0x134a62bc2210462 0x8d414c4c59892e 0x184c32c4c5b80c2)) (q (w 0x67c1214c5d8762 0x97c613831d0146 0x309e1e4836506c6 0x186030842908c9) (w 0xa6262fcc3b06c9 0x318618c8059045a 0xd8a631c5eb0b39 0xc82632c25f07ca)))) (q (q (q (w 0x3a190c2910182 0xe844cd4c6781f2 0xe401d836698d3 0x2f261048bc898d7) (w 0x299a636c0f914c9 0x1992637c2210462 0x6941b14c7187be 0x14fc27441a586ce)) (q (w 0x105420c888498e7 0x31de261845698eb 0x158263cc57b1389 0x182c5484c7b8986) (w 0x25a45c9897898fb 0x31fe63e87da9727 0x1924323849f1599 0x320629f8bd8959b))) (q (q (w 0x320e12f83db06c5 0x10f2642c3c906c5 0x17ac313443d807a 0x32262f98646990f) (w 0x1702645cc7d0f51 0x28bc3134c8d8b92 0x323e28d864c945f 0x2e4629f853b1721)) (q (w 0xb4252ac22d14a9 0x98c6464c918bf6 0x18462c85a29927 0xaca62cc5cd0852) (w 0x32561e5839f0406 0x32c252816f02ad 0x9415c82bf0736 0x134215cc0750066)))))) (q (q (q (q (q (w 0x189462444938926 0x31fe63f87d49893 0x164a64bc84908fd 0x51a64cc419042e) (w 0x326e0498063022a 0x2d7a64ec2250e61 0x3845b24b5f8746 0x113a5b2c337066a)) (q (w 0xe8c1f94c9f8982 0x41427c8bac9943 0x328e2fb864689f3 0x1b2652c2a9073d) (w 0x30dc08a4ca7817e 0x32ae11883449953 0x10c6094cad81da 0x8141354c138092))) (q (q (w 0xe940e4868c995f 0x293a658c3f107f2 0xf42204a4f844e 0x1c8601e87208883) (w 0x10fa535c49d14d5 0x200c23f443f8076 0x32d63e0847e9967 0x24da46acb1511a9)) (q (w 0x173462d49378126 0x1862e68060962b 0x293a52ac31914a9 0xc945c64a4f8bea) (w 0x32de1818be498b7 0x2ec2462c00d1189 0x31ac47b4bb18b92 0x2fae0058bea91ef)))) (q (q (q (w 0x2e42613c373184d 0x8d462c4b91895a 0x2ace2568ab298b3 0x300a51ac4ad1469) (w 0x12a45564c03895a 0x2fbe2578bee955b 0x2b025eec4ad17b9 0xb43004ac1895a)) (q (w 0x30fe5898c3e8c03 0x2942624c4a91891 0x14fc5ea4a5196a2 0x2ebe0068bae97ab) (w 0x305a300c42d0c01 0x91457d4cb98092 0x280610f8a0095f7 0x73265dc965131d))) (q (q (w 0xdd41b24a2d945a 0x8441058686997b 0x81c17983e8997f 0x49a660c1a506c6) (w 0xebc3fa4cc3809e 0x8dc4b74cc590c2 0xe62664c225198f 0xa841644ccb8bca)) (q (w 0xabe1578398999b 0xaba667c23d068d 0x12409342af8796 0x196c17386568797) (w 0x334e03d82d099a3 0x25ba66ac2391135 0x1eda66bc2210462 0xf3c1cc4cc99992))))) (q (q (q (q (w 0x1a0c369825699b3 0x2cb4181841919b7 0x2abc13d89770b2e 0x33241a34cdd809e) (w 0xc2c1818ab29993 0x33860708a7c99bf 0xcec19a830715a2 0x2b1a671c3f907e6)) (q (w 0xee41a94ac78a5e 0x5f405d808099cb 0x1344ec4ce782f2 0x191c24f864893b3) (w 0xbb453a83ea99d3 0x33b62fe847e99d7 0x17a2677c2251135 0xfac49f82fb058e))) (q (q (w 0x251c1cf81a112be 0x1f403b847f079a 0x330a678c2a5001a 0xc8c4e34cc3820a) (w 0x33b62fa8cec99e7 0x1eaa67ac2a5073d 0x17f43804cf78612 0x33b41674701844e)) (q (w 0x24fc0514cf9844e 0x24fe10f8a030632 0x33ee42f897710c5 0x14c42524cfd9186) (w 0x29ec30e85e908fe 0x28642c987f90826 0x1ec43f188630af6 0xbb405180c90742)))) (q (q (q (w 0x33d42f582cd0342 0x341528cf119de 0x33fe59b881a894b 0x29d41d084a50f5a) (w 0x33c467c85eb059a 0x33e467e800d054a 0x129667888c3054a 0xe843f1821319fd)) (q (w 0x33f41f887a099fb 0xb2417f8a750742 0xa9467c84a50412 0x33bc67888c3001a) (w 0x3467a81a1127e 0x13640bf44a599e2 0x19f433c85270cc2 0x33d40d080a30192))) (q (q (w 0x253447c82ed14ea 0x129400682a519e2 0x17ac1048cfa894b 0x33e425282cd0592) (w 0x1296678894d054a 0xb242f582090b21 0x129452544d9859a 0x19861d083f0894b)) (q (w 0x280233cc94d0f61 0x33c4525493f84ba 0x1f8c5f8885e99e3 0x91410082c905fe) (w 0x253467782a519f2 0x129449f8cf10cf2 0x34c298817e99f7 0x1fe454a890108fe))))))))) (q (q (q (q (q (q (q (q (w 0x81c161820919d6 0x129467787e319f6 0x33c447c8cf50342 0x2534152800d1496) (w 0x11fc59e8ae299d7 0x2b8e293853110b2 0x5fc07583871591 0x29ec43383f715c6)) (q (w 0x2534677881f19d6 0x29d417f83a1127e 0x129467d82070586 0x292c67888f9054a) (w 0x2f4c26c42c3801a 0x19e416187e310be 0x33bc4a684a5127e 0xb0e1528cf119f2))) (q (q (w 0xd8a252c97317c5 0x4b61328bdb025a 0x1f8226cc3a11495 0x28a33cc85d0426) (w 0x295a4a6c1a51906 0x197431486270322 0x1f64191835510ee 0x5c42f5860b122e)) (q (w 0x280c16588490fde 0xe7c66c83a10792 0xa9410f8a4b062e 0x5c62bd8815094e) (w 0x312a4b9c37911d9 0x5c43e04a038ce2 0x295e069888882e3 0x193453ac5fb0f81)))) (q (q (q (w 0x5c441e853315c7 0x2cf6338866a82e3 0x14b42ba4cd9879e 0x2102675c67503ce) (w 0xcac672417182e2 0x33c6082883499cb 0x33ee0bf80f30dd1 0xd5a67ec4ff1069)) (q (w 0x1ba267fc32f01fa 0x19b2680c34701f2 0x1ba2681c4b5096e 0x25cc1bc83410462) (w 0xd0401786e89a0b 0x341e1b7834311da 0xd8a684c3a10cd9 0xebc1a94d0b8cc2))) (q (q (w 0x3341ab4d0d8646 0x34461b78b949a1f 0x18d2689c21304f5 0xdaa68ac63b064a) (w 0x7b42bb4d1784d6 0x3466292856e8aef 0x1db42bbc50b0aed 0x20d4661876c9a37)) (q (w 0x15d428584f30356 0x330e25884b50ade 0x330a68ec2450b89 0x8dc3744cc38a4a) (w 0x30142ae4d1f844a 0x2c5a602c53f1272 0x32643574d2181ee 0x34961a884ea9a47))))) (q (q (q (q (w 0x2e0c13d801d0249 0xefc1e08c4f1826 0x129c1ab83591972 0x27a611589e8989f) (w 0xd62669c22d19a5 0x34744204d27849a 0x12dc6844d1d86a6 0xbfc3304d09896a)) (q (w 0x5cc10183468cc3 0x11f41cc839b0566 0x22fa694c0a1013e 0x14fc41a4d2b86e2) (w 0x34be1d18b1e9a5b 0x266a698c9c71069 0x92c13e4d3386ee 0x34de1b883429a6b))) (q (q (w 0x2da269cc4e30b41 0x8141344d3b9186 0x34fe076833e9a7b 0x21126a0cb7d1069) (w 0x14cc6a1c5eb0c9a 0x286468e4d45908a 0x342419184b3096e 0x20d45448bd49a13)) (q (w 0x154c6848849075e 0x312a684c309094e 0x20e44be88490cde 0xe12625c8451a12) (w 0x34261a3834101e2 0x1f641a483ed04de 0x9345694c4b9896 0x312c1048279048a)))) (q (q (q (w 0x312e18484b3096e 0xd1a68ec13b0681 0x191c6948173057e 0x34ea694c09f0c92) (w 0x19ec41c83091362 0x11e41d08d0307da 0x3a469b4d3b88fa 0xc2469d83f09a8f)) (q (w 0x30f661e82569a77 0x55a670cce10675 0x1b240e68d4982b6 0xec4253809f0d52) (w 0x14b44ac46c98766 0x6f40598b690c5a 0x154c18483f90d92 0xea4659839b1a76))) (q (q (w 0x11e41d08d031092 0x34ac3ec46c988fa 0x12dc10285c49a97 0xe1c62f4d4d8966) (w 0x45c1f6826f0666 0xacc15f8d0098bf 0x18a4305884117b6 0x14943268c3b0bd6)) (q (w 0x340c42480a108fa 0x317c3ec83990736 0x32cc36481170736 0x11e468188490752) (w 0xc2469d83a108fa 0x211462587ef166e 0xbc53682b28d93 0x11f45958b170406)))))) (q (q (q (q (q (w 0x1d34050809f012e 0x29323a6c3c90732 0x2f4c2c84a6d8426 0x20f4625c21317b7) (w 0x21143268af90bd6 0x27c0ab88450a66 0x1d343ec83c90736 0x1d363e086c9102a)) (q (w 0x1a1c24780b70d19 0x2fcc5968cdd02c2 0x1d1419c80df1a86 0x129c57c883d0426) (w 0x33ac41c8b010a66 0x316c1928b690f82 0x11f425884b508f2 0xd243648815108a))) (q (q (w 0x123e3a6880315fe 0x317e3648d211029 0x3ec5f78aed06c9 0x6ec342812310e6) (w 0x20e2576c63b1602 0x2da459a8aed1232 0xdb458b80d318be 0x11e467e848f0fb2)) (q (w 0x21243a6880308fa 0x211436488151406 0x15de33a8576891f 0x1b2440a8aed908a) (w 0x33760df856098bf 0x1a9429f8cfd898e 0x1a0c41a8aff1602 0x36407083350416)))) (q (q (q (w 0x34c69b87d9064a 0x224c6a54d3b894e 0x317c41c8a891a76 0x280c424874d1006) (w 0x1db442286c9102a 0x224c3ec4c5f891e 0xb140bf4d3b9a8e 0xe8420385330c9a)) (q (w 0x34c3e08835158a 0x33ac0ef88391a76 0x1db41ba8c5f16d2 0x11e45018849091e) (w 0x211423e84b1096a 0x1d3440186c9102a 0x123e5018848858b 0x1b2440a8a031089))) (q (q (w 0x14fc2bb88388e9b 0x34c432d876d106a 0x1d3442483b90c76 0xc8c3648815108a) (w 0x20f22bbc2c50fde 0x21143238a1514ea 0x1fba3a6c2c50fde 0x280e162883d142a)) (q (w 0x170a53ac51b12b1 0x2d3c2e3822704d2 0x34b42ad4b4f8142 0x9bc5a788250982) (w 0x12dc25a8cd91092 0x1d3433a8839058a 0x146c2fd86c9102a 0x32cc50187c115f2))))) (q (q (q (q (w 0x211423e84790aee 0x16bc3178d409407 0x280c420824d0c16 0x12dc25a8cd91092) (w 0x19d441c82c50fde 0x32cc36488150e9a 0x211423e84790aee 0x21143a686751512)) (q (w 0x22fa2bbc6c9102a 0x19d468c474d86f6 0x12d42798a811072 0x330c4124a038962) (w 0x12d4292856f0a12 0x19d416287ef0962 0x2a0642286c9102a 0xe841dc8b3d1091))) (q (q (w 0x123a59ec4b5096e 0x20e459e8835158a 0x205416287ef1502 0x313a5a7c8450d92) (w 0x20e4318834b069a 0x280c16287ef1502 0x2d3c6598cd91092 0x12dc25a847d08f2)) (q (w 0xd2e3648815108a 0x20e41a888b31069 0x33644248a031502 0x1b2440a84b7096a) (w 0x2d3c65988450fde 0x280e162847d08f2 0xd2c5018cf106ad 0x55a1a5c2c50fde)))) (q (q (q (w 0xd2c3b6837b1796 0x205404f83a10736 0x11e45a78cb30d92 0xd2e2bb87d908fa) (w 0x55c68f8c950735 0x11f41bd8bcb0682 0x24e441a4a03813e 0x280c3b68d310c62)) (q (w 0x32cc66c88490696 0x1f645408839169e 0x205416287ef0aee 0x11e425b88450d92) (w 0xd5a162c47d096a 0x19b4424434b982a 0x12dc1e7866c8aef 0x11f423c8cb3096a))) (q (q (w 0x22360fc888c8d93 0x29c453780cd030a 0x2a0600e84a707e6 0x2d3e10d800501c5) (w 0x12cc25b85c90b75 0x1712627c2c50f4e 0x170a62fc84104c6 0x325616287a704c6)) (q (w 0x8623d3c2c50f4d 0xd8210cc0070da2 0x8840074cb386e6 0x17342304cc3868a) (w 0x11863d384b30962 0x346606b80df0d1d 0xd8a68fc9b30f4d 0x34ee3d38d2d86e6))))))) (q (q (q (q (q (q (w 0x10d441280610dd1 0x1e9c25984b1106a 0x9144b485b3107a 0x2104305899b1a76) (w 0x21243d383731a3e 0x2cf41a94d1f9a06 0x2e5269dc8450656 0xe643ec8b9906f2)) (q (w 0x20d408283570646 0x11f43b68d3b1006 0x350612287ef0f4e 0x131c55686df15c1) (w 0x1e2c29f86850ac2 0x6ac0ef88391512 0x313c5458907107a 0x129c23e826d1732))) (q (q (w 0xf041f687a7058a 0x336442487ef077e 0x20d442284b7096a 0x280c3ec824514de) (w 0x347c6a083990fde 0x25cc65686e89407 0x280c69d880295c3 0x280e68f87ef048a)) (q (w 0x2b863d3837f15c1 0x20d43358ac51091 0xcd4104828f080a 0x12dc09f81ed1072) (w 0x211459e832b096a 0x2b843ec87a706fe 0x33660ef8a8a989f 0x13045ec89c11069)))) (q (q (q (w 0x6ac0f688391512 0x1e9c0348825007e 0x16fc56188409383 0x101c338828d1092) (w 0x34c62789c10816 0x2cf425984b71112 0x1f643d3837f108a 0x1f6453880fb15c2)) (q (w 0x1fbc59e8a0315c2 0x1db2146c8451a3e 0xcac59e828d1a62 0xa3668f87ef108a) (w 0x1fba2dfc68f0df1 0x2272347c76d19e2 0x49409180ab002e 0x29c406e83c11202))) (q (q (w 0xe641cd8d290fb2 0x12d467586750f16 0x200c16284a70962 0xa343648849108a) (w 0x270627f8d1f0fde 0x2ed44e088b31071 0x2264128883509fe 0x1a3c3f7876d0c16)) (q (w 0x347c14686c91092 0x280c25984b715a6 0x158431b8aac8d1f 0x2df434283c1077e) (w 0x2a243c589790a7e 0x241c0d581df1072 0x182c42287a71516 0xacc0b881569383))))) (q (q (q (q (w 0x27c23e88411382 0xfb43d382c50142 0x320441c4171908a 0x13ec54589070356) (w 0x172c6a688250566 0x11f441a81710b86 0xe6442287a70142 0x1b24424868f0736)) (q (w 0x1fbc501828d1006 0x34143d341719a3e 0x163c1078c74851b 0x20944ac84a70b22) (w 0x170c2e485cb107a 0x2b843ec8a6f048a 0x4142ad876d0a36 0x1fbc0848107155a))) (q (q (w 0x21041e484eb0c1e 0x18bc31b86390cba 0x24e429f89791006 0x1e9c41c8a89158a) (w 0x170e0b883a1108a 0x414538828d0fb1 0x170c1d08aed0eda 0x316c68d428d82e2)) (q (w 0x12c4675878b0cea 0x1f62347c845096a 0xf24401868f1a0e 0x1e9c2e1828d0fde) (w 0x4e4035417182e2 0xa3c148802308be 0x20d2011c7a7012e 0x131c591406b82e2)))) (q (q (q (w 0x2114035848e82e3 0xea4681884880d7 0x303a22fc3a1051b 0x2bc315448f8392) (w 0x1a3e37a84368b87 0xc344e78a811111 0x1ac40a83f1060a 0x142c2928a528d93)) (q (w 0x6e40e0876d1072 0x241e42283f30356 0x13940348af90861 0x21143d384790292) (w 0x19ec531815892f3 0x1ec4bc850b1186 0xddc075817f02f2 0x1e9c04f84b5096e))) (q (q (w 0x241c3c585330f82 0x20541f981ab108a 0x25e636487ef00d6 0x20f44e0c9bd18bd) (w 0x1e9c25984b715f2 0x20943378849108a 0x294c2848575106a 0x25e43b681c71072)) (q (w 0xfcc36481ab0fde 0x14cc3e084b1096a 0x1ac40a89070f16 0x27044124575908a) (w 0x2be441e87a70966 0x298c42488450a66 0x12ce41a84b7096a 0x1b263d385cb1929)))))) (q (q (q (q (q (w 0xea43f784b31005 0x340c33d44b3875e 0x10d464f49079186 0x2706336867a92f3) (w 0x15d41d0806b120d 0x19bc3354907908a 0x12dc48384b31092 0x1ac40a8845096a)) (q (w 0x2e12259c5750742 0x2ecc186830503fa 0x22c419b833b0246 0x20d43b680dd0372) (w 0x7f627984a70a16 0x2f6431386550aed 0x20e42bbc1c10982 0x12d425b84f303fa))) (q (q (w 0x1ac40a85750742 0x20e4543857683fb 0x15d41d084b5096e 0x15de0358815104a) (w 0x55c1d4839b1005 0x14942b7866f1092 0x12cc3c581fd0aee 0x12c425a84790c06)) (q (w 0x2054422809f08fa 0x20942ba83a100d6 0x149432641fd8b0e 0x1f022bbc8450aee) (w 0x7f42bb878b0966 0x1ac146881483fb 0x26aa146c5750742 0x1494259c8390382)))) (q (q (q (w 0x35143c5864d0a36 0x205442281fd0bd6 0x1e2a0fec82500d6 0x146c29985250966) (w 0x7f441e8ae3108a 0x1ac40a8845104a 0xc3436a8ad083fb 0x83c4b4862904a6)) (q (w 0x1b2442089770c16 0x21241d783b10fde 0x11842b7883d0cde 0x129c25884b50a12) (w 0x1ac40a8845058a 0x1922162c1fd0aea 0x211425a84b71382 0xb142ba806b0742))) (q (q (w 0xb16422864d0bd6 0x12d425b89c10c8d 0x15ec6244461908a 0x1a14420829b0ca6) (w 0x1b241cc85630aba 0xebc1d987ef1512 0x17ec335883d1092 0xc143e084610c86)) (q (w 0x1e2c41c81c107f2 0xb1428d85330a4a 0xe84146880303fa 0x211425a84b70aea) (w 0x33d20fec06b102a 0x8ac1a38d0102e6 0x5ce3e087a7013e 0x19a2146c45f07e9))))) (q (q (q (q (w 0x12d425b83a10752 0x190c0b98803163e 0x1e2c40a85251072 0xada162c8450a66) (w 0x2244165807f0016 0xa3417f87c10456 0x25c23e84791006 0xb140b987a70142)) (q (w 0x14943c588390382 0x2e42288150a66 0x2a04bc3a307e1 0x2e0fe87d900d6) (w 0x180a0b9cd070f4d 0x11e45ca83410466 0x48a146c7a708fa 0x2a2441c81c719e2))) (q (q (w 0x1db440a88450cde 0x55c0b58cfa856f 0xe641cd8a4b0582 0xd1c06982b707d6) (w 0xa341be87c10456 0x28404f864d0c92 0x5cc3f788450f4e 0x27c04b8802813f)) (q (w 0x205400581730fde 0x5ae0fe87d900d6 0x2845f58cef0dd1 0x8c19f40a18f4e) (w 0x20e40d5837d0ae2 0x26a458f83f30eda 0x5ac17f80a10f16 0xd4c12287c10456)))) (q (q (q (w 0x27c40183a30656 0x1f6400581730fde 0x12d4035881503fa 0x13b2005c7a70962) (w 0x4145da4023820a 0x27e1d483f280d7 0x286299852f16d1 0x5ae3ca85311675)) (q (w 0x1ae408741738142 0x15742428560821f 0x21342fd87c283fb 0x1fe42998780851b) (w 0xb06214800e856f 0x248a162c1e502fd 0xbd430d43eb81f6 0x30c064829687eb))) (q (q (w 0x11865d8898a88bf 0x14cc05082a90ef9 0x17dc2ff8c9688f3 0x2c51d847e88fb) (w 0x11fe005847e890b 0x3d4216c42d09c9 0x12c60ac8176894f 0x33a432385f7192d)) (q (w 0x12d600588808967 0xf32051c00b0145 0x2c4af43cd8016 0x15be005891c896f) (w 0x23da2bac00b1275 0x2c51f45778016 0x19a600589208ca7 0x251a364c00b124d)))))))) (q (q (q (q (q (q (q (w 0x2c50646e98016 0x1e2e00588f88edb 0x2a323d3c00b141d 0x2c4e147c18016) (w 0x1fbe0058ad68fb3 0x309a401c00b12fd 0x2c4a148158016 0x20d60058982904b)) (q (w 0x33e2161c00b0585 0x2c67648398016 0x2106005894a907b 0x2532422c00b11dd) (w 0x10ac23f400b8016 0x158c289854a9093 0x224641e859c9103 0x2bf2458ca1b0f31))) (q (q (w 0x23be3cc85f70bfe 0x153a47bc52f08fd 0xcda47cc66307ce 0x14bc56a490781a6) (w 0x9a61008268923b 0x2fea490c3a106c1 0x64c5ec492385b2 0x24ee0c78126924f)) (q (w 0x1c7247ecc2311f9 0x71c4d349438bc6 0x252e10485a0928f 0x2b224a6c42709c9) (w 0x14c4253495f84ca 0x25fe213800e894f 0x260e21585fd0b45 0x11fa4c5c6711185)))) (q (q (q (w 0x185c23f49c18bfe 0x280e2978c969387 0x11fa506c25f0145 0x286e2f98a0f8bf2) (w 0x193251fc5f708fd 0xf7c1b54a539082 0x2a1e28d89aa9503 0x3212544c5f30b41)) (q (w 0x20561b988150076 0x23f2159c5ff0565 0x185c2e248fd8ce2 0x171439085bc951b) (w 0x2b4e1848bbc9593 0x52256bc54f0cd9 0x1940514ae183ba 0x2bb60da8c4095c7))) (q (q (w 0x522591c06515c1 0x1cc01a4b3d80ae 0x96c48d4073846a 0x31ac3b686689237) (w 0x2ece1ad866c972b 0x30325f5c5fb0b41 0xddc5ca4c0d8a66 0x308e1bb8366972b)) (q (w 0x1f12613c4df0291 0xaa454a4c41947e 0x313e06786ae952b 0xfc262fc1dd0145) (w 0xfca64ac3ab060a 0x75c0514c9f8742 0x8ec2d04ceb83d2 0xa5a678c42f19db))))) (q (q (q (q (w 0x209267ac263104a 0x98c1b0482584c6 0x17d42d04cf986ee 0x340629a847e99f7) (w 0x15c681c1dd0281 0x39c6814d0581ce 0x1e603c817e9a0f 0xf541ba8a3d11f9)) (q (w 0x2bb60678aec9a37 0x15da68fc237001d 0xdaa09ec13d03ba 0x28a133c26707b6) (w 0x230a694c26712ba 0x39c39d4d318cf6 0x35060738a669a77 0x23926a1ca1106cd))) (q (q (w 0x2b3c3dc4d458cf6 0x1d5c25b4d478f86 0x1f2c6a5c0eb13f6 0x20326a6cd3109aa) (w 0x219c6a7c851159e 0x19226a6cd311a9a 0x354e28d8d518cf6 0x1e0a6aac4d51aa1)) (q (w 0xcd26abc78d159e 0x27b43ca4ce199c2 0x35366a68d550f62 0xcda55cc4ab1571) (w 0x3465f1810b01a2 0x21626aac3b31749 0x2c45164d599a62 0x30d26adc18307e2)))) (q (q (q (w 0x32fc6704c358652 0x6b40de868c9abb 0x35861838ad09abf 0x358e6af83f907e6) (w 0x35643c78c351aba 0x216c41b87ab16ce 0x4f26a6cd4d0fba 0x34c440f413d8266)) (q (w 0x2f8a6b3cd4d1acb 0xcdc5b284eb0d6e 0x31ea5b2cc350c62 0x33443464be3837e) (w 0x31ee61a8d5d16ca 0x24e46b4c18f09d5 0x1a140fe86ff0c6e 0x14fc5f18c7b035e))) (q (q (w 0x357428688171022 0x20646b38785186a 0x1f4c40988210f42 0x13cc1a481171a9a) (w 0xa5c17f8d0a9a9b 0xddc13180690b96 0x209c691884c9a17 0x18cc19383291272)) (q (w 0x82419a833b0c62 0xe841f882ff051e 0x45c1b38363026e 0x342c21e8c8d06ee) (w 0x746274d2384c6 0x359e06686ae989f 0x15f41d286db0539 0xa7631a838f0726)))))) (q (q (q (q (q (w 0x1b6e33d88c310cd 0x35ae0ad8d4d1a46 0x35b63ed853f1a85 0x1f926b7c0e711cd) (w 0x98c2798d6b1ada 0x20226b5cd4d06ee 0x26941f94d6d8152 0x348c6b8c1c1134b)) (q (w 0x274a691c26306ee 0x300c67c8ae5026e 0x123c18282ff0742 0xfe41f9887317b2) (w 0x214c41888610382 0x10f46468d230f2e 0xddc13184f31a16 0x14345ec87d493a7))) (q (q (w 0x1dfc0e087db0a7e 0x13cc6b589d30fca 0x295453449d39a9a 0x98c00587c51402) (w 0x356a500c75106ee 0x18ec1d4809f15fe 0x56c5008807064a 0x1f7441b8d4d022e)) (q (w 0x3382500c9d310b6 0xc141478d5f0412 0xe841f983f105fe 0xddc1b38363026e) (w 0x1f7441b8a010f1e 0x274e6a6826313a6 0x14fc500c2631a85 0x208440c8cf9902e)))) (q (q (q (w 0x13cc6a6837713a6 0x342e29f885093a7 0x348e1f981c10ef9 0xd924e9cd2b13a5) (w 0x8dc5344d43993e 0xd143e282251ab7 0x35ce07688d89ad7 0x35d6114823d11b1)) (q (w 0xdac1cc82f104d5 0x239c44588d69aef 0x35ee1098ce29af3 0x8161b582050731) (w 0x2b8a5eac30917a9 0x35746b04ae3806e 0x70461a89b107e6 0x35863ed88330f1a))) (q (q (w 0x1e4c6bec4350f0d 0x31cc2558bd49aff 0x8161028d769b03 0x28b41d480b107e1) (w 0xc9404f8b0b0306 0x2ac51641838c76 0x35745b38d629aef 0xa7c1034d63986a)) (q (w 0x360e0e88176853f 0x42a6c2cc1d1021 0x14fc60e4d878d76 0x362e428882f1b13) (w 0x32ba6c6cc1f04fd 0xe64657c36305e2 0x35366958d4c9b1f 0x3b453489130f89))))) (q (q (q (q (w 0x2bc26c8c3711a6e 0xd82578c80b0c76 0x317a506ca3d141a 0x77409f4c5f83a2) (w 0x10d42294d9380c6 0x1f4456787da9b2b 0x1c8c6c4873a9b2f 0x18c05183dd11f6)) (q (w 0xddc498803700ba 0x3664453813e9b33 0x34427548a786ee 0xddc4a988a681a3) (w 0x1f546c487da914f 0x195c30887049b13 0x1e345e686910d0a 0xcda6ccc1fd1626))) (q (q (w 0x307439d4d9b92ca 0x366c1d088fb0e46 0xddc45380d301de 0x2a42453c4f31b12) (w 0x1ffc40284c31836 0xec4589856103fa 0x35540e086850752 0x34c44538d57163e)) (q (w 0x350a261cd4d09e6 0x130c69887930382 0x130e6a6837713a6 0xe3c04f8aed07e1) (w 0x7419283a90c76 0x229e1928337066a 0x3842b1851f13a1 0x18cc2c083371582)))) (q (q (q (w 0x19541b082450b5e 0x30d41f983a10762 0x1f6c413878d0382 0x12b41bb84f3109e) (w 0x130c698853f0a76 0x231a261cd4d13a6 0xec405a8bcd12c2 0x130e28684c292c3)) (q (w 0x2012548c63b1861 0x196c1d487ff1832 0x1f6a548caf11522 0x285c256853f114e) (w 0xec46cc4a179522 0x7045f18d5507e6 0x13ac548c8270f1a 0x2b04275884e9583))) (q (q (w 0x1cec2c18a409583 0xa3c122825b0b5e 0x1f0a520cce10412 0x2b440528653129e) (w 0xfcc1d086551482 0x70461a89b105fe 0x14fc42787db0f1a 0x285c6988ac1095a)) (q (w 0x44409b850d09e6 0xddc4e984c301f6 0xddc1b244c39a9a 0xf743ab80a28ca7) (w 0x3ac6c989310ca6 0x10d44174aed86ee 0x2bb44318a9109d2 0x274c2798d0b1a9e))))))) (q (q (q (q (q (q (w 0x2142576c4c31a9a 0x3ec578cd0b09d6 0x13cc261850d15da 0x194c1ee80a28987) (w 0xddc0758d931262 0x4fc0e880a295db 0x306602e80e71b26 0x13cc2868d85102d)) (q (w 0x306e26189d3103a 0x130c60d853f102d 0x306e1bb88be8987 0x1cea261c4c31a9a) (w 0x8c439d4c3181da 0x7ec6274d438442 0x222c1c78893071a 0x313e31d83a9064a))) (q (q (w 0x45c0ad8aed100e 0x1b4c1294d858ea2 0x31742d88d898d06 0x3843188633064e) (w 0x317661a833b066a 0xd826cdc3dd11f5 0x36761d0865517d2 0x16c461581f9152d)) (q (w 0x114c241802113a2 0x6f409f803f08aa 0x36741f983f10356 0x13a42a2854718ba) (w 0x10d46c2878f186a 0xddc13783491052 0x143442584f3106e 0x96c5e483f09b0b)))) (q (q (q (w 0x1e3c5348d9d18ba 0x10d407580ef09d2 0xddc13783491052 0x361409c884b09e6) (w 0x2f260738a688273 0x4e642b850d0271 0x212c2798bb51051 0x10a40398c5898bb)) (q (w 0x3ec2868c5c98b3 0x215c6a687dd0272 0x4e6261881913a6 0x3176110823114d1) (w 0x35341bb80f1068a 0xa3a09cc1390986 0x327c50644c384be 0x364c09f81ab03a2))) (q (q (w 0xc640514d8586ee 0x367610f828f0622 0x1abc6cfc1f90b61 0x3342764da193a2) (w 0x120c0108da11b47 0x114c22a888b1126 0x3614576803f101e 0x1d64423811702b6)) (q (w 0x15042524aed886a 0xcdc27484ed01c2 0x9142d886330b06 0x30d41f983a106c2) (w 0x45c57687970382 0x10d44fe83770692 0x2bb621a89f0894b 0x13cc432850d1062))))) (q (q (q (q (w 0x70464f88fa9b0b 0x3ac07787970e62 0x14344188d85094a 0x214c432837709e6) (w 0x208442d89d31a9a 0x315c1a249d38272 0x274c3f28d8581e2 0x4e609c8d4d06ee)) (q (w 0xf6c0518ae31a05 0xc1c34643db87ba 0x1d5c1ed8d8a93a7 0x56c0b58d4a87b7) (w 0x1f2c1ed8d039476 0x13dc42843db8272 0x353669883db1a97 0xecc63d830707f1))) (q (q (w 0x1efc29f84f70382 0x31ee3e1877d1a46 0x3602691c1ab0281 0x35841028d818742) (w 0x1e326c5c3710b4a 0x35346c584f713da 0xfcc0e087949a9b 0x84461c8d5c9b43)) (q (w 0xc1c4218ce315a2 0x30e60e083f307f2 0x1f2a6d2c5e508fd 0x1bfa681cd311a06) (w 0x22cc6b04da783fa 0x109c01a4da981f6 0x3c051820900ea 0x292c4a781c119c6)))) (q (q (q (w 0x21b43e1878d1066 0x338e01c8da909ee 0x36a629f84f709d5 0x4d41ae8d0319c5) (w 0x4d61b88d4d0222 0x26c41838cbf15a1 0xcdc31883291606 0x338e0e083f30676)) (q (w 0x3bc49c84d90e69 0x18c463d8ce30f1a 0x34c1a48117066e 0x4d609a8c7b81d6) (w 0x1ec2681c0b50ac1 0x25826a6c1351a62 0xfcc2b081fd10e2 0x14fc27b83f91aaa))) (q (q (w 0x1dec3d489618382 0x4d43d28d4d1b57 0x13dc6988d8a826b 0xdc409a879b0fb6) (w 0x35361b881350fc6 0x353407d8da90fb5 0x201209ac371026a 0x70404f880112c2)) (q (w 0x4d46a6cd311aae 0x58209ac1351a9e 0x147c5b74d8b891a 0x18e45b284eb0dfe) (w 0x2d9627b853f0c6e 0x18440d786851b4d 0x334449c8b7d0786 0x30d46ae86e516ca)))))) (q (q (q (q (q (w 0x369e3c284f70a7e 0x45c40b8dad9a62 0xdc43e988130692 0x36be1c481350f42) (w 0x36c640b853f15cd 0x36be09a8daf103d 0x36c63fe863b1b61 0x1ff209ac1351b5e)) (q (w 0x2b3c3e84daf9126 0x3ec6c083649b67 0xd0c6b0853f09d6 0x21326b0c1351a62) (w 0x1e346a281c11af6 0x20cc3ed8d310f86 0x4d41a18d6109ee 0x35ee4b0877a9ac3))) (q (q (w 0x35843d28d311b55 0x14fc50883da9ac3 0x1e521edcd4b10a2 0xd0c1ed87e31872) (w 0xf6e09a8d610f62 0x7043e184d907e5 0x1dfa61cc78d0e76 0x13643da4c7b98f6)) (q (w 0x70467183f311ce 0x3c407580ef18f6 0x35ea26cc3db01a6 0x3ac61c84d90f4a) (w 0x35341edc3db01de 0x36b21edc3db1a9e 0xe244098349022e 0xf6c3d088170fa6)))) (q (q (q (w 0x4d41a183db103e 0x7f443888c6826b 0xf6c09a8db089b3 0x1f4c0758da6826b) (w 0xe244098349022e 0x205c07887d31b5e 0xf6c3d0813501a6 0xf6e61a8d5c826b)) (q (w 0x15c683835d1475 0x27ec29a8a6908fe 0x29a21aec751096e 0x12dc0ee814900ae) (w 0x1f14161885906ba 0x1d4441b8d630f1e 0xd7669b87dc80af 0x60a02bc7ab00ae))) (q (q (w 0x201c1ae81839ac6 0x1eac41b811700ae 0x2f2416187c480af 0xd7641b8d630f1e) (w 0xd745e4c0f10fb9 0x4d440c80570f56 0x60c5e4435d8272 0x206402b835d100e)) (q (w 0x45c09a88370f56 0x5546c140578272 0x1ec68280a3026b 0x1d5c3e582c314ce) (w 0x34c4428418384ce 0x28440c142678f1a 0x34c443184f70a7e 0x60e13380570272))))) (q (q (q (q (w 0x13dc1cd83a117a9 0x1cd4050842c86bb 0xf745258a3b090a 0x1df43c4835d02ae) (w 0x4e413381830f2a 0x99e4198d628307 0x229a0c1c9ed0305 0x10b63bf87830f12)) (q (w 0x60c2168d311a9d 0x1f441ed868c885b 0x2d9c1d483071002 0x70458f83f91aaa) (w 0x3a0c1c183085a 0x34dc0c1442d8452 0x1aa435d80d08307 0xfe405a83b101a3))) (q (q (w 0x7042b08d5507e6 0xd2408b8d310ef6 0x1ea427b853f0f4a 0x60c3d881830f36) (w 0x358c3c941839a6e 0x1e32242c83f0fc2 0x55c1ae426784ce 0x1e2439a812d07ba)) (q (w 0x358a1aec0ef01d6 0x13dc1ae81c11626 0x99e075848504ce 0x4b60e08c9f0259) (w 0x1214133877f11ce 0x60c02b80eb01de 0x3ac6b18d5684cf 0x34c6cb88931002)))) (q (q (q (w 0x60c07882670306 0x1dec096872a84cf 0x1ebc0c180eb01de 0xf0a096c26700ae) (w 0x1b944b28cd11ad2 0x28ec47b418396ca 0x60c19a42678c9a 0x351440d821307b6)) (q (w 0x205c29f84f70f76 0xe244098349022e 0x60e6b28785103e 0x1304346804d08ad) (w 0x1684408841315fe 0x84c40d88dd0bf6 0x1e141ed83350412 0x2c0419288131a62))) (q (w 0x60c40f87fd0f76 0x20743d087d31252 0x15e695812d00ae 0x20dc6b18d310f1d) (w 0x15c3ee88190f56 0x15c6c8805710b2 0xaf 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222653386473476),(5,56524071293054690715107462),(13,663564576439790453701067644944),(17,396364600662482969),(43,76775054551665719517585535),(47,1044945627757355141),(48,8449545644995675234437),(53,3800425643785031442457),(54,900812294115631236),(57,567035781593571926162277466245),(60,8117490718327281189009),(71,1824000733125787664),(75,35738087776304),(79,69823350923296),(80,139103926198300),(81,95668115996806),(84,837725059920863261),(91,436871705521168396),(96,8560118005452542083217),(104,15620214017943025735242769449424715792),(135,14647102133782165250066),(137,10604445847),(138,12215107735),(151,455615133428830169469295992983),(154,6899798442230055862412),(156,9371954915070881226905),(158,977381735259152537),(176,2804229396312455528452),(177,46857153055948558150017808277369405452),(181,138554170384412),(184,436899747295633425),(185,15705284636),(210,101167352037535),(229,193137990638882247014594314256),(231,237708063957665923211175624720),(254,436900846807654432),(258,8486358060652213633174),(268,1918641547994135150596),(287,1026919682631073957),(289,106115422937242),(307,1139540460849029293),(308,819750800968704165),(309,1035923583082487970),(310,126456052408487),(322,534841180249096177520994607154),(326,139104126533718),(334,20272775652228229230524936322814263312),(335,788225053687054499),(343,129205569806511),(345,76473302901271258052518050),(347,121508249124892),(348,34564086254850299881791036889486205061),(352,1031434828808208518),(353,102815948365981),(354,8302025711408915816588),(367,30529029805962833669799940),(380,1076460377775333538),(399,633883637795457575520098844816),(400,574462213456943489783199744164),(408,67076987772963),(421,1582164137602237198215118028144644),(436,7010591510957521100953),(483,311984466277949306299178270736),(485,3246811622151467221009),(486,869299743993495686),(493,218256615219229),(501,869297544769232919),(506,139654017663147),(529,1062976521022054601),(534,1031423831544217732),(539,179226167279687),(540,179227241021511),(541,179227241136199),(542,1638599),(543,128106528039079),(544,1884359),(559,8560230603689764896913),(560,8523427187535362990246),(565,436900847076180041),(571,1824016129241759820),(572,1139532214310363164),(574,1144053409479237758),(575,1917132),(583,6510092305),(585,114912388489360),(588,140754468577477),(594,190082082741207481919100059150305528930534269269844021),(595,118761014403205),(600,6862909458232288379020),(601,1153061159563534462),(602,1013405584475791494),(603,6899906537417474179206),(609,55617340003333672759754888),(610,119688342056245257262694450),(612,12396644407632368042000),(613,1062973220876525708),(615,123159329734856),(616,114912656949392),(617,123159329734800),(620,144295842370691207100615514867959786086416),(636,3579060193705750372372),(650,3579082731498989232197),(670,3579082731499056005151),(676,12913288357932669026334),(677,12913288357382577635358),(679,15034212510),(680,17047478430),(694,9482567811772752035991),(695,842261651340263558),(698,17181941931),(699,828762947555868816),(706,14905446649199623692322),(709,6789194545579271716903),(731,1040432681274597526),(732,77077544396103195135762582),(735,179772432990212),(737,60476360892425),(768,9298212963776126623877),(778,13503584176538450182190),(780,131407344877742),(781,139654017663150),(782,139654017630382),(800,14905536732737445773370),(809,855784545856987286),(816,12819243073),(820,7010586999660439797894),(828,8486529193584326156325),(831,3689528979070252105732),(832,1751958535203831884),(833,216056316706820),(834,4685909893919765954589),(835,218255339962372),(836,220454363217924),(837,1806001730732277836),(838,1783468336479453200),(839,218258830065735),(840,1842015131635269648),(843,3252489),(844,3350793),(846,3219725),(848,3350797),(849,1751943139087859728),(850,1765453937969971216),(851,3219781),(852,1805986334616305680),(853,3219805),(854,2231320101671632306830275789438992),(855,1254504710997364850692),(856,3252501),(858,3186967),(860,3252503),(862,3350807),(863,3219739),(864,70126220757662197494259848),(868,1148524020670529670),(869,59380406329380),(870,3219749),(871,3252517),(874,3252519),(876,3350823),(877,1144037463540605054),(878,11145132046658270196481835483415019116006115262480),(879,23576414886428376922570768),(881,3350833),(883,193137991266184148706750873616),(884,1148522920890466438),(886,3219821),(887,3252549),(890,3252551),(891,3285319),(893,1076457628526428294),(894,1769972933713313868),(895,1783483732595425356),(896,125907840114851),(897,13355991172),(898,1837526928123871308),(904,10872717391),(910,15705145479),(912,15637995689),(913,109962035494984),(917,92369849450536),(920,139648849444990),(921,125355198283876),(922,89070911914012),(923,126454709911654),(925,10872717398),(930,454892702174224403),(934,12953493657),(950,1148522920622030982),(965,105015240040582),(979,869299743725060230),(992,58337570702943275355152518),(1004,869292046472691846),(1015,77378373727311667429376134),(1025,8523265057397478129798),(1034,869297544702009501),(1042,69822587350213336656715910),(1050,797232802361991302),(1052,1031419433833488524),(1054,15906676909),(1056,16980484269),(1058,869292046204256390),(1060,15705350341),(1076,123157516853302),(1077,10201342041),(1078,15034024025),(1079,13422567513),(1080,3579078226250094084125),(1081,436897547534204957),(1082,436897548205482015),(1083,56631425949743),(1084,436896997308817433),(1085,99517145063558),(1086,54429986775078),(1087,495452588020785193),(1088,7099155351487940967603626408411166),(1089,140754468831457),(1090,32039854985043495507607556),(1091,125906430894243),(1092,3691421716),(1093,3959857188),(1094,193132550214457578549212741636),(1095,9445602264933125718185),(1096,127558718169252),(1097,3959857172),(1098,53330676531225),(1099,55528894382121),(1100,495452587550883862),(1101,12148048029),(1102,193140408490553001469529890820),(1103,1148557008569901229),(1104,17181941869),(1105,101167217803417),(1106,13423018073),(1107,4685909886771397091381),(1108,125906229436550),(1109,495452590436704297),(1110,16980476061),(1111,139103590260893),(1112,1026915284315185189),(1113,572010484896292886),(1114,1071983720276500646),(1115,129757741818020),(1116,90720582148230),(1117,35738288988192),(1118,129757741351045),(1119,12349513881),(1120,129757741351061),(1121,17181941917),(1122,828762948092846232),(1123,32039854985043496313012240),(1124,572024229194063927),(1125,14966554779),(1126,125906229297286),(1127,68009493813736415738118280),(1128,990910678432129177),(1129,129757741654185),(1130,1157564200911634496),(1131,102265454100538),(1132,105563988983872),(1133,129757943210185),(1134,127008962584740),(1135,125907571646628),(1136,1044961020786090153),(1137,11544051844),(1138,140754468774061),(1139,98966919217204),(1140,828761848849703060),(1141,129757741654180),(1142,101167217844387),(1143,139104127090728),(1144,8560158545546373832840),(1145,869295345141883030),(1146,828762948092846230),(1147,16980459741),(1148,9445881514501187559607),(1149,7010591510957722460310),(1150,9408978994412817670278),(1151,56631627382820),(1152,30240126828564),(1153,55617340003330373889319048),(1154,8412580045369423429668),(1155,9999654962),(1156,91820294979716),(1157,828761848581095558),(1158,99517144965254),(1159,102260554547225),(1160,1148519072331456665),(1161,101167217877155),(1162,1139538264442904745),(1163,99517413482644),(1164,16980385985),(1165,70126146975197199200444552),(1166,1139539363417817152),(1167,12550619199),(1168,828762947891413055),(1169,1582183945549855294934464673742852),(1170,8560118009301034098824),(1171,3579064707203264151583),(1173,1031445275444060308),(1174,7969714102104837243016),(1175,7416311779893550694536),(1176,6899911046515867852950),(1177,140200283332778),(1178,1148520721666203798),(1179,12550676639),(1180,572024229395619902),(1181,3246910701343672049672),(1182,68010047053911997807755400),(1183,1040434329870999715),(1184,810717758425391156),(1185,131407545991303),(1186,9371810715761507786807),(1187,53330676359193),(1188,1031425481885687956),(1189,129757741613093),(1190,990910678767403141),(1191,102816619552941),(1192,35736275525641),(1193,101167351906367),(1194,788223404620939427),(1195,140204713017537),(1196,16980344941),(1197,69826236964944),(1198,102816619421853),(1199,1040432681274597528),(1200,38387195238940658310324253),(1201,69822948237334),(1202,69825297104947),(1203,571991241496346666),(1204,60480052568102),(1205,35738288791561),(1206,139654017687739),(1207,100066430844982),(1208,59380137992209),(1209,106115020169379),(1210,2089303614319298836310277530714116),(1211,59380540940324),(1212,3800466176732373262404),(1213,1062976521021759651),(1214,69823350890537),(1215,110514140364934),(1216,127558718136453),(1217,1044961021390069924),(1218,1004400035360940166),(1219,463901000940683272),(1220,463901001410486308),(1221,140204712665245),(1222,1143983578275848215),(1223,463904850171019305),(1224,436897547266080776),(1225,9335110950025413558412),(1226,67627213692964),(1227,328785314464317460),(1228,12483518615),(1229,855785096552456355),(1230,1062976521021759652),(1231,8117405149934428332180),(1232,3246955742287815188500),(1233,3578997135614385790996),(1234,828762947890716704),(1235,4362412064),(1236,35738288889881),(1237,53332488560672),(1238,125906229502100),(1239,125907034874025),(1240,53330676416541),(1241,1040435979876753577),(1242,1053944579265757355),(1243,14966800539),(1244,12349513885),(1245,60480052568134),(1246,572013784303591497),(1247,436899746289025049),(1248,139104127631533),(1249,140203773452492),(1250,463924643527991334),(1251,391847256133091353),(1252,91818415226921),(1253,454893802491289620),(1254,193135270555792614949463916548),(1255,3691421732),(1256,31133492715770148257153028),(1257,119686534126684703887269918),(1258,4685909893919766347805),(1259,855785096552505513),(1260,3579064707203733987345),(1261,1013420430231576724),(1262,139646433239129),(1263,139653010145369),(1264,3210026235240525479961),(1265,30240126844950),(1266,104465886789671),(1267,454892702644117512),(1268,869294245496037524),(1269,8265132246904217993364),(1270,53330676359197),(1271,995381289220677764),(1272,83019034189894),(1273,70125113957525223174881433),(1274,3247018800378709966856),(1275,60480387670055),(1276,213857293451268),(1277,8117346601489669456017),(1278,436899197540294726),(1279,70125113957525223174881425),(1280,69822255308815606804578391),(1281,1144053409278304382),(1282,131403183644834),(1283,837765198806908986),(1284,59380138057776),(1285,62870636635070971071570060),(1286,57430765657765662059315344),(1287,139104127631589),(1288,83019436851287),(1289,131400163344446),(1290,55529028624425),(1291,345765104640307278665514924635080459034646),(1292,463904850171043881),(1293,16980484325),(1294,477902285856014068528362815640),(1295,3800470684180291043351),(1296,3247018808627597598759),(1297,311984466314865314643757482000),(1298,38084041293694983343513630),(1299,7969714099905477402633),(1300,572013782222954537),(1301,1153061708111863998),(1302,237708063293524588113074257936),(1303,1040440376714690640),(1304,3578997135614587117588),(1305,572024229194113079),(1306,38387305910397901178519568),(1307,104466155290780),(1308,8412471985915394564120),(1309,129205368479917),(1310,104465954168967),(1311,139104127385773),(1312,4426948400140043030438983222574015328601481234),(1313,12752183431),(1314,995408229403304106),(1315,27202085455049552476389380),(1316,1058441031329284259),(1317,104466155413667),(1318,486444288650280980),(1319,1058471818326024355),(1320,314469414296390447834532749342),(1321,16980345005),(1322,6789181034780523896965),(1323,9999671349),(1324,391843407506751513),(1325,218256615219220),(1326,140202632265839),(1327,423386749323370521),(1328,69825901404198),(1329,1148548761762881719),(1330,89070643478552),(1331,16912760964),(1332,123156175028320),(1333,108312365498509),(1334,486444288650321940),(1335,34088551882790),(1336,34088551882774),(1337,8412471988114417819676),(1338,16979435613),(1339,67077390770226),(1340,62870636635070970534658181),(1341,140200283398314),(1342,218256615301124),(1343,109961364119641),(1344,1148520721598955670),(1345,15033630809),(1346,89070643478617),(1347,121502545027104),(1348,1139539913710534820),(1349,7121298991500185829529),(1350,1148547113099509926),(1351,842273747243442339),(1352,4056868196409786362379726056243265),(1353,401132468977764085492573405188),(1354,9408902456312050704557),(1355,554626153516774707917492453380),(1356,37887541377321827859103476480848560132),(1357,12215083159),(1358,279253416822562857),(1359,32439284391977),(1360,3763523139640452431888),(1361,193135270371347692210505252868),(1362,864726316518416407),(1363,436889300727308313),(1364,3910916932851065831428),(1365,4095384373588161347588),(1366,3911146642273739325470),(1367,328789163828871193),(1368,3579064689608527872017),(1369,38387305919409498479771664),(1370,56631627399206),(1371,463926291654434857),(1372,3763460089245669244944),(1373,69827176489022),(1374,896264709727658052),(1375,314469414554689901962386063390),(1376,4665449432008391224483934292680726),(1377,69825901084731),(1378,572010484828979259),(1379,1139539363417735222),(1380,130857387237542),(1381,131407546204334),(1382,1153060604908773428),(1383,572010484829003835),(1384,14610393306415957008400),(1385,495449290224181289),(1386,128656552230976),(1387,1148548761897123998),(1388,571992890763616281),(1389,139103993372892),(1390,8412490009117514285197),(1391,69822948040727),(1392,65288783368158364619120776),(1393,905319193217540233),(1394,7181475876),(1395,69827176489054),(1396,224307217875015),(1397,16912916645),(1398,680100174488068169),(1399,69825901109307),(1400,1134976931596009494),(1401,1783485382601162830),(1402,828761848849531013),(1403,127006881472551),(1404,139103590645933),(1405,127558851878951),(1406,128656552034344),(1407,8523309103),(1408,69825498406943),(1409,8523825231),(1410,69827175915551),(1411,25993897523213369436422148),(1412,9482765963556937007156),(1413,35738087710761),(1414,35738087579673),(1415,1008905833407086688),(1416,1157564200911495232),(1417,53332220174368),(1418,8449514110450958409861),(1419,106115154485396),(1420,56629546762275),(1421,328785315336847385),(1422,26391030841349),(1423,53330676531229),(1424,549473243359518746),(1425,65289410679056260041703569),(1426,3246919713490326421521),(1427,3246910701343672049684),(1428,108312969625734),(1429,106115154485412),(1430,59380406231075),(1431,14462819353826146312208),(1432,105564659392553),(1433,139104127189044),(1434,3246811620502199762961),(1435,4362584105),(1436,69823350923305),(1437,16913350860),(1438,65288783381669163501232261),(1439,1148524020201087142),(1440,32439284260889),(1441,43985633058864),(1442,727939572700668332718904590344),(1443,26391030816776),(1444,454889953395154949),(1445,119686534126683053747322905),(1446,51987721358538431929761808),(1447,5923146977392594690244548810153988),(1448,884815),(1449,53332488683599),(1450,125906229493925),(1451,15369412773),(1452,15369437365),(1453,3579064697305511960584),(1454,35736879570961),(1455,463906499706937385),(1456,1148547113099706558),(1457,5638727773255976118991888419274760),(1459,69823350825001),(1460,128656551936028),(1461,59380809375812),(1462,722987208006798498413974454276),(1463,436899747295649815),(1464,14610172621787475927056),(1465,572013781484757033),(1466,572010484828954679),(1467,67077659254834),(1468,35736879603737),(1469,8486317514509389709340),(1470,572024230268117079),(1471,463901001410486280),(1472,1193495687527440388),(1473,216057726263300),(1474,215425142586392244015402713092),(1475,1058448727910678691),(1476,824258248752439446),(1477,69826370846771),(1478,29140413816857),(1479,3246811622151735681029),(1480,38387305919409498479984711),(1481,455617247499235757760485007447),(1482,1148518521636069520),(1483,571992890495377430),(1484,128654404575399),(1485,1135011572252778628),(1486,454892702778163205),(1487,215510050996295),(1488,3173164278886158188548),(1489,212942311331950671283905249284),(1490,53330676531231),(1491,53330676473887),(1492,1031430429688012948),(1493,125905692565638),(1494,3579064683011458121748),(1495,824258248953847960),(1496,1040457419346722981),(1497,9408911456361392824487),(1498,463919145969852438),(1499,53330676416537),(1500,4685909894469522219088),(1501,15034212513),(1502,60479649685552),(1503,17181941853),(1504,486445391383273513),(1505,3578997142212260896793),(1506,436900846740365337),(1507,69826371108955),(1509,101167217746073),(1510,38387933023129164310626320),(1511,314467903397361339381817131024),(1512,53330676359185),(1513,55531981414441),(1514,314466089676631057607642562601),(1515,572017632728367166),(1516,436900846807621664),(1517,486444288650321956),(1518,240189082819596848264777154576),(1519,69825901404230),(1520,3800425643785501351944),(1521,3579091737048036646929),(1522,56630217932847),(1523,3800425643785031327761),(1524,91816603738182),(1525,1139536612960870564),(1526,572016533216960585),(1527,4685972943763988004880),(1528,454892702644117542),(1529,486444289657053225),(1530,65289410742128095838478472),(1531,1787996128852484100),(1532,855785096552390815),(1533,193134666092882810383789850628),(1534,218256615178265),(1535,3557064739),(1536,101167352037399),(1537,32040113316027771239383056),(1538,3914960668636651497293875316981847),(1539,35736879677476),(1540,463906499438387236),(1541,292768064330965033),(1542,1139529466135158937),(1543,4362338321),(1544,1769944892676685828),(1545,193135270740314107678650736649),(1546,193135270371347694958948777988),(1547,3579064680812233498632),(1548,455614528965879823710009999493),(1549,100617462030489),(1550,463922444571959369),(1551,436900846807162889),(1552,1459221259950268425),(1553,824251651682672790),(1554,7247896585),(1555,7969880750134926712968),(1556,14648484764707834863645),(1557,56631425900591),(1558,14647169687227289714692),(1559,55529901039652),(1560,815240603264786518),(1561,990902432094724249),(1562,3557007379),(1563,7969822189595405746312),(1565,10403119255),(1566,252563344060155608334577418256),(1567,119687235224578136406892576),(1568,1139541012886683744),(1569,65288746528717261757423752),(1570,2555776747748960717204518735167497),(1571,4362313745),(1572,2474696637212975630661981030400030),(1573,59380406329385),(1574,572024229395415071),(1575,4685765761137155211288),(1576,9445602263284059660464),(1577,69825901060151),(1578,9408839381174296338594),(1579,1144013822497169534),(1580,4645226457129660484930038985195653),(1581,32439150026777),(1582,1008905833676054624),(1583,783714856385847430),(1584,8560118007651766509701),(1585,127558718095469),(1586,1148519072331587753),(1587,99516675170438),(1588,828762948092846143),(1589,12349530247),(1590,815240603197677592),(1591,138550613188773),(1592,1153061708312830135),(1593,572010484896292934),(1594,262473817026211141840735059986),(1595,3579064707203599573000),(1596,463926292795432998),(1598,572013784035156041),(1599,7379508347242648707124),(1600,4685909892270431739936),(1601,842274297670394025),(1602,869297544769233062),(1603,15905701968),(1604,140754468823269),(1605,6198678022550444384296),(1606,1040457421292904614),(1607,16980475997),(1608,9335083922380335382668),(1609,1040457421293019305),(1610,4362526767),(1611,139653681873022),(1612,454917443333562373),(1613,65288783480757152201777297),(1614,9371761236095836127358),(1616,35738087776288),(1617,140754468823213),(1618,129205167038618),(1619,900812295256481924),(1620,65288783480748355504734344),(1621,828761848581095557),(1622,828761848581136517),(1623,8486358059002946216104),(1624,119687235161515096971542558),(1625,7121298996997744017558),(1626,15705145516),(1627,56630217924649),(1628,3579064689608527888401),(1629,4685936917165052977193),(1630,869299193969320086),(1631,1787958191875989522),(1632,628931575259332240216985731235),(1633,6789217063576334811268),(1634,9371972910221762240575),(1635,6715430089481660940342),(1636,100067706044470),(1637,130307900031163),(1638,6899875013320668119180),(1639,125906229297285),(1640,69827176415279),(1641,8707655931444424056965),(1642,125906229502109),(1643,819754649326493750),(1644,7121298991500185804953),(1645,30829600855720030204215300),(1646,3579091737048506408977),(1647,38387305919409498479796265),(1648,218256615178269),(1650,69822948237350),(1651,66498447125092136012382340),(1652,17181941965),(1653,869290396399902854),(1654,1062975419295572101),(1655,99517413482653),(1656,129757741424773),(1657,391847256133115929),(1658,4706091014682797406519399298433158),(1659,1008898681950707761),(1660,4685712043035961425739458567405632),(1661,1058471819668201636),(1662,436900846807261201),(1663,30239120105491),(1664,139103926198429),(1665,3579091737046426058769),(1668,864791196161343652),(1669,138546988720223),(1670,571992890495377446),(1671,247725469846380563),(1672,100617462063273),(1673,454892702174330888),(1674,69825565515829),(1675,69520245214843587771252886),(1676,1842001386934575125),(1677,1148557006153900185),(1678,977380635948818581),(1679,815246651384152198),(1680,106115154485405),(1681,7969682573058819293217),(1682,3468384250457588424743),(1683,463904850170945558),(1684,69822365989273455750676614),(1685,12282405017),(1686,869299193969451174),(1687,436884901942714397),(1688,1144053408606978205),(1689,855784545857069209),(1690,463897153052680200),(1691,100617461899412),(1692,1062975420973219989),(1693,729669461565677654),(1694,819750801170038951),(1695,828761848245592197),(1696,1134996177076560021),(1697,99517145063510),(1699,837764097214521409),(1700,10604470301),(1701,16912228441),(1704,1144053408607207616),(1705,1144053408606978141),(1706,69825498456095),(1708,1144037463540605024),(1709,8264956591673263276128),(1711,14610172622886114959389),(1713,4685824311230846017565),(1714,1144037463540604992),(1715,1254504710997499092996),(1716,423386749323436063),(1717,1008907483748663392),(1718,1026922973514604573),(1719,6641557535997004259380),(1720,6789226069122898993181),(1721,7084364964907732607040),(1722,1031429879932166208),(1723,237708063293524588113074257929),(1724,837768497610129444),(1726,7379400247656378327068),(1727,8486403079599613861916),(1730,9371774751293033357438),(1731,14757638469841804517394),(1732,16322195845417702990692356),(1733,4021714505177285935108),(1734,29319919509883773121757201),(1735,8486358060652280864936),(1737,55616823408919120069165201),(1738,3800425643785031548936),(1740,212357300542427064697375295650019982688272),(1741,56524071293054690513903766),(1742,455614226734465457947457683590),(1743,463924642386845731),(1744,1134992874514423870),(1745,396364600662204435),(1746,15906472107),(1748,69825498636310),(1753,56221692011957276891422772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471599,get4 s2471599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4b63c98c7d0f0d 0x2b520c1c60b1725 0x22b41aec5ff0bee 0x10d427a84e88787) (w 0x24a62f98848890b 0x19ec2998c0d0c8a 0x31f44154b658272 0x2d965b2884d10ba)) (q (w 0x3c073844118b1 0xddc03485cd1236 0x28c0758b229727 0x229c4048c8312ba) (w 0x2d945c987df1076 0x15c1bb8c6b0272 0x18c5208ad096cb 0xe8432a8669014a))) (q (q (w 0x30d417f83f31522 0x1e3443689b10382 0xddc3ed884f1066 0x31cc58f8d7e9483) (w 0x2b0407d83650742 0x29041bb853f10da 0x15c1bb8c6b1483 0x246c16084669523)) (q (w 0xb0603483770b9a 0x20ec3c889611099 0x2a4422082c110ba 0xddc635813916ca) (w 0x34c452042c180ae 0x290602b837718d6 0x17ac60684130b2d 0xbcc17d82090bd2)))) (q (q (q (w 0x320c334847f1982 0x1084051800f04be 0x30345918c37084e 0xddc635813901d6) (w 0x15c52080690582 0x16bc32a8d989523 0xd8c3348245014a 0x26c41f98c2b0742)) (q (w 0xddc3c68d550382 0x60e2bd83770306 0x2942d8868f15a1 0xe841b18669048a) (w 0x20cc3c681c107e6 0xddc2bd818309ee 0x25fc23141838886 0x15841d084b91336))) (q (q (w 0x14fc27b81c107e6 0xddc0c1884f0f26 0x2a44635844100d2 0x15c1bb82c11482) (w 0xdc0a241838272 0x10942e684668583 0x18c570446780d2 0x6941b182fb0146)) (q (w 0x98c1bb80eb1592 0x15c0c1837718d6 0xddc500468f8272 0x1e324bfc53f00ae) (w 0x280613183771ae2 0x25fe50084f712fd 0x2ec43604a0180ae 0x60a360c2630b92))))) (q (q (q (q (w 0x23620c1c68f1402 0x23d40a2868f81de 0x2044508806906ee 0x205c29f84f7183a) (w 0x280602b8139103a 0x280440b84f719f1 0x60e02b83770306 0xddc0a18d930aed)) (q (w 0x8b46bc4a0181d6 0x3674188828f0412 0x28c12f8c831a8e 0x3ac1bb814903ba) (w 0x285a520ca010222 0x18c03480a31906 0x280407d81111482 0x15c1bb813918d6))) (q (q (w 0x368250bc1831a96 0x14fc508837712a6 0x15c50b8d4b10a2 0x27c40249538306) (w 0x52405181ab1906 0x13dc43680691646 0x280407d811115e2 0x31ac4bf837701d6)) (q (w 0x15c1bb813912a6 0x60e0c1881f0306 0x1f14436c8410c8d 0x21640c1867b12a7) (w 0x96c6ce41838306 0x16bc3178ae692ff 0xd1401c887a9403 0x330a43dc0f1028a)))) (q (q (q (w 0x21ec02e803701e2 0x60c50bc37710f7 0x1e5a02bc13900ae 0x15c36d418393da) (w 0xc9c19486ae8db7 0xca400f8d8a9483 0xcec2c98591064e 0x2a461098bd3066a)) (q (w 0x1e5a560c9ed10b5 0x1ecc4108ac10db6 0x17bc0b04ac180ae 0x1aba570c593064e) (w 0x2d9600e8af183f2 0x140421a89f10949 0x23ea252ca170fca 0xddc077873113e2))) (q (q (w 0x10d41f983a1094a 0x704418850110a6 0x25fc39844a590ca 0x31c23184270f9a) (w 0x1d640a48c3703e6 0x240a4bfc06906ee 0x3bc19d87310412 0xfe417f897f01a6)) (q (w 0xddc25280690882 0x1b6c3cb885b0382 0x4e45608a170fca 0x269209cc0571042) (w 0x1e5c0e0813904c6 0xddc410885b0db6 0xd1a02bc0571582 0x19442d741399aea)))))) (q (q (q (q (q (w 0x2c468144a58c6a 0x349c43e8a1e8db7 0x28b2481c24d1976 0x80417c497f8166) (w 0x10e217cc5c10b76 0xb421845bf8b7e 0xebc60587da934b 0x287e4218bd4942f)) (q (w 0x285c560c4f3075e 0xb0c6634a178ff2 0x2b3c3f3889b0f6e 0xc2404b4b938fe2) (w 0x2e4c56088509793 0x15c69887b1142e 0x22ea50bcd591aca 0x8e468e4ac1875e))) (q (q (w 0xebc5ea4b93935a 0x1e043bd87890f1a 0x35443fc4c3989e6 0x1fc429f855d0a36) (w 0xebc58f4c598382 0x31640e08ac098e7 0x15c2798a171872 0x7f416b8bcc9583)) (q (w 0xd4c43a83f717c6 0xebc0e08a330c62 0x1e743d487a30a7e 0x15c61c8ac10f4a) (w 0x285e2868a1709e6 0xd4c172851f1799 0x259432e846b0212 0x14fc5f184eb1272)))) (q (q (q (w 0x14fc28d846a9583 0x13cc40b8c399aa2 0x143450b8811103e 0x1eac4be8818942f) (w 0x15c50b897d8fe6 0x316657b8352942f 0x2bde5378af70cb9 0x14a63dc237068d)) (q (w 0x24c0404c9f963a 0x330e5c583529977 0x25a2663c2d705b6 0x264c23f4969849a) (w 0x2be429a807b0476 0x33e61238d6699c7 0x2bd2605c3af1815 0x6840ab4af581da))) (q (q (w 0x196c31c8bee9a07 0x2f3432c4d058cba 0x182c5004d0797de 0xade15b8d509403) (w 0x15c60587ed1ac6 0x34c458f877a9a3b 0x34743ce8d45875e 0x13dc5ea4d1d80ae)) (q (w 0x1ec460587f89a8f 0x2f52605c0571a3a 0x2f563f888690fda 0x1d0c3c08b291819) (w 0x157268ec3990406 0x34740e08d4b9aa6 0x1f9c1a38bd50742 0x1fc429f8869159e))))) (q (q (q (q (w 0x1e743e780f100ae 0x2b3e6058a1700ae 0x351a5eac1c11175 0x15723c4c78d0f12) (w 0x2f543c44d1d89ee 0x1e2656783af1a62 0x2ab25eac9390f19 0x21d432e856105ca)) (q (w 0x18c431b863906a6 0x13dc29f83af1466 0x2b3c3c48d449467 0x1f3c0788cc88f13) (w 0xebc27b8a1e959f 0x1e243d88acf10a2 0x22b23c4c0571816 0x2b6c3e34a1f9082))) (q (q (w 0x340c1cf4acf996a 0x17fc5b44c0b8732 0x302c23c82a90c9a 0x23dc4e0864c88f3) (w 0x129c154847e9383 0x3326161800f0732 0x2ae2681c7891ac9 0x9242748aad19ba)) (q (w 0x2b0431b86390212 0x24e4275890314de 0x15d2560c4f70a7e 0xee43fe83990cf6) (w 0x1fa44098ac10742 0x340c3c280570f42 0x31622bac789102e 0x259432e881d0866)))) (q (q (q (w 0x13dc29f890309d2 0x940cb81409207 0x2a6c101800f02ae 0x1ff41cd83470732) (w 0x3c448183a10772 0x285c40b85750fa6 0x1e243d087470fd2 0x1e2440f8d0300ae)) (q (w 0x14fc27a846a8aeb 0x240e6ad83468f13 0x15d602b857512f9 0xdf44768cad12dd) (w 0x285e1888ccc92fb 0x2b06116821f12dd 0x316625784ad0cb9 0xcfa666c37d1795))) (q (q (w 0x32b446c4cdd9a86 0x7e412a4cad91da 0x350e02e81449a07 0xfc217bc2f70731) (w 0x1b6c0684d4585fe 0x1fb432e83f105b6 0x3466aa87f10a7e 0x38416dc48900e1)) (q (w 0x1a6c0a9816502ce 0x2d435486a30d86 0x30a46704d478ac6 0x13a2614c6a50d1a) (w 0x320436d8ce19572 0xadc0e0896107f2 0x34429f83b30762 0x1fb408b87f110d2))))))) (q (q (q (q (q (q (w 0x3345b240d180ae 0x34345cb8b1f139e 0x45c1d78323066e 0x1f3a068c0d1056f) (w 0xdf41a1486992fa 0x34c43bf896181e2 0x21a4639857501a2 0x346068857500ae)) (q (w 0x1e32434c37d10f5 0xadc3fc412d825a 0xade06880570fc6 0x28cc0e08bcb0f29) (w 0xadc4be837d10a2 0x3462ba805701a2 0x264c165831900fd 0x167a15bc5f70552))) (q (q (w 0x2f8c614487b8b92 0x21ec40d820f0d5e 0x741048af7077e 0x42440e8337066a) (w 0x13a42758435020e 0x204c2ba811709ae 0x205c27b853f0646 0x34440880570fd2)) (q (w 0x30e243dc50d087a 0x25f6068881709ee 0x28ce02b8a570fd1 0x3ec0a081ab1a95) (w 0x13dc519806909d6 0x15d443d897d1022 0x207c06888170a7e 0x1d1c48680d10fa6)))) (q (q (q (w 0x2a5a068c57501a2 0xb5c0d680b101c2 0xfcc19b80cd03f2 0x273c5388d0d07e2) (w 0x34c43c78323075e 0x34402b87f31032 0x24362d2844090f7 0x25f610f825d0525)) (q (w 0x30a2519c60b17ad 0x3c46b54a57835a 0x15d443d87dd06fa 0x346068885901a2) (w 0x15d61fc83db13a5 0x29bc05882d71119 0x216a43dc3f107e6 0x354c6a3488d963e))) (q (q (w 0x277c61a83f910e2 0xeb41d583a310a6 0x34c43cb81c1111a 0x1fec410885b108e) (w 0x305202bc05701a2 0x287c3e6488d809a 0x23724efc79713a7 0x34c40c148a99152)) (q (w 0x344410885b0f66 0x2a5e69f87308307 0x1f940c1837d1b09 0xcfa02bc0d100ae) (w 0x21ea0c1c0ed047a 0x8f600e8a71019a 0x15e068805710cd 0xd0c1a080ed1939))))) (q (q (q (q (w 0x122c248859681a3 0x18e429d865a90f7 0x2b400b8bfa95ef 0xb0c6718a6496cb) (w 0x2f5e2ff864c9797 0x231c5f7857d0bc1 0xaa416545e1979a 0x307c0934c398bee)) (q (w 0x1c3634c870c98e7 0x16ba640c5f90c99 0xdbc1a14c9d85c6 0x34c61248c129a1b) (w 0x49a640c5351901 0xdbc3d8410f821e 0x8a42ce4d3f8ff2 0x339457d86589a97))) (q (q (w 0x35360e186a495f7 0x1e6411b82250e55 0x88411888e28e57 0x1cae3958d4f8456) (w 0x35462e2843309d9 0x28d26a9c0630291 0x1cac1a04a35897a 0x35660c2823c9aaf)) (q (w 0x1f0a6aec04f04f9 0x2d1c5a24d61820a 0x2d2e0d88b4a968b 0x4520c4c1891459) (w 0x14b43244d658126 0x35ae2fc8cb49acf 0x35c630185e51815 0x295a6bac6d504a5)))) (q (q (q (w 0xfc41f9830d060a 0x35360d88d4c94af 0x35e60e1830d07ed 0xfcc4448d59139d) (w 0x3ec0a04b97972e 0x35ee5c183549ab3 0x13226bfc1bd07f1 0x1326314862b090e)) (q (w 0x1f1a6c0c329066d 0xa3a6c1cacf1902 0xbc469e4d8580c6 0x127624e89a485e3) (w 0x23824d2c0e91add 0x16403948e18b92 0x1ce0068d9c80b3 0x32b260cc0091831))) (q (q (w 0x31ac0054cad86fa 0xade23d82b68017 0x2a724bfc4a912fd 0xdcc67a4a9d877e) (w 0xae604982b899eb 0x1362683cc591a0d 0xb646a344d99626 0x34f61138bea9627)) (q (w 0xfcc1f880b10311 0x6262e489148163 0x24564c98029056d 0x6340c5896506a9) (w 0x183c1248cc29a8f 0x2c1431883549987 0x2e2c4e34d6f830a 0x364611583469717)))))) (q (q (q (q (q (w 0xd0c4768a3d1171 0xdaa45cc36f0682 0x6640894a3d84c6 0x2b6c640847e9b2f) (w 0x2cf60778b3c9903 0x361a446c0471119 0x3bc2724d878d12 0x36761838d7e9b33)) (q (w 0x25326ccc42f1b31 0x1494529494d81de 0x369e07c87369b43 0x5fa6d5c0f914cd) (w 0x9145304dad81ea 0x36c608288509b5f 0x2ff465f80d714b5 0x36d62c085ac97fb))) (q (q (w 0x20ba6dbc0f914d1 0x1df26dcc85118fa 0xcac4e34dbb88f2 0x36fe109888a9b7b) (w 0x226a6e0c5e5073d 0x44a6adccef1ab6 0x1cda102c20512ba 0x14fc5e24dc38586)) (q (w 0x371e11583849b8b 0x302a5dfcbbf0ab9 0x93c4e64dc98552 0x372e1a9835504a2) (w 0x37361098bd30b25 0x1eda6e7c00914c9 0x1dc2b74dd18586 0x333a2b7c17d02f2)))) (q (q (q (w 0x18145314ccf81e6 0x3ce0798c7a9ba7 0x12d4051852b00f1 0x1e615582b108fe) (w 0x2c9a295c833118d 0x70c6074b27830e 0x179c17a86189bab 0x191c2f1847e8bcf)) (q (w 0x1fe26ebc66519d2 0x34c0914dd98746 0xd1c6e383429bb7 0x201c1d187f29b8f) (w 0x377e1c383649bbb 0x1cf26f0cc570681 0xd8a6f1cc6b06de 0xc943f34de587be))) (q (q (w 0xf7c6eb4de78646 0x16e42da84649bd3 0x8622dac36b0cda 0x2ec0bc4deb865e) (w 0x20f42d040bb82fa 0x97c1f2836a9bdb 0x30b610b8c2c9bdf 0x13ba6f8c1f90cfd)) (q (w 0x37d607d8df38a6e 0x22226fbc8490b41 0x8bc5444df981ba 0x37f62fa859c9bf7) (w 0xd430082a90591 0x20f4460460180f6 0x15262a484ea9bff 0x218a4f0c32b13c1))))) (q (q (q (q (w 0x163a700c82f11ba 0x105c22b4e038916 0x61c49d4045808a 0x24ee1b68362882f) (w 0x38160f58ceb00ad 0xd8a0c8c19114e1 0x3dc6864e078402 0xf9c0cc8d169c13)) (q (w 0xfcc3dd4d17813a 0x9ac1b583a11c17 0x2a3430b8bb29c1b 0x8dc253847f1c1a) (w 0x24c007854f0226 0x6ac6908091012a 0x26e4288843d1c12 0x19b425389c29767))) (q (q (w 0xf9c0ce8d17001e 0x2ecc0fa49c38132 0x382469085111386 0xd6c5b0826a9767) (w 0x6ac6908e0a84d7 0xdc45d94b618742 0x1d1a5d9cb6119de 0x34845d984b507e6)) (q (w 0x12d61f283a10356 0x2ece67780f30e05 0x2eec2dc4b6196c2 0x3dc4ed844116c2) (w 0x16d2220c13d1b2e 0x38242e880c7017e 0x2fc06384650a9e 0x3dc4ed8d2103ea)))) (q (q (q (w 0x1106220813d1b2e 0x2b722dac5330cf9 0x19340be8201058e 0x199c2da867d1136) (w 0x6640cb819d06d6 0x382407b89db1a42 0xb1e2da866682fb 0x5f422084e50a9e)) (q (w 0x5f607b89db1a42 0x276c69085b509c9 0x56405d444181ee 0x4f40fa84d50177) (w 0xf9c1ef8d210882 0xdaa09ec0f713b6 0x5dc4cc81a304d6 0x2741f3895d1386))) (q (q (w 0xb1e29382c684d7 0xf7c25881ab1c15 0x9ac2a782c70742 0x8dc23f802b09aa) (w 0x226c29885271a42 0x299c4dc80f71a1a 0x71c3af426b8a66 0x1eec70583f119ee)) (q (w 0x34dc686826b19de 0x149c2a782c70742 0x2422135cd2101ee 0x69c0bb836b0056) (w 0xf9c163819d0346 0x3dc690826b0132 0xdbc65541779136 0x19f447c866484d7)))))))) (q (q (q (q (q (q (q (w 0x267a163c5a10bc6 0x24404c8a8103ea 0x3cc00780390076 0x348407b87cb19de) (w 0x562220c37102ee 0x12d40bc44b1832e 0x3c04c8a4302b2 0x1cda25ac17701ee)) (q (w 0xec546873311fe 0x104c007847f1766 0x8dc25a89db0842 0x1f2c677889b0412) (w 0xb1225ac44101ee 0x30ec0078d290056 0x2574521820500f2 0xf7c44d83990736))) (q (q (w 0x5dc07b8441096a 0x10b203cc37106de 0xf7c44d8ccf1486 0xb16667800e840b) (w 0x3354162800911c5 0x13c6ca42c580f2 0x1ec43bb8851105e 0x10f454685d2885b)) (q (w 0x17946a585a1084a 0xf941ad8207056a 0x8a466a820506de 0xad21adc079058a) (w 0x81c54685c505ea 0xbd646e8265087a 0x199c565809d0a9d 0x174c4ed867d0cca)))) (q (q (q (w 0x348442485a10b3e 0xb1a220c0f706de 0x167a163c42513b6 0x10b443144b58ba6) (w 0xb1c45284b50826 0x8a41ad82f50882 0x1e466a8205058a 0xdc41b78d2101ee)) (q (w 0x4f609e817c80f3 0x126c25189eb02fe 0x19bc326837101ee 0x5f60bb8c810c92) (w 0x5fc0ac802b1975 0x4f44f5415982f2 0x56464086490cde 0x11fc2fb85e514f6))) (q (q (w 0x226c0be864d06e2 0x1db209ec0f702ee 0x8041b583e70176 0x4f40198241001a) (w 0x179453d81591b2e 0x32040be847f0bee 0x5dc07b889b0c9a 0x1e405dc37106de)) (q (w 0x170203cc0f70686 0x174007413d8baa 0xe41604177806e 0x816654814482fb) (w 0x1ca160c72b1655 0xb645e642c584b6 0x2ae2163c6570cba 0xbd627584e90212))))) (q (q (q (q (w 0xbc46c82250f75 0x10b6310898886b7 0x205a220c53f14bd 0xb8432c44b589fe) (w 0xcea2dac3bb071a 0xd6c3e985b98412 0x14cc3c2435b81a6 0x108423f48f981ba)) (q (w 0x25261b789489213 0x2a2423f85f90b41 0x26663038db49313 0x119623284b90c55) (w 0x18a4316860d12fd 0xe3c0c6865a933f 0x3dc0bf418d877a 0x276e0c38d769387))) (q (q (w 0x1b24f5c53f09dd 0xb9c609406d9aca 0x934693896906ae 0x2b761dc8a709487) (w 0xd2e1958b410695 0x1a0c379843909d9 0x37c1ab8247049a 0x41427f89cb01ae)) (q (w 0x2ece06e84f896c3 0x2b525ddc04b182d 0x9f2609c5fd0bea 0x32a60268c178616) (w 0x32ae306824b0b65 0x95265dc9f106cd 0x9cc6814ccf8dae 0x340e52987cc99ab)))) (q (q (q (w 0x19bc3244d0d8a4a 0x34362928d0d1a2f 0x345a1aec35d0f75 0x16e42d04d178a4a) (w 0x80456445b9884a 0x379c19a423f847e 0x34a6082884c9a4f 0x196406681f91555)) (q (w 0xee44b18ce512ce 0x2aa2555c5b5003a 0x19642ef81fb019e 0x16d400e8967071e) (w 0xd4c0c7810c8b6b 0x19c4324410d86ae 0x10240f483cc92cf 0x11c22a4d4b8822))) (q (q (w 0x231c35284bb0d06 0xc2c354404793b2 0x172c14a49d98606 0x35c6c04d6580d2) (w 0x2ffe1058bfe9b03 0xd5c1738107008d 0x18cc2c1858110fa 0x27144fe85b30a82)) (q (w 0x11e1268435090a 0x365629884211865 0x1242b180b504fd 0x37ac6e54db5838a) (w 0x15ec4bb858f0042 0x13a407f85be9bd7 0xebc5cb45bf89d6 0x382627f884e972f)))))) (q (q (q (q (q (w 0xc9c19d8b650251 0xcdc1fc83b30762 0x2d960dc80dd1352 0xc8c16c8c450251) (w 0xcdc1fc8b27064a 0x3740dc8b651352 0x1f22622ce09107e 0x347a704c53315f2)) (q (w 0x347e3aa8347122e 0x9fc0c382e31aed 0x13ba6bbc3f104f2 0x3ac0bf4e0b9572) (w 0x193442087c89c1b 0x10942998c329c1f 0x384e68887c89c23 0x1cda6d6c07b1b59))) (q (q (w 0x1cda70ac237044a 0x8ac476833f01da 0x8f270bc7e106fa 0x2e5270cc3a3174e) (w 0x386e1bb825b1b0a 0x19e63d78e090cf1 0x257453d85e715ad 0x19e4445880b07be)) (q (w 0xc243f089b10f26 0x1f2233cc7af10ae 0x2b5e1a0895d9c2a 0x88611082310e6d) (w 0x1eba118c3a11175 0x384c0e388bb934e 0x382640e8d2b0eea 0x292a68fcd1f0f91)))) (q (q (q (w 0x2b6440587c90462 0x1cdc3d781b910ca 0x1dd407b879301f2 0x8c640e8d1f01e2) (w 0x1cdc118836f11d9 0x215a118cd1f01f2 0x218c1188e091a2e 0x2112118c95d1656)) (q (w 0x2576208840b07a6 0x22e61cc88b9195d 0x1e4a657c0f9067d 0x9246084d178a66) (w 0x347e21c8ab90de6 0x218a0dbc1b70795 0x28fc3e443cb9232 0x213a704c64719d2))) (q (q (w 0xaa43e44e13938e 0x382670488629c2b 0x32a464c63b1191 0xd1c39b80a3004a) (w 0x1e4c5bd815502ea 0x15742ad81bb0972 0xabc158864d0a36 0x202c1cd83991996)) (q (w 0x8c43fb87551192 0x218c201840107f6 0x1dd41e588570a0a 0x967048ad706f6) (w 0xe620bac3bf1985 0x382456b83fb1c2a 0x6ec0e286dc855f 0x3f41dc863b0656))))) (q (q (q (q (w 0x1006672824712c6 0x19345bdc5f70f91 0x202c20085630a36 0x150c0ba8aad055e) (w 0x20fc43180250a76 0x8c43fb83790f5e 0x1dd41e588570a0a 0x962eb8ad706f6)) (q (w 0x94432867110c5 0x3cc39b40259c12 0x2b5c70483fb1496 0x182405b86dc81e7) (w 0x3f4123853b00de 0x339446489c30cb2 0xcac5a083b912c6 0x20fc3c980f31016))) (q (q (w 0x19c443281750806 0x1dd41e5885710c6 0xde43d78e0906f6 0x1f2411887f715ae) (w 0x23242aa8a50855f 0x369c1a346dd9682 0x292c32682bf1387 0x147436e880b0732)) (q (w 0x1f2415781bb10e6 0x19c4432817507f6 0xf2c42b850510c6 0x1ebc704837b0eea) (w 0x8c43fb8ad706f2 0x292c4e142af8a36 0x38241fd8399057e 0x146c32687c915ae)))) (q (q (q (w 0x2194157863b1016 0xabe70488630ce2 0x8e42fd8d391359 0x150c2f0885d15f2) (w 0x1a142b1855d098e 0xa6c3c981bb10e6 0xfec41f839901e6 0x218c338886502ea)) (q (w 0x1dd41e588570a0a 0xde43d78e0906f6 0xabc11887f715ae 0x2ab42b140f38f92) (w 0x196429d86090802 0x2d0431d83b91192 0x20fc15780f31016 0x218c338886502ea))) (q (q (w 0x1dd41e588570a0a 0xde43d78e0906f6 0x3ce11887f715ae 0x17ac157c8f70c99) (w 0x96012886301e6 0x1fdc1d1832b1c25 0x3ce012881d0462 0x1f241848e170f5d)) (q (w 0x1fdc1d1833307e2 0x1dd4012881d0462 0x22ea079c80b01e6 0x207429987930382) (w 0x218c2928857004a 0x218a012c3470442 0xac439b422196f6 0x11fc01280f91816))))))) (q (q (q (q (q (q (w 0x3cc431852f0a66 0x1934110847e804b 0x1f22079c863004a 0x9432680f30bfe) (w 0x5c491402590c6 0xfcc1fc818f015a 0xcec0e381230252 0xe4a079c337064e)) (q (w 0x8d439b4221864a 0xac61bf8d4a8463 0xe621c9ce0f10c5 0xc6c1e643cb8792) (w 0x29ba200c4110816 0x30b457245e184aa 0x1a41bf82988dbb 0xa2e145859a9177))) (q (q (w 0x248e56d8a0f0c99 0x23ca233c50d08cd 0x2faa4e1cceb0266 0x15046144a51845e) (w 0x26c42478bd9060a 0x18aa56bc4f70382 0x2f8c0d78bef058e 0x1e2429f851f0ac2)) (q (w 0x231a5a0c4c113aa 0xe4a36ec68d0dba 0x332a5bdc8630a66 0x1fdc40586470792) (w 0x37419b8323064a 0x943f08b7b0f26 0xe4c431852f08fe 0x9462287e097c7)))) (q (q (q (w 0x1e4c5f1881d17d7 0x2fac3c94b7b96f6 0x37468b4be38a66 0x18b25f5c0250fc2) (w 0x592622c4c70616 0x90c3c9814b0376 0x218c3fb880b0a66 0x1f8419b8323064a)) (q (w 0x330e1c9851b004a 0xe4c6618beb10c5 0x20745f1867c97d7 0x2fac5bd83930aa6) (w 0xac10f873696f7 0x17dc18b8c39059a 0x138c0a44be38552 0x88c11844e189c2))) (q (q (w 0x14bc23f84e11512 0x104c1458a888463 0xdfc118803f08ae 0x14040d581c1103a) (w 0x2dec3ba851b1356 0x20b426085330f26 0x14bc23f85f311a6 0x101a118c8630726)) (q (w 0xb2c1d082a319d6 0xcd419b82090b6a 0x219440583250c76 0xc5c2fb895717c6) (w 0x1dd43aa837f0f92 0x11fc01287e116f6 0xa2e43183930a5e 0x30a442785411a39))))) (q (q (q (q (w 0x295c24789b105b2 0x1f841c9851b107e 0xa2c40e81c1004a 0x218c1c985330f26) (w 0x16d2118c23110ba 0x19e402b428b8c76 0x2dec3ba8553103a 0x1ebc50a87f710c6)) (q (w 0x20b601287e10462 0x253c4168ceb0f81 0x1fdc3e483251016 0x1d541098a15066a) (w 0x8c43d78b7b0eea 0x33aa416c0250fc2 0x27ba41fc7c1129e 0x77c0f482d1117a))) (q (q (w 0xd82427c5fb080a 0x1f64088813f1392 0x27261ba840705fe 0x75c42787d90811) (w 0x16d406983a11392 0x18ec19a83370412 0x219441f880b064a 0x943f08755113e)) (q (w 0x1dd41c987c906ea 0x217411887af16f6 0x22f439b484f905a 0x17ec19a82091496) (w 0x213c3fb83230f92 0x20b442e80250fc2 0x2aae31d8aaa8e6f 0x128616884a108fd)))) (q (q (q (w 0xff439b4be39872 0x2aac40588e517c6 0x8242fd889f10ca 0xc8c44483350f92) (w 0x1f841c9884f0fee 0x218c416885d004a 0x370c67188628727 0x1e4c3e4882d10ba)) (q (w 0x1ebc1c9881d13da 0x19e43fb47378462 0x1cdc405809710c6 0xe4c40e80570612) (w 0x2dec3ba8553004a 0x215a012c2310f5e 0x963e480251b42 0x224c44583a90515))) (q (q (w 0x944314231864a 0x224c2da888a804b 0x25fa1c9c63b064a 0x18a4316818705ce) (w 0x102c18e83cc8b6b 0x32f233cc37f1a96 0xacc38e47378222 0x3445683991996)) (q (w 0x78449642b38136 0x1cf42858d630e6a 0x15c5c483770e82 0x23641b380370e96) (w 0x34004836b0792 0xe401d8a810eb2 0x2450f88e28eeb 0x1cd23c9c757001a)))))) (q (q (q (q (q (w 0x1dd46e787931352 0xdac1e488d90742 0xe401d800d0012 0x26c04c8091140e) (w 0xfa41b547758e86 0x1d0c1b68c6a87d3 0x1cd41d08b1e8f27 0xe41c380bb06d6)) (q (w 0x23643ab87430076 0x1ebe00680090e62 0x1ebc5c48dbf0e81 0x1dd43a1803b0072) (w 0x22bc47147af84de 0xc243a989b10e6a 0x2446c87570f5e 0x30b43a947af801a))) (q (q (w 0x2c344458af90d1a 0xfe439a83050a66 0x71c47180dd01ae 0x373c19283371baa) (w 0x1cf46f183770e82 0x1dd43a1874b0f5e 0x1d5c006800911b2 0x37446187348f5f)) (q (w 0x1d046e78325066e 0x1d0c39e8de306ee 0x24398866f0eea 0x26a23e4c757001a) (w 0x2ec1b587350742 0xec01c8dcf070e 0x23643e4826f0e86 0x1cc43d787510eae)))) (q (q (q (w 0x238a05dc00d0012 0x1d046df87530bf6 0x220c3e480bb1712 0x1dd43a1803b0072) (w 0x1d5c3d787510cde 0xd9c00680090e62 0x2ee3a1803b0072 0xe405d864f07d1)) (q (w 0x1d0c04d80990076 0x1d4a05dc7750712 0xcd410988e315f2 0x14cc192800d0012) (w 0x1cf46e78b8d0e6a 0x24635837306ea 0xc943ab8743001a 0x1dd405d87930e82))) (q (q (w 0xfa62ff871c8177 0x1d0e3a784fb0e91 0x1d46078837d02f9 0x2453484f70e9d) (w 0x12e44ad4775801a 0x17ac2c7841308c6 0xf401b857b0c9a 0x1e4e2798d0d0a4a)) (q (w 0xdc23184b9145d 0x17123d7c03d0076 0x108401e803b1286 0x1d5432685eb0f5e) (w 0x1dd429284f30f26 0x1ebe44487408f27 0x24ac0698a8501e2 0x13cc05d800d0012))))) (q (q (q (q (w 0x1e4c3a947c98a4a 0x1d5c3a187750f92 0x1dd604c854e8e87 0xe84159867d0ccd) (w 0x236470c83f3140e 0x264048874b03be 0x340048a690136 0x34c0a081ab0eea)) (q (w 0xc8c19a80370072 0x1d5a3bac0bb0e82 0x28543a988e3113e 0x1dd40f9837f0e7a) (w 0x3400480990122 0x5040be80bb0e82 0x1dd601b803901a6 0xcda3c9cca30e39))) (q (q (w 0x2ec3a083230eea 0x27bc4c9871c8eeb 0x1f2604880090a5e 0x19341f4c5f707d1) (w 0x222405d47c98f92 0x6ac2018bbe8fc3 0x1f84069817d0282 0x1d0c01b80390eae)) (q (w 0x1dd43ac80570a7e 0x340048a690e82 0x90444d47758e9e 0x340048c81143e) (w 0x329450342418eae 0x1c74546802516be 0x904298816f0e7e 0xdec46c805703e6)))) (q (q (q (w 0x1d440be81410e7a 0x2401c877501e2 0xf401d8037001a 0x2ec04d80990122) (w 0x4040d9812280af 0x48c2ab84ea82df 0x1d620bec0bb020a 0x1d5c4b382419166)) (q (w 0x146c006800914d2 0x19c43ab47758e9e 0x7d23f0c7310cce 0x1d3c08280910eea) (w 0x15c6e787430132 0x1d1a3bac0bb001a 0x235c1d189630fc2 0xe8405d800d0012))) (q (q (w 0x1fde04c8a368fc3 0x128c38e85f70101 0x1fdc0bf864d0947 0x153c3ba87e10eae) (w 0x41428d80990122 0x1d0c3a7817d01a6 0x29a402b8dcf0176 0x1dd61d0800d0012)) (q (w 0xfcc1cd83cf0e8d 0x1acc072815b02ae 0x281c09380150d12 0xcbc19585570e62) (w 0x2f146e28cf3065a 0x26c04c8091138e 0x29a43a780bb020a 0x5f43ba800d0012))))))))) (q (q (q (q (q (q (q (q (w 0x373c0048a690e9e 0x3963a1800d00ae 0x14bc38e85f70e7d 0x9043ab895712ce) (w 0x4143a1800914d2 0x3402b8dcf0176 0x37c5ce417d8e8e 0x49c00a86868483)) (q (w 0xf140e286e50246 0x1d5a1e2c74b1446 0xacc3fb46899316 0xe841d18a070eae) (w 0x2ec04d80990122 0xfdc16b86a48137 0x2bc04d83591af6 0x48c0938563002a))) (q (q (w 0x4140be81c710ea 0x373c0048a690e96 0x2ec3a1800d00ae 0x2ea02bc74f01ca) (w 0x842c7409b8882 0x71463940e592ee 0x1d4c5d4874682fb 0x24042c981c70e82)) (q (w 0x5400b80190246 0x2262159c0bb0e86 0x2439880bb14ba 0x1192220c3a1001a) (w 0xacc2e6889d015a 0x16ac2d4824d0e7a 0x1d2c212844105c6 0x14dc221803d006e)))) (q (q (q (w 0x26c43c84eb0a82 0x15c288800914d2 0x373c05d8743020a 0x2b42e14441801a) (w 0x1d2c17185ab113a 0x35344a844658886 0x2e0c1738a93078a 0x2264196832f0656)) (q (w 0x1cf4159846506ae 0x11043a98a430af6 0x150443c809b0e96 0x41402b851109d6) (w 0x29a405d87431b9e 0x17021e2c00d0012 0x110601e803b0b96 0x1cf465c80431a3d))) (q (q (w 0x110c1e287550882 0x1444275854110f2 0x1d0c6e7810500ae 0x340048a690176) (w 0x2ec3a58d30878b 0x944220875488cb 0x259c3ab44418176 0x2bc2b187470a36)) (q (w 0xacc54981c512d6 0xcbc232873d0882 0x271c1ac8633065a 0x150404d8731078a) (w 0x41402b851109d6 0x29a405d87431b9e 0x1d1a159c00d0012 0x1cd439881c70d12))))) (q (q (q (q (w 0xcb6004800d0376 0xd5c171824d1571 0x49a1e2c105138e 0x26c08282b3065a) (w 0x2ec3a18a691b9e 0x1eba04dc00d0012 0x34c27c873501ee 0x373c0048a690136)) (q (w 0x33ea04dc0bb001a 0x13c4c342b38472 0x26e04d874e865b 0x1d544718b930279) (w 0xec3a5873d008e 0x1d3c2868749007a 0x29a43a1809b00ae 0x15e05d800d0012))) (q (q (w 0xdf419f822b11c5 0x3400480f100ae 0x30d458940578136 0x2c7c4d888710746) (w 0x146c29987350382 0x21d43a5800d0012 0x238a220c7430176 0x29a4220864d07d2)) (q (w 0x236402b87410e9e 0xfa63ab800d0012 0x14cc70684a31159 0x1106048800903be) (w 0x1cc43388ce90f25 0x243e488d716ea 0x56c39f80bb001a 0x1d3c006800914d2)))) (q (q (q (w 0xcd4104875707d2 0x2ec02b87410646 0x15c220873480af 0x3400483e90eae) (w 0x24643ab40578136 0x1cfa04dc0570e8e 0xd2407b83e99b8e 0x110608b83ed0176)) (q (w 0x6e409180d307d1 0xd2400684410e6a 0x414004811707da 0x1d0c04d80bb0e9e) (w 0x26604c815687d3 0xafc265813d0ea9 0x29ac605871d11fe 0xf401d84e50826))) (q (q (w 0xd1c1048099194a 0x78447189ad0ea6 0x1d4401b80390282 0x3400480570a16) (w 0x2441f4873901e2 0xec291871c8077 0x3400488e3194a 0xe40a081e10132)) (q (w 0x1ce428580f1006e 0x235a01dc05707d2 0x5040d5803b1942 0xfa439c850b01e2) (w 0x3400480390136 0xee02b80bb006e 0x6ac0f68ca111b1 0xcdc28580d30282)))))) (q (q (q (q (q (w 0x2401c8c5b0e72 0xc8c02b8037001a 0xf605d803b0e82 0x24601b80391279) (w 0x19cc2b989b702f1 0x258c3a3873103ce 0x2446e7810513c2 0x1cd429380bb0e9e)) (q (w 0x2400688d7007a 0x1a24398409180ae 0x4144f089630e8e 0x15c2858dcf0e9e) (w 0x3401e87350176 0x34c449403d8012 0xec3a0803d0122 0xf6006800911ae))) (q (q (w 0xe0a048c18507e5 0x266206840b062e 0x6ac1f983a10fed 0x142c01b80390282) (w 0xcdc06980dd0e72 0x26c004800d0e6a 0x2ec01d87410646 0x359a004c057007a)) (q (w 0x2402b87570cde 0x245cb87588013 0x2ec01d87410e96 0x16942e940098136) (w 0xde2d285ce801b 0x187201cc5a50ba1 0x16ec012403b8b4a 0x15e2e08024807b)))) (q (q (q (w 0x9204dc5bd0049 0x169430c40bb8b8a 0x9b62d2826c857f 0x921f4c5c70049) (w 0x172401244418b96 0x98e131802488cb 0x92251c6170049 0x974012426584ca)) (q (w 0x986130802484bb 0x92265c8dd0049 0x108c01245a992f6 0x16ee40180248847) (w 0x922decbb10049 0x24fc01245c1991a 0x118623080248b8b 0x922e3cac90049))) (q (q (w 0x238401245c999ea 0x173e51580248b97 0x922e8ca950049 0x22d401245d39366) (w 0x18664af80248c2f 0x9230ec8250049 0xbe401245b78b6e 0x1a26360802485f3)) (q (w 0x4b2360c5a51b1d 0x25f4012412d8b4a 0x1c7645480248dcb 0x920c4c1890049) (w 0x354401247399926 0x1cfe51e80248e7b 0x2b2a3a0cafb0049 0x359401247438b4a))))) (q (q (q (q (w 0x4f609e80248e8f 0x923a4c99d0049 0x16942f34025847e 0x16962d288b8847f) (w 0x112007c009001d 0x24845194045897a 0x179e21a8bb501f6 0x15723a5c0dd1759)) (q (w 0x1e023a7c543160a 0x2c623a8c7e71ba2 0x240514753886e 0xf3600483cc8147) (w 0x261225bc009096d 0x2437d47558012 0x19a600486688df7 0x1ba2364c0090d91))) (q (q (w 0x243b646e98012 0x1d66004878a8eaf 0x1f023b6c0090f4d 0x243ec47758012) (w 0x1e4e00487ee8f17 0x2eaa2ddc0090b75 0x2441a47a78012 0x1f0600488448f5f)) (q (w 0x17223e4c00918cd 0x2467545c98012 0x1876004861c8fb3 0x242a3f0c00911f9) (w 0x2446647ef8012 0x1c76004871c8fef 0x15ba401c0091991 0x246a5456f8012)))) (q (q (q (w 0x20760048b289017 0x3812412c00918bd 0x24158482d8012 0x100600484008563) (w 0x20fa41ac0091385 0x244e4483f8012 0x19e60048678908b 0x302a004c00912b9)) (q (w 0x282a427c2a50586 0xaac4aa4857863a 0x202c0eb878a90bb 0x314051480b8802) (w 0x66620582eb0332 0xbae2ba83db1abd 0x3272048c0910479 0x444051423d8c1a))) (q (q (w 0x1d1a432cc1910c7 0x174a3a3c37704c6 0x2fa42f3487986ee 0x1f02441c60b086a) (w 0x22a61bf83fd06d2 0x2be245ac0fb14e1 0x84c42a85fb0942 0x1c2426444a18412)) (q (w 0x314417487ae8e13 0xf241cc82430012 0x1ebe1e6839a85d3 0x22e63e285ff1881) (w 0x2a62466c8b70c99 0x215452b83a7074a 0x7406c8209119a 0x311c41b88931116))))))) (q (q (q (q (q (q (w 0x28a46ec8ad0f1e 0xc4418c8a990302 0x82415b8c39117a 0x32544e7801d01b2) (w 0xaa453d87f31112 0x193447b88dd100e 0x606456878f188e 0xade1d381ad07e5)) (q (w 0xfb433d81810f89 0x60645c86471172 0x1d242cd85a91039 0x60442c45a988ca) (w 0xe9461583f08303 0x1d262bd82b71852 0x30e4116821f14d1 0x215425085909173))) (q (q (w 0x193457c85eb057a 0x201c51d839911ee 0x2be215ec633064a 0x174440344a191ee) (w 0x358c175885b1616 0x22b4212878f001a 0x17ec2508a891bfa 0xcd4104821310aa)) (q (w 0xfe41d08187057a 0x33dc3e28837166e 0x60642c81810f56 0x372215ec43d00ad) (w 0x201c42082af115a 0xbae42a82131116 0x30e445e831b13dd 0xaa432688ad059e)))) (q (q (q (w 0x342dd44a18f4e 0x37f43f980a5084a 0x824555868d1512 0x63419b83db0ee2) (w 0x18ec57f8c5b1116 0xbac2508807064a 0x216c15788ad0f1e 0x9bc41b884112ae)) (q (w 0x2a2c1d0838c855f 0xb2c14d82a30fb2 0x316c44587710412 0x18ec2fb8325062e) (w 0x1e3c15787ab100e 0x235445c85f7115a 0xabc3d583171946 0x27dc537429b9032))) (q (q (w 0xd8a151c3bf0c1e 0x2702157c5d31b5e 0x6060c088590536 0x19a214dc7d9028d) (w 0xbae3ec81e907a2 0x1286031876d0cd1 0x135426e82eb0292 0x18c0a342eb86fe)) (q (w 0x183e2f988d28ba3 0x23da230c26308c1 0xdcc17448419996 0x216e1f488da85d3) (w 0x32ba0c0c1810f89 0x29a245cca6918ba 0x23760c087dd01da 0x1f741bc89731171))))) (q (q (q (q (w 0x24a42ce48b98302 0x2162470c8590b3e 0x23dc50788fd8c9a 0x8c3f9490b90b2) (w 0x17cc47e84e31292 0x20a421a890b1512 0x2a0c47084650b9a 0x8cc3b888591096)) (q (w 0xfda119c1810fba 0x37aa271c3050756 0xe8447e8d790bd6 0x7dc2e28a4b11ee) (w 0x20dc1a38db7122a 0x1fcc115877104de 0x1f7442c87c51a22 0x206411988550302))) (q (q (w 0x37744d4422b9172 0x34443b8878f0456 0x20640c087dd0f8a 0x1f743e28d5b1172) (w 0xdf4451422b8302 0x31740c087dd0456 0x35c2115c1810fba 0x244c46e423399d2)) (q (w 0x6043ee83711a6e 0x1f1448b89029053 0x36da41bc1810fba 0x1f743e28837109e) (w 0x2de43c748558302 0x20dc0c087dd01ee 0x1e3e11587ab0ee2 0x20a43f98cf7012d)))) (q (q (q (w 0x8ac42a88070f1e 0x271c425478f8f8a 0x292c403832b0772 0x1fcc43688d507f6) (w 0x1e3c40c891306da 0x3c43b88db710b2 0x1f163e281810fba 0x1f72414c95310b1)) (q (w 0x1e3c40c81810e9a 0x8dc50280ba906f 0x1f742768a690866 0xe6417882030302) (w 0x2a0c0828963100e 0x235458b87f31096 0xd1c41b87710456 0x1f1442c834307f6))) (q (q (w 0x206441481810fba 0x298458747718f1e 0x23543b8824d068e 0x1f1458b87f31052) (w 0x1e3c40c822b0f56 0x60642c81810fba 0x119a115c37f13e5 0x1a42e44771921a)) (q (w 0xdc41b2478f8882 0x1f160f485ba8f57 0x19b23eec1e91aa5 0x99410347f3847e) (w 0x20663b68362900f 0xd12414c3791371 0x17d4167483786de 0x369416442cf8552)))))) (q (q (q (q (q (w 0x18c5ca484b99a6 0xcdc048835490ab 0x223a048c323139e 0xb946ba4355862e) (w 0x266455a85ad0dfe 0x4bc47948598af6 0x28a097c7d904be 0x2bd2447c3190622)) (q (w 0x13f45f048a386f6 0x237607c8c7a9173 0x1b9a470cb271899 0x14fc49c8c1f19a2) (w 0xc9c00b88e1160e 0x4a419d88890c62 0x316c06e81bb066e 0x23866c085050e96))) (q (q (w 0x1f323a0c3b90e81 0x2d460148fd8966 0x105a481c5630aba 0x12bc2d6490b80aa) (w 0x13a441949158956 0x248627d8c1c9233 0x24a63b584ff1065 0x20ca496c3af18b1)) (q (w 0x7410d493d89ee 0x20ca10dc889066a 0x1c4249fc8231242 0x16843df823b044e) (w 0x12a421286270bd6 0x24542bd883b095e 0x24623dfc4ad127e 0x18aa48ac4ad0956)))) (q (q (q (w 0x13ec419493f8612 0x34cc3f64915922a 0x12b4682892d0742 0x204c236808b0112) (w 0x208c292894d0e22 0x2002388cd0d122a 0x233c33c80fb15ba 0x19d41bf81ed0fda)) (q (w 0x24a403487110b92 0x2454411844109e6 0x12ac48c8d0d0f7e 0x29d431345c9895a) (w 0x12b425784a90ab6 0x12a4647855a8e23 0x189c2f5893d095a 0x17240c084af0952))) (q (q (w 0x108e2fc84228b93 0x11fa400c5f311b5 0x245441187bf0846 0x2c0c31883348847) (w 0x1e9410983ed1622 0x17ac5ed48cf8b92 0x1e9410988cf0c8a 0x20ec47b88cf8b92)) (q (w 0x24f45a944238846 0x233c29281810a36 0x108c400883b9076 0x20ea211c9151046) (w 0x208c3df842307d2 0x12a449f4423922a 0x204c2e487a5095e 0x14240c044238846))))) (q (q (q (q (w 0x12be33a81808953 0x6020f3c1e70301 0x19bc0c045098ce6 0x149629281808b93) (w 0x602285c50b0301 0x14b40c045658aca 0x7960f281808a5b 0x6020f0c1e10301)) (q (w 0x14a40c045278a4e 0x148e29181808a53 0x6022a6c54d0301 0x13340c045698ad2) (w 0x143e2878180899b 0x6022b5c56b0301 0x7b40c045678ace 0x76e0ed818083db))) (q (q (w 0x6020ecc1d90301 0x7bc0c041d583aa 0x7ae0f5818083df 0x6022bcc5790301) (w 0x15c40c045738ae6 0x153e2a9854e8303 0x134a267c553099d 0x154c33e44d38aa6)) (q (w 0x19be2a9867a8ae3 0x7d2288c5530a21 0x154c0f941f58aa6 0x7c62a981f083e7) (w 0x25322a9c5530ced 0x25441646738a1a 0x261b980088ceb 0x1f7233bc1e910ad)))) (q (q (q (w 0x66c5fc467b86fe 0x140e2818bba8337 0x35ba097c37f025d 0x18ec0c6467d830e) (w 0x14ae27b852a831b 0x12bc2958711095d 0x11b4046808b0112 0x1922044c47508e6)) (q (w 0x17ac5a8408b8a4a 0x22a044c0890c8e 0x12ac274408d8b92 0x13dc046446d895a) (w 0x11b6423883308da 0x12b425584ff09d1 0x1fb41d087aa88e7 0x13c44968c5901f6))) (q (q (w 0x11cc3b584ad0956 0x11b441980891026 0x22421187d68113 0x108e1848aae8113) (w 0x210a236c4af0115 0x1d0c33540898112 0x102420583150eaa 0x11ce1bc867112ae)) (q (w 0xd3e319834f0b61 0x1db20c5c18b1b0d 0x98c30b447583de 0x12b6044889c8957) (w 0xf1a278c08912e9 0x2244e643c78112 0x185e04489d08a57 0x1a32388c0891449)))))))) (q (q (q (q (q (q (q (w 0x22437f468d8112 0x1d560448aa28dff 0x23a351c0890d45 0x224352408f8112) (w 0x1aa604486a88d4b 0x1c12348c0890d21 0x22437e47058112 0x1a2e044868a8dfb)) (q (w 0x11da340c0890d01 0x22446344778112 0x1e960448b2e8ed7 0x73a3d5c08915a1) (w 0x2245b841cf8112 0x1f5e0448abe8f7f 0x2e12356c0890d59 0x22451147dd8112))) (q (q (w 0x20060448bfa8fdb 0x2f3a409c0891829 0x22463a48238112 0x131604484c4905b) (w 0x1b7a419c0891961 0x22451646df8112 0x210e0448d5e9077 0x72a423c089114d)) (q (w 0x22437341cb8112 0xa76044829c8dcf 0x358a16fc08905bd 0x2245e648578112) (w 0x15d60448574913b 0x2c2453c0891851 0x2245a540b18112 0x233e0448d4c918f)))) (q (q (q (w 0x295a446c0891119 0x2246e548db8112 0x22160448884922b 0xb1a48cc08913b5) (w 0x2241a542c78112 0x24a60448af28697 0x30f2496c08913b1 0x224023493d8112)) (q (w 0x3ce04480f2808f 0x1b7249fc08915ad 0x2246bb46dd8112 0x25260448b409287) (w 0x1d224a6c08916c9 0x22404847498112 0x216604488588123 0xf2044c08911c1))) (q (q (w 0x17cc64b48e18c0a 0x4c16d45f98bf2 0xb6e353841a8027 0x254615385f70595) (w 0x1524a9c0f1122d 0x19cc4b749559702 0x106c37786fe92bb 0x2e605c828e92bf)) (q (w 0x59237bc6f70e35 0xd124b5c14d01aa 0x30ca4bac0f116ae 0x20724bdc4250a4e) (w 0x161431a497d8406 0x10240f783cc8b0b 0x1a0438744018802 0x7bc051470f8a42))))) (q (q (q (q (w 0xe9c5d2497f83b6 0x7c606281f0930b 0x261e3b681ef0011 0x31e20d1c1a30a9d) (w 0xf341cc4993849a 0x26b60f280a2933b 0x16b24d9c3a30121 0x7434349c3886a)) (q (w 0x360416a81fb118e 0xfc41f9888b1126 0x1a321c6c325071a 0x272661688c7181e) (w 0x106185804104fd 0x14ec55985ef0fad 0xeac1f847d78a86 0x2e9c5e8868d0602))) (q (q (w 0x27462928644939b 0xcea073c0e70e61 0x28a4ecc021003e 0x36443e649db8cea) (w 0x1e5c62b889a93e7 0x281e1bc8de093ef 0x13fc09180d313e5 0x1de43fd8853020a)) (q (w 0x6e44fb49f392c2 0x1de4503882113e6 0x231439849f392c2 0xdbc4b0883701f2) (w 0x3a4f9cc5713e6 0x20dc4fbc0f9175e 0x2be43378524940f 0x282e3e688e591ca)))) (q (q (q (w 0x288e4338a0f87da 0xbbc44785bd0641 0x12ac2328461034a 0x280c57c42ef84c6) (w 0x26ac2dc88308643 0x6ec06e864d0a36 0x118643385f910ce 0x11f6433847d0f99)) (q (w 0x3fc37f8c2d0675 0x280c2eb885310e2 0x48c439847d0c9a 0x219c0dd80dd09e6) (w 0xd5a230c46110c2 0x11f61918d13144e 0x1b2a255c049182d 0xc6c53545b98bd6))) (q (q (w 0x17d416782cb0b42 0x1f640a442cf8552 0x14ac37a87529407 0x1d4e08281010d1a) (w 0x289610880df1201 0x289e1b982631909 0x2f92515c58b06ad 0x8dc6574a2d860a)) (q (w 0x1a2c38d4a2f8e6a 0x76c3e08408947b 0xdcc2578009130e 0x261e31d8bd483b7) (w 0x28ba521c30716fd 0x36ec3c14a2f9226 0x1b6e29f86da94af 0x18b252ec1cb17b1)))))) (q (q (q (q (q (w 0x156c37986fd0922 0x18dc2748aad0872 0x13dc49c86db0c72 0x156a534c0870a7e) (w 0x122c3874a6b8166 0x29a460f81bf08ae 0x16ac556855b0ac2 0x25941a982e509d2)) (q (w 0x197431b84eb0212 0x14fc27b89390c72 0x144001825494d3 0x1b5c2458457111a) (w 0x23c17a889d0d26 0x2ab42ad8a690d46 0xd4c27482e50b56 0x42408386390c6e))) (q (q (w 0x13ac49c865d12ca 0xe6e2853f09ee 0x122e034850d0291 0x13dc27583511401) (w 0x2df2349c0030a7e 0x14fc274862f0b4e 0xd361a684ea8b4f 0x3632252c5a7094a)) (q (w 0x223629f84f70db6 0x24e629f894914b9 0x7f42ad851f0395 0x25963048bef155a) (w 0x297629f893905e9 0x18b2534ca6b0ab9 0x29a4263851b12b2 0xebc29f8a5d0db6)))) (q (q (q (w 0x1a4c00183bf0782 0x11fa36dc4f71b8a 0x11ac55c449f893e 0x11ae29f84e914d2) (w 0x14fc27b824d0949 0xc543ec44a58006 0x297636d87e292b3 0xdec535ca5f0eed)) (q (w 0xebc1d0881f0816 0x2f640d586db0006 0x1b6c2a984f70a7e 0x1d343bb4a758c9e) (w 0x3c427c877694f7 0x5f47054a8381a6 0x1ddc3d88105094a 0x2a0c1a1837b06f2))) (q (q (w 0xebc29f84f7103e 0x1b6c00183bf0782 0xf12252ca5d14ea 0x4140be84ef069a) (w 0x20a41bd87b10eee 0x13dc40f87951372 0xd3637a86fe82fb 0x5f21e2c5db0872)) (q (w 0xc1e083af0a7e 0x129452e8a750db6 0x1b6c29f8a6a82fb 0x169c1e244a589ee) (w 0x1bf21e2c6510c6a 0x10e45be86f30c6e 0xdfc20543c5878a 0x169e65485530f62))))) (q (q (q (q (w 0x176e53481cb0ab9 0xefc0e58bd905e9 0xbd629f83af0782 0x36543398b9b0101) (w 0x349432785a68103 0xbd40528081105e 0x1b6c406881f0742 0x176c28d817f0772)) (q (w 0xf041df811702b6 0x13dc29f8003075e 0x3802040c4a501d6 0x1ec4109885f1292) (w 0x8242a9840b06fe 0x1a4c0408795066a 0xc8c27b83a10c9e 0xebc40f84a502fa))) (q (q (w 0x2df2040c6db0006 0x14fc2638965113a 0x7f42b087950a3a 0x14fc0d581df0aba) (w 0x45c27b83bf0782 0xc1d7881f094a 0x1df2001c0810db6 0x28543c8408195f2)) (q (w 0x1e54292808082fb 0x1e0a040c00302fa 0x15cc33c85371192 0x23220bec1ed095e) (w 0xebc3c18c950162 0x5f43be84790f0a 0x45c00185250a16 0x224a040c0810ef6)))) (q (q (q (w 0x2c61dc888b0516 0x1df2040c0810f29 0x8dc007417d945e 0x3c41a3877d122e) (w 0x35ea040c0810efe 0x1a945f78ab9008a 0xb942a385451af2 0x2e2c1ac84eb0b56)) (q (w 0x41427f83af0046 0x1e12011c0810eb6 0x1e54001802308da 0x116677800e8047) (w 0x914040c0fb13c5 0xbd6213800e83fb 0x1a2223cc2630b8d 0x119e0348467121a))) (q (q (w 0x7ac2b9c1d90145 0x113a142c2850b4f 0x22f22edc48d090e 0x2f5c51f4693846a) (w 0x2326292864c9053 0xf1a4b2c5e30b8d 0xdd408a4a2f964e 0x24c06181490282)) (q (w 0x142a061c4e50926 0x11e430d847b099e 0xbc0158a790292 0x25430e878f001e) (w 0x21e41ea85bb03d2 0x18ec3dc449386ee 0xbac326478f8cb2 0x289c3c7886685d7))))))) (q (q (q (q (q (w 0x181430d85e305d6 0xf54249821f004a 0x25434488790742 0x16ea012cd4f0b76) (w 0x9601282eb80c6 0x187401282eb051d 0x299a012c37704c6 0x1a4c00742eb81de)) (q (w 0x31e463e88608927 0x214c530884c8c37 0x133c24b85a08c3b 0x3c018802914f2) (w 0x96c1af8037027e 0x1db4031828f0532 0x143441a8377080e 0xff43344299804a))) (q (q (w 0xa662858299063a 0x12ba18ec0630b15 0x1284147435f98fa 0x50a1fec3771152) (w 0x1f641bb867b10c6 0x133e077873a892f 0x125c12d80ef001d 0xa661fe825f0532)) (q (w 0x4ba1fec4fb1769 0x14fc500412f92b2 0xa640978008892f 0x4b609687968013) (w 0xddc47987d9027d 0xa66479829a825f 0x2411180370049 0x7b428581488537)))) (q (q (q (w 0x2411a80368b17 0x13ec2f34689804a 0xdc11788e28bcf 0x9400486890536) (w 0x118c24a84d28537 0x1434339858b0cf6 0x12564868033005e 0x1542339c5510301)) (q (w 0x13842bc81810a12 0x15461bb81ed1886 0x21433b876d080d 0x2161bb848b01d6) (w 0x202433bc63b16f9 0xe6447f8861109a 0x1f643b682fd0c0a 0x24104808503d2))) (q (q (w 0xf544cd4085804a 0x80c10f8551010a 0x104c40e84590842 0x173400482810512) (w 0x2cfa042c3770a1a 0xddc14c428986ee 0xddc26688188533 0x94486850d08c6)) (q (w 0x1f34305878e8843 0x87c69983a10792 0x1cc222cc009004a 0xa2422c873b1b52) (w 0x21414c80fb0842 0xa0414d84950a1a 0x216012800906ee 0x310c00787c11249))))) (q (q (q (w 0x1f641bb850d00be 0xa06012890d11e2 0x24943e083d306d1 0xa2600483770402) (w 0x3ec3e183fd0f79 0x3c017822d025e 0xa2400480250502 0x9aa004c4a1010a)) (q (w 0x2a3c3de402581da 0x244088aef0ffe 0x13cc459850a810b 0x3b609f814901f6) (w 0x91412f84970ae5 0x1ffc07686750016 0x1c8c02e80ef15de 0xddc3278827010a))) (w 0x2e52042c0091022 0x3bc2178035017a 0xdc14780851062 0x5ec377052a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69825498636343),(3,222653386473476),(4,106115154387097),(5,6899911046515465175184),(6,128106527785063),(7,1327236),(9,1207009231430066185),(13,663564576439790453701067644944),(17,702631366697082908),(18,824258248953766021),(27,128108407095399),(28,128108406833255),(29,139654017171559),(30,130857454583910),(32,22542404427781),(34,99517413433476),(35,31133418919791601765507113),(43,127556637737062),(44,69218235057809073017856133),(47,1044945627757355141),(48,8449545644995675234437),(53,3800425643785031442457),(54,7379517376985113370756),(57,55616971036922052972101768),(60,140200014946461),(64,83016819318822),(66,60453043250254894620008520),(68,4685909879074010144793),(69,17181941856),(70,17114832992),(71,222654191878160),(72,35738289102901),(75,35738087776304),(76,633883637795493608715499864216),(77,130857454321766),(79,69823350923296),(80,139103926198300),(81,11678236816),(84,837725059920863261),(88,571989591960494130),(91,436871705521168396),(92,55617081717386495296413837),(93,130855172620390),(94,33234411994054274829476480576085876808),(96,8560118005452542083217),(97,544758906991466359780726218900),(104,9371774751293301792894),(114,486445391383642117),(115,9371675658906017898622),(121,3579064702804546494484),(134,84023517550922875531362322),(135,8052334516090524899441611322310664),(137,10604445847),(138,12215107735),(150,9371846795138746294300),(154,6899798442230055862412),(156,1031429879932026944),(158,8412616126399956435046),(172,544755279365331172319833596052),(176,2804229396312455528452),(177,46857153055948558150017808277369405452),(181,138554170384412),(183,3579064697305511960596),(184,436899747295633425),(185,15705284636),(186,69822679736361),(187,92919605436553),(190,101167217737756),(192,8191345279406278180960),(193,1031425481885556869),(196,1139536611417333862),(197,16321753065004891730231300),(198,69822948196383),(200,427876053152079903),(204,77378373754333815217905815),(205,101167351996575),(209,14966546529),(210,101167352037535),(219,3246811620502199779345),(229,19344510362924130330935312),(231,29016581061176261829951504),(234,88521357631584),(236,88521357598816),(237,1139516820879122528),(240,88521223381088),(242,88521223315552),(243,106113677893728),(245,88520954880096),(246,106113677860960),(247,106113677795424),(248,6530872568505076744289),(249,7084274890716363227233),(250,7084274890716094791777),(254,91819354808373),(258,7969822202239789465736),(268,1918641547994135150596),(269,88255274428409791583158306),(272,549471593689333786),(277,70125113998057619821215897),(280,69823350923317),(281,77380587575316032777453724),(286,56631426015279),(287,16040419431),(288,454892702778204165),(289,106115422937242),(302,92919941062758),(304,96218610196582),(305,100616656707686),(306,100616522457190),(307,1139540460849029293),(308,819750800968704165),(310,100067035111527),(322,4381431328605709904279086085627954),(325,4685752250338071846933),(326,139104126533718),(334,2474704055180660948274191175729168),(335,788225053687054499),(337,572016529995374639),(343,7010591510957722165349),(344,9445602263283522674841),(345,1058471819668267181),(347,35738087579677),(348,4219248810406530747288944932692101),(350,127556771954790),(351,131407344418919),(352,106115154485288),(353,102815948365981),(354,55617339989819574940057736),(355,38387453479840842101538832),(359,71032841380442767019507868),(365,1769956439830863876),(367,3726688208735562776580),(372,1153027620029784233),(373,138549337989269),(375,8449473578054781837414),(376,100067035119783),(378,13490495650),(379,102816082641063),(380,8560181062994285076582),(398,55617081717385395046588455),(399,633883637795457575520098844816),(400,9372085528808406753406),(406,3800358072196287201305),(408,67076987772963),(421,146093548878440189719952359428),(422,179777265418316),(423,463909248217538583),(426,9445602264933125693609),(429,105564190449728),(430,139104127287360),(431,77682818832005775491784777),(436,7010591510957521100953),(454,4501298322049729994777),(457,69823149596725),(481,1139516270452121664),(482,172880392020399584477635330991548212437042),(483,38083487868852574695440400),(485,106115422937258),(486,106115691405456),(493,218256615219229),(500,128108474212454),(501,869297544769232919),(506,139654017663147),(510,56630687899670),(512,77378373740823016268734560),(523,396351403905458184),(529,328798509677707289),(534,4095668133351443996708),(539,179226167279687),(540,179227241021511),(541,179227241136199),(542,1638599),(543,128106528039079),(544,128106594902118),(559,8560230603689764896913),(560,76774795999963825458880537),(562,128108473950310),(563,1031434827868741785),(565,314467601165969492718054129694),(566,16980123744),(569,77078355922233100755869799),(570,869299743725199456),(571,222658218901580),(572,130854166012006),(574,4381396661448205424659760448610342),(575,1917132),(578,463924094242054217),(581,7416419872882147139732),(583,6510092305),(585,129757741392034),(587,572013784035156006),(588,140754468577477),(590,125357748953229),(591,15906717917),(593,140203773485158),(594,684616968858951735),(595,118761014403205),(596,14564270176),(597,22542538711057),(598,21762362033678585266511876),(599,141304224292960),(600,12483567771),(601,1153061159563534462),(602,105559089479705),(603,842273747243344016),(609,55617340003333672759754888),(610,14610393317412751114290),(612,12396707466273219805200),(613,125907571605606),(614,114912455172192),(615,89070710726742),(616,114912656949392),(617,114912656490593),(620,17614238570641016491630231957488771088),(624,8154348190872022229128),(625,35737819275296),(632,255041944517008945423063318532),(636,3579060193705750372372),(641,436889297707253777),(644,141304358510688),(645,14563876960),(647,119310501748832),(648,119310434631777),(650,3579082731498989232197),(657,14832738400),(658,16980353120),(659,14832345184),(660,139103053652064),(661,16624427273292065200537604),(662,139103053258848),(670,3579082731499056005151),(676,866596112205264287751437795350),(677,12913288357382577635358),(678,140202699120736),(679,14966571105),(681,141304291885153),(690,141302211223648),(691,122610110439520),(692,141302211158112),(693,141301808111712),(694,9482567811772752035991),(695,8117409660680814149780),(696,141304157175905),(697,783714856117338208),(698,19647000130797662296588317),(699,828762947555868816),(700,9445723876418527690848),(706,122106009264069174081503266),(709,7121271958905895845984),(722,7010605022307300057191),(723,95668317397088),(724,129757741391974),(730,32644539188210306969206808),(731,828762947690086502),(732,130298906320932),(733,869295343665283174),(734,1031417234541813862),(735,252568181017997329590189760516),(736,1031433177661751398),(737,60476360892425),(738,842268249416818790),(739,130853226463334),(740,141304359002208),(741,1031432078418583654),(743,1153061708111528038),(744,65288783422205408773849233),(745,855785096552456294),(749,490940743062986822),(752,727939572995847766944275300386),(755,55617339958271283777167433),(764,1144053409479696510),(768,5111630262894033054227367273234565),(775,1139539913710575785),(778,13503584176538450182190),(779,3800475185030400983044),(780,828762947690102886),(781,76775201724750657921556518),(782,1144039656590589990),(800,14905536732737445773370),(809,855784545856987286),(816,12819243073),(820,855784545856987280),(823,141304291393633),(825,76774907085813264256581728),(826,139648782508177),(827,572017632325853243),(828,9445602263283052839065),(830,69822679621663),(831,3689528979070252105732),(832,213862125879372),(833,216056316706820),(834,4685909893919765954589),(835,218255339962372),(837,220459195646028),(838,217706389553168),(839,864780199165861952),(840,224853215133712),(841,129757741392005),(843,3252489),(844,3350793),(846,3219725),(848,3350797),(849,213858098855952),(850,215507366297616),(851,3219781),(852,220455168622608),(853,3219805),(854,272377942098587924779252301840),(855,1254504710997364850692),(856,3252501),(858,3186967),(860,3252503),(862,3350807),(863,3219739),(864,7010605022307299950695),(868,140200686117008),(869,59380406329380),(870,3219749),(871,3252517),(874,3252519),(876,3350823),(877,1139480531223371831),(878,250091091570731959960937316368),(879,2361403943108015800336),(881,3350833),(882,70124191570778093102628966),(883,19345137664825822487494672),(884,140200551866512),(886,3219821),(887,3252549),(890,3252551),(891,2875719),(893,131403519107230),(894,216061149134924),(895,217710416576588),(896,125907840114851),(897,13355991172),(898,224307486343244),(900,14462742802528689586192),(902,2760969),(903,477432693832384540),(904,4648863265240457224222),(910,125907571744870),(912,15637995689),(913,109962035494984),(917,12148056104),(920,139648849444990),(921,125355198283876),(922,89070911914012),(923,869299193969369241),(924,1031433178601300070),(925,10872717398),(926,8781397832704889380886),(927,855784545856962662),(928,8559861274430962884663),(929,131407545745511),(930,454892702174224403),(931,7416415369282788204646),(932,31133566390146005507219472),(933,3579064696205866115094),(934,12953493657),(935,4686022487209253994527),(936,819744746271850524),(937,2089266469166206439732616066367492),(938,16624242828369326241873924),(939,140200551833744),(940,12819243169),(949,3911115109377417396240),(950,106115691372688),(952,1031434826929086567),(954,7121285486199130292377),(964,572010485164728393),(965,106114751766686),(969,9445602261634725028000),(978,1765480877145907216),(979,15369347237),(981,1783495275789672464),(983,106115422699664),(991,1783460091014864912),(992,106114751733918),(994,869295344202227814),(996,12148031637),(1003,314468810239385581780715552784),(1004,106114550341785),(1006,26295833830209098598187012),(1008,1148557006153908407),(1014,38083524784860919274651664),(1015,101167217844372),(1017,1148539963522244711),(1019,15369412756),(1024,16019964363487499526471684),(1025,972881985667440797),(1027,824252201304350822),(1029,9445602263284059578521),(1033,16624242828372074685399044),(1034,869297544702009501),(1038,13221798050),(1041,38387195238934609922474000),(1042,95668317429913),(1044,139104127516845),(1046,32040260867454665727688722),(1049,14610258191279907536926),(1051,824258248953856148),(1052,1031419433833488524),(1053,29015916919841163728584720),(1054,15906676909),(1055,869297544702042265),(1056,1139541012685242555),(1057,1783461189653897245),(1058,477902285892876022681290571817),(1059,572010483352559669),(1060,15705350341),(1061,505132735147832843853550944389),(1063,12550774947),(1066,1148518521636069513),(1067,571992890361061405),(1068,255046176790489851341811548194),(1069,129757741654118),(1070,842269348928454819),(1073,824254399589310608),(1074,455617249233495442757501714565),(1076,118759403888793),(1077,10201342041),(1078,17181941933),(1079,13422567513),(1080,3579078226250094084125),(1081,436897547534204957),(1082,436897548205482015),(1083,56631425949743),(1084,855784545856987238),(1085,55531578957860),(1086,54429986775078),(1087,495452588020785193),(1088,7099155351487940967603626408411166),(1089,55617339782617703163551817),(1090,3911115109376611991556),(1091,125906430894243),(1092,3691421716),(1093,3959857188),(1094,4685909891717588615185),(1095,97318390276254),(1096,127558718169252),(1097,3959857172),(1098,53330676531225),(1099,55528894382121),(1100,495452587550883862),(1101,12148048029),(1102,4686026979260921790480),(1103,1148557008569901229),(1104,17181941869),(1105,869294245495906437),(1106,13423018073),(1107,3726481018960361005072),(1109,495452590436704297),(1110,16980476061),(1111,139103590260893),(1112,1026915284315185189),(1114,83017289097269),(1115,129757741818020),(1116,3800421136337113128968),(1117,70125113998057619821199513),(1118,129757741351045),(1119,12349513881),(1120,129757741351061),(1121,17181941917),(1122,828762948092846232),(1123,1783461189653897241),(1124,16980476000),(1125,14966554779),(1126,139104060481700),(1127,1765446791144415257),(1128,990910678432129177),(1129,129757741654185),(1130,1157564200911634496),(1131,102265454100538),(1132,105563988983872),(1133,454899300653506589),(1134,12148121733),(1135,125907571646628),(1136,127556637286502),(1137,11544051844),(1138,1144053408942522541),(1139,98966919217204),(1140,828761848849703060),(1141,129757741654180),(1142,101167217844387),(1143,139104127090728),(1146,828762948092846230),(1147,16980459741),(1148,76472712416232191306178581),(1149,7010591510957722460310),(1150,140754536079486),(1151,56631627382820),(1152,30240126828564),(1153,2150175606163239298660135277543456),(1154,8412580045369423429668),(1155,9999654962),(1156,15705120965),(1157,5354774034573944441828098336489476),(1158,1630311),(1159,102260554547225),(1160,1148519072331456665),(1161,101167217877155),(1162,31132127499067310207008772),(1163,99517413482644),(1164,29016544167688114276597769),(1165,70126146975197199200444552),(1166,1139539363417817152),(1167,12550619199),(1168,56631157776457),(1169,16980418780),(1171,3579064707203264151583),(1172,217710617993306),(1173,1031445275444060308),(1174,220455370039326),(1175,7416311779893550694536),(1176,6899911046515867852950),(1177,140200283332778),(1178,1148520721666203798),(1179,12550676639),(1180,21103462044720837438695496960648085520),(1181,869299193969549478),(1182,30829600855720030204313616),(1183,30528956005472990432501789),(1184,810717758425391156),(1185,237704134358433848958984093720),(1186,9371810715761507786807),(1187,53330676359193),(1188,4685909892270431739933),(1189,129757741613093),(1190,4685869347227119624217),(1191,102816619552941),(1192,9335110943978099605667),(1193,99517413482649),(1194,22972247214594934089785348),(1195,140204713017537),(1196,869292046204280985),(1197,69826236964944),(1198,8117472716023735197750),(1199,3911115109379162546180),(1200,12148088985),(1201,69822948237334),(1202,1067482315645829222),(1203,140204712886465),(1204,495452590638030889),(1205,3394466639534704762899),(1206,139654017687739),(1207,100066430844982),(1208,59380137992209),(1209,106115020169379),(1210,125906430894233),(1211,59380540940324),(1212,3800466176732373262404),(1213,1031434826123780192),(1214,13221847205),(1215,106114550341728),(1216,127558718136453),(1217,1044961021390069924),(1218,53330676506655),(1219,5755956161480531337244),(1220,139103590449316),(1221,140204712665245),(1222,1143983578275848215),(1223,463904850171019305),(1224,436897547266080776),(1225,3800484190580187258921),(1226,67627213692964),(1227,328785314464317460),(1228,7181492294),(1229,855785096552456355),(1230,106115422830736),(1231,267426181867488269157762564120),(1232,3246955742287815188500),(1233,3578997135614385790996),(1234,729669461565677620),(1235,4362412064),(1236,35738288889881),(1237,53332488560672),(1238,783714856452989024),(1239,125907034874025),(1240,53330676416541),(1241,35738087776309),(1242,1053944579265757355),(1243,14966800539),(1244,12349513885),(1245,60480052568134),(1246,572013784303591497),(1247,436899746289025049),(1248,16980459693),(1249,495452590436966473),(1250,463924643527991334),(1251,391847256133091353),(1252,250083534935777610992762167314),(1253,454893802491289620),(1254,1783478783115190313),(1255,3691421732),(1256,140754468831328),(1257,139654956556414),(1258,4685909893919766347805),(1259,855785096552505513),(1260,4630945797),(1261,1144009973669544089),(1262,139646433239129),(1263,139654956302364),(1264,391848905669009433),(1265,30240126844950),(1266,104465886789671),(1267,454892702644117512),(1268,869294245496037524),(1269,4685909892270431715350),(1270,53330676359197),(1271,995381289220677764),(1272,83019034189894),(1273,139650124816510),(1274,3247018800378709966856),(1275,824258248953757845),(1276,213857293451268),(1277,8117346601489669456017),(1278,436899197540294726),(1279,70125113957525223174881425),(1280,69825901346854),(1281,65289115531160426537713800),(1282,131403183644834),(1283,824258248953856152),(1284,59380138057776),(1285,1144053408942522494),(1286,57430765657765662059315344),(1287,1144053408941981761),(1288,83019436851287),(1289,131400163344446),(1290,55529028624425),(1291,6899870508621260685452),(1292,463904850171043881),(1293,16980484325),(1294,477902285856014068528362815640),(1295,16979959965),(1296,3247018808627597598759),(1297,139653345689665),(1298,247727119315181573),(1299,869297544702009446),(1300,572013782222954537),(1301,455615133428821146869764079638),(1302,56630218072111),(1303,2555801506549746424808366040842256),(1304,3578997135614587117588),(1305,69825901150270),(1306,314468810017979609205023555600),(1307,104466155290780),(1308,8412471985915394564120),(1309,129205368479917),(1310,192971404951628),(1312,1955584570788981940228),(1313,3800322043399268081672),(1314,995408229403304106),(1315,27202085455049552476389380),(1316,1058441031329284259),(1317,104466155413667),(1318,486444288650280980),(1319,1058471818326024355),(1320,1139536612960870569),(1321,16980345005),(1322,6789181034780523896965),(1323,139098690371612),(1324,391843407506751513),(1325,218256615219220),(1326,6641399877020267503668),(1327,423386749323370521),(1328,69825901404198),(1329,1148548761762881719),(1330,89070643478552),(1331,16912760964),(1332,436900847076179985),(1334,486444288650321940),(1335,34088551882790),(1336,34088551882774),(1337,8412471988114417819676),(1339,67077390770226),(1340,62870636635070970534658181),(1341,138551418593304),(1342,218256615301124),(1343,109961364119641),(1344,1148520721598955670),(1347,121502545027104),(1348,1139539913710534820),(1349,7121298991500185829529),(1351,842273747243442339),(1352,55530169475113),(1355,76773578762589781089263742),(1357,12215083159),(1358,571987392601645097),(1359,32439284391977),(1360,3763523139640452431888),(1362,864726316518416407),(1363,436889300727308313),(1364,3910916932851065831428),(1365,4685738737340166479893),(1366,3911146642273739325470),(1367,328789163828871193),(1368,3579064689608527872017),(1369,38387305919409498479771664),(1370,56631627399206),(1371,463926291654434857),(1373,69827176489022),(1374,896264709727658052),(1376,819750251279982646),(1377,69825901084731),(1378,572010484828979259),(1379,1139539363417735222),(1382,1153060604908773428),(1383,1139531665695408228),(1385,495449290224181289),(1386,128656552230976),(1388,571992890763616281),(1389,139103993372892),(1391,69822948040727),(1392,2211032740307306873449629182214148),(1393,905319193217540233),(1394,7181475876),(1395,69827176489054),(1396,224307217875015),(1397,16912916645),(1398,680100174488068169),(1399,69825901109307),(1400,11788391926418074075545604),(1402,828761848849571973),(1403,69825498669118),(1404,139103590645933),(1406,128656552034344),(1407,8523309103),(1408,69825498406943),(1411,25993897523213369436422148),(1412,9482765963556937007156),(1413,35738087710761),(1414,35738087579673),(1418,8449514110450958409861),(1419,106115154485396),(1421,328785315336847385),(1422,26391030841349),(1423,53330676531229),(1424,549473243359518746),(1425,65289410679056260041703569),(1426,3246919713490326421521),(1427,396351403905458196),(1429,106115154485412),(1430,59380406231075),(1432,105564659392553),(1433,139104127189044),(1434,3246811620502199762961),(1435,4362584105),(1436,69823350923305),(1437,16913350860),(1438,7969822190145161535621),(1441,43985633058864),(1442,88859811120687052333850632),(1443,26391030816776),(1444,454889953395154949),(1446,51987721358538431929761808),(1447,5923146977392594690244548810153988),(1450,125906229493925),(1451,15369412773),(1452,15369437365),(1453,3579064697305511960584),(1454,35736879570961),(1455,463906499706937385),(1456,250090184728802307448267677721),(1457,5638727773255976118991888419274760),(1459,69823350825001),(1460,128656551936028),(1461,59380809375812),(1462,722987208006798498413974454276),(1463,436899747295649815),(1465,572013781484757033),(1467,67077659254834),(1468,35736879603737),(1470,572024230268117079),(1473,216057726263300),(1475,1058448727910678691),(1477,4685968438514153873433),(1479,3246811622151735681029),(1480,38387305919409498479984711),(1482,1148518521636069520),(1484,128654404575399),(1485,1135011572252778628),(1487,215510050996295),(1488,3173164278886158188548),(1489,212942311331950671283905249284),(1491,53330676473887),(1497,3579060193707361017881),(1498,463919145969852438),(1499,53330676416537),(1500,4685909894469522219088),(1502,60479649685552),(1504,486445391383273513),(1505,3578997142212260896793),(1507,69826371108955),(1508,35738087776297),(1509,76473007541679302886227992),(1512,53330676359185),(1513,55531981414441),(1515,139102986543277),(1516,436900846807621664),(1517,486444288650321956),(1518,240189082819596848264777154576),(1519,69825901404230),(1520,3800425643785501351944),(1523,3800425643785031327761),(1526,572016533216960585),(1527,4685972943763988004880),(1528,454892702644117542),(1529,486444289657053225),(1530,65289410742128095838478472),(1531,1787996128852484100),(1534,218256615219225),(1535,3557105699),(1536,101167352037399),(1537,32040113316027771239383056),(1538,3914960668636651497293875316981847),(1539,35736879677476),(1540,463906499438387236),(1541,12550750364),(1542,1139529466135158937),(1544,1769944892676685828),(1545,1067479018654507072),(1548,55617007930405251917725829),(1549,100617462030489),(1550,463922444571959369),(1551,436900846807162889),(1552,1459221259950268425),(1553,824251651682672790),(1554,7247896585),(1555,7969880750134926712968),(1558,1787984580960362514),(1559,55529901039652),(1560,815240603264786518),(1561,990902432094724249),(1562,3557007379),(1563,7969822189595405746312),(1564,9335110950025614958756),(1565,10403119255),(1567,119687235224578136406892576),(1569,65288746528717261757423752),(1570,59380137795601),(1571,4362313745),(1572,2474696637212975630661981030400030),(1573,59380406329385),(1575,4685765761137155211288),(1576,9445602263284059660464),(1577,69825901060151),(1578,9408839381174296338594),(1581,32439150026777),(1584,8560118007651766509701),(1585,127558718095469),(1586,1148519072331587753),(1588,828762948092846143),(1590,815240603197677592),(1591,138550613188773),(1592,1153061708312830135),(1595,3579064707203599573000),(1596,463926292795432998),(1598,572013784035156041),(1599,7379508347242648707124),(1601,842274297670394025),(1602,869297544769233062),(1603,15905701968),(1604,140754468823269),(1605,6198678022550444384296),(1607,16980475997),(1608,9335083922380335382668),(1610,4362526767),(1611,139653681873022),(1612,454917443333562373),(1613,65288783480757152201777297),(1615,653654103178505948025053118473),(1617,140754468823213),(1618,129205167038618),(1619,900812295256481924),(1620,40134926188561),(1621,56629546836009),(1622,864790645600100416),(1623,101167217803397),(1625,7121298996997744017558),(1626,15705145516),(1627,56630217924649),(1628,3579064689608527888401),(1629,6789226069122295193670),(1630,869299193969320086),(1631,1787958191875989522),(1632,628931575259332240216985731235),(1634,9371972910221762240575),(1635,571991241227903023),(1637,130307900031163),(1638,99517144998041),(1639,14905428604010761609250),(1640,69827176415279),(1642,10847144907794593128457),(1643,819754649326493750),(1644,7121298991500185804953),(1645,30829600855720030204215300),(1646,828761848581095510),(1647,38387305919409498479796265),(1648,252568181017997329590995107856),(1650,69822948237350),(1651,66498447125092136012382340),(1652,17181941965),(1654,1062975419295572101),(1656,129757741424773),(1657,391847256133115929),(1660,136185797250015031922539012100),(1662,436900846807261201),(1663,30239120105491),(1664,139103926198429),(1665,139654957072510),(1667,38386715529005403644084240),(1668,864791196161343652),(1669,138546988720223),(1671,247725469846380563),(1672,100617462063273),(1674,69825565515829),(1676,1842001386934575125),(1677,1148557006153900185),(1680,106115154485405),(1681,7969682573058819293217),(1683,102266795630628),(1684,1026875694313054231),(1685,12282405017),(1686,869299193969451174),(1687,436884901942714397),(1690,463897153052680200),(1693,729669461565677654),(1694,1139536612960870563),(1695,1135008823070081064),(1696,1134996177076560021),(1697,65288783422201560281809029),(1698,11878801470),(1699,571991241227755547),(1700,10604470301),(1703,12148088997),(1705,65288783422205408773832849),(1706,69825498456095),(1707,12349513768),(1708,7969714099905478328343),(1710,328789163828887577),(1712,94561691181079),(1716,423386749323436063),(1717,1139541013557977260),(1718,1026922973514604573),(1720,8744783623816104738972),(1721,7084364964907732607040),(1722,14646958014196714102818),(1724,35738288857105),(1725,1769948742108233732),(1726,7379400247656378327068),(1727,35737349365777),(1728,3556974611),(1729,1139531663547801700),(1730,55617081717386495296479377),(1732,16322195845417702990692356),(1733,4021714505177285935108),(1736,99517413531796),(1737,55616823408919120069165201),(1738,112713432015001),(1739,10805772439),(1740,1031445275443667077),(1741,56524071293054690513903766),(1742,35736879603729),(1743,463924642386845731),(1745,396364600662204435),(1748,69825498636310),(1749,138550613131413),(1750,990887036516016261),(1751,91817744588901),(1752,138542156292119),(1753,56221692011957276891422772),(1754,29319845722903629657219089),(1756,1135017065783812193),(1757,139100771549212),(1758,391847256401567769),(1759,55529297059881),(1760,130307900006554),(1763,7084369478954062643348),(1766,55529901039657),(1769,1148539963321016431),(1770,4362280977),(1771,140754603188414),(1772,1135007166018084923),(1773,671084725137514518),(1775,58035449928507909146345622),(1778,1148520721666203814),(1779,102266795630643),(1780,1153061709319463095),(1782,125907236135076),(1783,1148518522038853782),(1784,3689528980169965060100),(1785,1004351101254287382),(1786,1004385735937810502),(1787,129758077427876),(1788,30240126771225),(1789,9335110973116701319337),(1790,1058473471150235812),(1791,125905692557461),(1793,486444291670646861),(1795,855785096552423587),(1800,1139536613296283801),(1805,77075773301490041740353689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168426f84d70291 0xc644da80ed8bca 0x81c5ca8de50eb2 0xdc05e87231336) (w 0x20c41bb828f052a 0x31843de40bd810a 0x1d43de412f806e 0x3bc097842f006a)) (q (w 0x2f412d8723172a 0x1d6042883106ee 0x1ef205ec22d0f79 0x1d405e8723043e) (w 0x1d6042883110aa 0x2c82042c3110985 0x19fa05ec63b0752 0x4be4e28c790b06))) (q (q (w 0x222c6d1801d15e2 0x9ae27d84351126 0x223c22784b914f1 0x4d420988250146) (w 0x8b403d8035010a 0x2a3c39880e700ba 0x9bc3e6826b101e 0x10d43cb8377022e)) (q (w 0xf7405140e789f6 0xb946c441359262 0xa064e189c504d7 0x186a073c0e710a5) (w 0x283412281d91446 0x27c433a837706c2 0x10d40d583f30742 0xc9c140428989f6)))) (q (q (q (w 0x4fc06983370c66 0x17414484ed01f6 0xddc1a4826f0022 0xa0627d8c35086a) (w 0x1cc44f8837711e9 0x214c21a84fb0502 0x224c40240e781ce 0x38439d825b1bca)) (q (w 0xff407383770022 0x2143e140e781f6 0xddc0a481eb0146 0x2f62140c8550a16) (w 0xa453c42898a02 0x7ac2b285690292 0x14dc1fc82ff0512 0xa430688428053))) (q (q (w 0xddc302866d18e2 0x91439d85af07be 0x20141ef8de51336 0x18cc1928a7d172a) (w 0xf1a014c85506ee 0x70458f82d9124e 0x29414089b10a02 0xe2449a8b950222)) (q (w 0xa0632783770692 0xb142fd86930e75 0x1d243e1884d10a2 0x21541bb80a50126) (w 0xcd41048281100a 0x1d45ca833701a6 0x201407389348503 0xddc14083250052))))) (q (q (q (q (w 0x350a014c64f00ea 0x2012073c73b099e 0x18c0698893026a 0xfcc0d581470286) (w 0xddc07388fb0742 0x2f40ae889281cf 0x2a3c3e140bd813e 0xa0605e8805026b)) (q (w 0x52433a8c830145 0xa0439d84cf00ba 0x20141bb80e70222 0x2832073c853017a) (w 0xddc49a86750336 0x66c0bb813e8337 0x2c7c1d088fb099e 0x366c39d417786ee))) (q (q (w 0x3ac6c98c190146 0x1e320cdc3771262 0x205c0bbc19b02ee 0x18c2b9419b8012) (w 0x66c28581450286 0x142a0cdc3771262 0x18c33a814702ee 0x133c47d83dd0146)) (q (w 0xddc49a89310336 0x133a0bbc009102e 0x39c40b4135826a 0x123c45340e78012) (w 0x142c58f8d550762 0x2440b885301ce 0x214447287c281cf 0x39e00480e7109a)))) (q (q (q (w 0x39c3ed80f119b9 0x33343c640e786ee 0x138401a419b81ce 0x1cec03d822d1b5a) (w 0x4cc09b87c30586 0x142c423880502ee 0x3ac0cd87db06ee 0x1e34004881710a6)) (q (w 0x8b4425413381ce 0x1cec447807b094e 0x1f0c0bb82c30222 0x66c3ed8c4f100a) (w 0x2440b8853022e 0x39e09980e70f1a 0x2e5469d842f00b1 0xddc1ef899b0e76))) (q (q (w 0x324030413381ce 0x4cc3c68029162a 0x243439d80250fb6 0xf7c5ca88791336) (w 0x39c004881706ee 0x164014878c80c3 0x2440b84cf085e 0x1f6c21e873901ce)) (q (w 0xddc4324025804a 0x39c0128b948053 0x31407640258e76 0x81c039828f056a) (w 0x21545ca8c65034a 0xddc012825b0446 0x96233806101ce 0x1f0c1628c610e75)))))) (q (q (q (q (q (w 0xddc5ca809300c6 0x15b4245406181ce 0x214449a8de9026a 0xddc0ad8749100a) (w 0x94426848f01ce 0x134a076c009102e 0x1e340758d951646 0x1c841bb846301da)) (q (w 0x184012803700d2 0x18401280370a1a 0x118c2668b9481db 0x1a439080e70a1e) (w 0x3b40128061006e 0x30c41bb88e881db 0x3b43ed8911058a 0x39c1bb803700d2))) (q (q (w 0x1cea030c061004a 0x2e540d28a55058a 0x3b6073837710aa 0x1863e1806104c6) (w 0x1d241868d7f0e91 0x2440b8d110fb6 0x98c4028025109a 0xe6c46587f28267)) (q (w 0x4cc09ac3df0732 0x1f0c073826302b6 0x318422e80368267 0x1e3441280290292) (w 0x21401282630266 0x2154030803106ee 0xda2012c7c301ce 0xa3c52a888f0eae)))) (q (q (q (w 0x215440e800f004a 0x1f0c03080e706ee 0x96c07687c2804b 0x26946c94025804a) (w 0x7ac0a340298efe 0x36cc3f2403180c6 0x276c09f4061804a 0x18402e80ef07ba)) (q (w 0x96c12f837711ce 0x18c41c840619846 0x3b616a80e78716 0x2714319862f071d) (w 0x62c2c189c48267 0x1f541fe8133029a 0x4407781450a1a 0x9408b834911ce))) (q (q (w 0x1f4413182450742 0x1d5c0148063126a 0xddc611825b00c2 0x10bc11a80348023) (w 0x4600886528053 0x18c52a82c511cd 0x2e54030c11106ee 0x4401b87b504c6)) (q (w 0x239c1048e1a8267 0x118c209842711fe 0x143403480c5018e 0x4de16287b4818b) (w 0x2e540628b3d11ce 0x4cc034850d0882 0x4408883770e42 0x96c22f40c58fbe))))) (q (q (q (q (w 0x143402f846911ce 0x1ed202fc06306ee 0x31e4122813380c2 0x44486805f0faa) (w 0x4ca02fc7df004a 0x314008805f04c6 0x2844008405f972a 0x17c3f2853f09ee)) (q (w 0xff439c405f804a 0x17c233843d0faa 0x46012801101f6 0x17942858c270b41) (w 0x18c0f58061056a 0x31945ca8de5040e 0x1f9447388f50446 0x239a02fc01106ee))) (q (q (w 0x220a02fc05f04b6 0x1f5439c806189f6 0x941bb8467087a 0x17d4041405f80be) (w 0x148c29381eb08fe 0x36640a48029116e 0x17411a850b01de 0xa6008837700be)) (q (w 0x97c14787590cd1 0x30dc0a481eb0146 0x17e1bb80110a16 0x17e02f822d0f69) (w 0xbec10488ff0b8d 0x104c3348c831982 0x2e543f1852509ca 0x28c12f805f11ce)))) (q (q (q (w 0xddc61b814903d6 0x142c01487df0012 0x87c14f405f8022 0x1743da88e704be) (w 0x7640a1408380be 0x18c04180a30222 0x44285837700be 0x94c36c870480bf)) (q (w 0x114c3098611082a 0x30742a28ab50b5a 0x1f942bd843509f6 0x4ac3ea8b950b6e) (w 0x9bc01f806900c6 0x1f7c01283770692 0x3bc47381f70052 0x15dc0a3402980be))) (q (q (w 0x4428583770062 0x44409b40118052 0x17c07788e70022 0x1d2008c02906ee) (w 0x3a014c02507fa 0x23fa018c237044a 0x2ea02fc4e50826 0x6c2ae4083887a)) (q (w 0x2fd459e401b8a3a 0x1a32062c50d084e 0x1f044ff4133831a 0x4de1b983d30eda) (w 0x2e611780b91921 0x101c204855312fd 0x5366cb8364828f 0x153c2924177880e))))))) (q (q (q (q (q (q (w 0x173c25186630352 0x6362f98d6a8317 0x278a0cdc0f911c5 0x35c40941a5849a) (w 0x77408a892e8353 0x353c1c2411580ca 0xf8c374811503b3 0x45603c89b907f6)) (q (w 0x1394336854f0a4d 0x554101881d140a 0x3dc08a839b0732 0x80c2a78c5483d7) (w 0xa061cd839902aa 0x7ae0f584a9022a 0x7ae0f588c30f95 0xa26272897d0731))) (q (q (w 0x17a214cc5330f95 0x164c2f5862f1426 0x207448482030b2e 0x1c743e384e50826) (w 0x1eea14dc0f70412 0xa7e3db836d112a 0x12a428680030ebe 0x1f0c4dc82990536)) (q (w 0x17a0f5c1eb0f9a 0x8243fb87c70532 0x230a02fc1eb01ee 0x1f3414087cb022a) (w 0x129414f41158952 0x14343af87c3022a 0x17e4dc805f0952 0x4f417882f704d1)))) (q (q (q (w 0x1ef403c87b71326 0x353c21e87c30f8e 0x25b401e41158e56 0x22b42f589770baa) (w 0x8246a781150f96 0x2d5402f843d0f8e 0x45669587b480bf 0x1d7c0dc89a70f31)) (q (w 0x7ae5bc877c827b 0x1fba134c4ff0f85 0x7aa140c36f13ee 0x1d7c14087991372) (w 0xa7e44d877c8537 0x1eec08a8281027a 0x2de414f413d8f6a 0x2cc45db87ba856b))) (q (q (w 0x12a417a84e485ab 0x1e643af82d50a4a 0xa6c09e833d0502 0x1ed43dd81150f96) (w 0x302c56c87b885eb 0x12a427242f78efa 0x17ac2cb82d50826 0x1f3417b8533115a)) (q (w 0x1e40f542d58f76 0xcf4104875f05aa 0x8a43e382030536 0xa043cc813d05ea) (w 0x1eec3da81150f96 0x3c446287c8822b 0x4f61b78d4f068a 0x1d7c3cc82b50f75))))) (q (q (q (q (w 0x7ac104842283d7 0x4f43cc8d2b0ebe 0x4543de87b50f76 0x7ae4cd87c8822b) (w 0x189a114c05f1135 0x19b429086050922 0x13045ec85370a26 0x1aac46f87bd137e)) (q (w 0xc344e486a50f8e 0x222c1d083a50412 0x37406b8b0d07e6 0x211c19b83f90f9a) (w 0x1eec3cc8505038e 0xa0608a87b9064a 0x1f342e4818d13a1 0xc14352429b8752))) (q (q (w 0x18fc0a886bf0386 0xe341f983f101ce 0x2c34445867f03f6 0xcdc06e80df01ae) (w 0x1f1c14d87b9064a 0xa043dc81150f76 0x291c07641518f96 0xfcc1f881c31002)) (q (w 0x37c4d4838d0c7e 0x2c34192833701ae 0x3b41d289c881db 0x222c0e1c20f01db) (w 0xa0619b80d7161a 0x1ee419287bb02a2 0x56c6274151822a 0xa6e08a87bb0f72)))) (q (q (q (w 0x1f3414d80bd0ef9 0x4543dc87bb011a 0xa6e1d288a6817b 0x6ac41283f30efa) (w 0x319405280630292 0x4543dd87b9172a 0x24fc3be42b586ee 0xe945a642d58f76)) (q (w 0x18f431683f10bde 0x1304147829d05fe 0x98c5ca8855014a 0x368c27584350a72) (w 0x56c35780cf019a 0x74104837705aa 0x1f3419284f7066e 0x222c1078985108e))) (q (q (w 0x1ee43af8025017a 0xad2067c1150f76 0x34c06787bd0a1a 0x211c3e68325066e) (w 0x1d7c05e87b9130a 0x4ba067c7bb022a 0x1ef421a8da31be2 0xddc3e3846705de)) (q (w 0x33c00e8799004a 0x2f444584f7066e 0x9408a87b9064a 0x1f2c3cc81510ebe) (w 0x18c6a2828e817b 0x98c43c800b0742 0x1e641bb80bd0f76 0x270c6d1826a819f)))))) (q (q (q (q (q (w 0x33c2bd8c79086a 0xcd400e8209041e 0x9427d8349066e 0x270a0a8c1150f32) (w 0x24a2135cc7904d6 0x1f3436584eb0a8a 0xd9c6f2820901f6 0x1a1c1358263019e)) (q (w 0x18cc19383291932 0xddc05e834902a2 0x4543cc802509f6 0x266c06288e2819f) (w 0xddc05e83df172a 0x243406787bd00d2 0x27646c541518f32 0x30bc36583270652))) (q (q (w 0x35d43d5426b866a 0xfc431580b30762 0x83c14782ff07f2 0x2984305826b0412) (w 0xd240a887cd1b5e 0x1a41bb87bb022a 0x5463cc80cf0f7a 0x110443c8661052d)) (q (w 0x1ef4034815104c6 0x1e641bb87bb019e 0x2c2de80c0819f 0x5461bb846504c6) (w 0x30448d823511c5 0x2f41bb800b00c6 0x30606787c70f32 0x3042e685e70f79)))) (q (q (q (w 0x941bb8de50f9a 0x2f406787c702a2 0x220c3e640c18f32 0xa427d80fb126a) (w 0x941bb85cd0f7a 0x2f406787c702a2 0x260447140298f32 0x30412d80cf0f8e)) (q (w 0x298a014c0290f32 0x44c39c81a7057e 0x237c42e8a81087a 0x306111825b170e) (w 0x298c07d8def0e85 0x10d4490853709da 0x10f421787390b42 0x238c3e187bd114a))) (q (q (w 0xa43e680c111be 0x162067c799017a 0x8d4007405981ea 0x1e643e680c1019e) (w 0x22b2060c029017a 0x1df43e580cf831a 0x1eec3e184ff129a 0x304014875f022a)) (q (w 0x16c417282528183 0x9a43af41138b5a 0x2343e641a78052 0xfc41fc83b1038e) (w 0x2b43ee4235860a 0xfe41938217160e 0xcec0918129164e 0x6e461a89a9066e))))) (q (q (q (q (w 0x242a056c77d01ba 0x6c434183f30d2a 0x37544e48217041e 0x17ac129cd810d96) (w 0x8d405688ad0886 0x1d7c06087c7034e 0x1f2c01483490f76 0x374c3134269822a)) (q (w 0x71c5ec84c10a6e 0x11143134297811a 0x15ec3058bdf0b1e 0xa5c3e6896d08f2) (w 0x8d405688ad0bd6 0x69c05e87990692 0x1f1c3dd82690f7a 0xa43af81150182))) (q (q (w 0x30cc3de40298f96 0x2fcc31684130896 0x2b645685330bd6 0x29f417187ab078d) (w 0x2cdc4ec81870156 0x2fc46e689a7066a 0x84c6df8b3113ce 0xa43dd81150692)) (q (w 0x1a646c08052817b 0x107437586f113f2 0x18ac105848d0896 0xb8c17382790c52) (w 0x176c61040c193b2 0x14c28084471412 0x296c362811f039a 0x1a8c377869707b6)))) (q (q (q (w 0x61c4ec80c10d1a 0x3064d380ab166e 0x113c30a84350f85 0x282426085010bb2) (w 0x1cbc029891915a6 0x32fc08f80d90d2e 0x224c34686910422 0x2cdc0c38b0b1116)) (q (w 0x2cc406089a70156 0x1eec08a8029017a 0x32fc6d187c28183 0x13b43e141a794b6) (w 0x30d434186b70216 0x11240d386c7039a 0x18ac58e8ad3089a 0xb8c13c820b05ce))) (q (q (w 0x61c1a480c1078e 0x2cc459b89a70156 0x42e08a80290f76 0x1f1c08588eb0f79) (w 0xb8c13c8209017a 0xf1c17386290bd6 0x2ac0c383490182 0xa45988b37134e)) (q (w 0x1a0c384410b8f76 0x42c6c08947009e 0xb9c13c8b1d0416 0xd2406083c705c6) (w 0x2ac59b81871662 0xa408a87bb134e 0x182c32885848183 0x145698a090bb2)))))))) (q (q (q (q (q (q (q (w 0x73453e80e300a6 0x296c3628015023e 0x1a8c04786970d62 0x30442b8b670f56) (w 0x61c59880bd0156 0x4540148b37134e 0x13ec5f040538f76 0x18143e1843d0176)) (q (w 0x2ae22180b30c56 0x14044c885ab15a5 0x364055893d1076 0x61c1a48329066e) (w 0xb8c1228b47134e 0x2cdc598805304fa 0x2ae3dd81150052 0x16ac2d1841308a1))) (q (q (w 0x267c006862b0bd6 0x210c12b81c90166 0x1a0c34386d30d4a 0x9bc1a484430156) (w 0x269c0c380bd0f8e 0x2cdc13e82e3168e 0x14c13f82110412 0x45401487bb1662)) (q (w 0x6f44bd877c8157 0x1f2a059c9a70392 0x1a341ed877d1c22 0x1d7c05587bd0166) (w 0x269c0c380bd0f8e 0x14c59b827d05c6 0x45401487bb1662 0x2ce5ae88008157)))) (q (q (q (w 0x2d1c17182110156 0x61c029827d04fe 0xa459889a7166e 0x30ea014c1150f76) (w 0x2e641b1836b06ea 0x2ae3388dd680a7 0x2f601483d50f96 0xa41b982af0f8d)) (q (w 0x15740dd875e8183 0x67c27b853f197a 0x146c2928a370f86 0x42e01482430efa) (w 0x42c3268ccb00a5 0x222c3dc82430732 0x1f7435740538052 0x22342758cd1019a))) (q (q (w 0x139427987c30a7e 0x104c19c80d3003e 0x2cb42cb86330c5e 0x22b425785eb0b22) (w 0x14c0ad85331186 0x1f1c06087991162 0x14e05e87cd0052 0x1932060c5331b05)) (q (w 0x1ee40858115831a 0x2332067c0cf1116 0x14c0678209031a 0x34b2029c0bd0f9a) (w 0x2d436f40cf84c6 0x14e02987ca816b 0x42e1318441026d 0xe841e483930f71))))) (q (q (q (q (w 0x2f402987cd0052 0x66c55d861880a7 0xe841b688bf162e 0x1f341e487b90c76) (w 0x14c3da802907aa 0x2cac100819a817b 0x14c3da8029162e 0x14c3da80bd1276)) (q (w 0x66420440298052 0x434084835680a7 0x1adc18582710d4a 0x18a405a8626817b) (w 0x4de1978d0e816b 0x66600a801d04f5 0x1f0a0cdc2e304a9 0x13ec276419f89f6))) (q (q (w 0x73644487b4834f 0xa43db80d301e2 0x9a629b892084af 0xf410282870ba9) (w 0x10c42f180270176 0xa426f8499196a 0x142c12b84e513a2 0x1ed44348798804f)) (q (w 0xa43db8091166e 0x9c25787bb075e 0x1edc36d850b137a 0x110c21e87c30052) (w 0x15ec30a40278b0e 0x29da01ec58f16d6 0x1445f086150bba 0x1cb401e84191706)))) (q (q (q (w 0x1a34352808f0d2e 0x28243138b31060a 0x13043dd887512e2 0x19342e486710bd6) (w 0x67c01487b70c92 0x9c3e687c3022e 0x16644708626804f 0x10ac56742578bd6)) (q (w 0x1ed2143c0270f8e 0x16841048b55139e 0x9c3e38287031a 0x1f2c013c0290f6e) (w 0xa44e387b6850f 0xa766fc87b4852f 0x26bc3cc8d61132d 0xa1c3af88890f6a))) (q (q (w 0x1ed215ac0290f6e 0xad406980dd0fee 0x26a215ac2870ebe 0x1d7c15a87bb075e) (w 0xad601487b7050e 0x73215fc0030f85 0x1edc3be80d301ee 0xfd439e41cd8052)) (q (w 0x278c1d082450732 0x193c3fb87b519e6 0xa43db87c3020a 0x4140e684ed086a) (w 0x1d7c0cf82b50f86 0x73601487b7050e 0x1eec4d38bfd118d 0x199c2e085090f32)))))) (q (q (q (q (q (w 0x278c1d082e3048a 0xa43db810519e6 0x1ed407b87f6856b 0x1e643888bbc85ab) (w 0x1cf42e082b50c0a 0x91421a85370326 0x33cc4f184ed09d6 0x414221843d0f9a)) (q (w 0xe2401487b70f86 0xa1c3af819f05aa 0xa743db41cd839a 0x1f2a14ec77d0052) (w 0xa745ab85a1031a 0x2124143875f039a 0xa764e387c2839b 0x1f2c4b387bb0746))) (q (q (w 0x1ee419582870ebe 0xad601487b7039a 0x1f341dc82970f85 0x7343dc832b056a) (w 0xa43db82870ebe 0x1f344b387ba839b 0x1edc08289e112c6 0x1d7c14bc7c30052)) (q (w 0xb9468342b5850e 0x2e2c1ac85450a8e 0xebc6bc848109d6 0x129425787bb0c06) (w 0xa43db875f020a 0x126c6ed84e485ab 0x1eec3018511038e 0xb543e689670b92)))) (q (q (q (w 0x67c22187c3020a 0x1d7c0e686490c9a 0x73601487b7050e 0xa1e66a86d50d19) (w 0xb561bc826f1aad 0x14f2177c2df0989 0x1b2418f42f58366 0xc4627b87c285ef)) (q (w 0x19b218fc8b5027d 0x2d843e143458946 0xda601487b70646 0x17c1d082990511) (w 0x17e3da80f71136 0x109c67384b102b1 0x14cc32684e50936 0x17c3da80f70f96))) (q (q (w 0x9c3de850d068e 0xa404b87b680bf 0x1edc220874082b3 0x1ef455d863b0052) (w 0xe8c1848799056a 0x18ec0ac80290f6e 0x566292808d0f9a 0x1ed407b853300bd)) (q (w 0x1d7c299829680bf 0x34bc3be89b300be 0x1f2c01487b702b2 0x32541d688a680bf) (w 0x8ca0acc8db188e 0x17c3dc88c3031a 0x232c1a242338c8e 0x1e6468482091812))))) (q (q (q (q (w 0x8cc1f685250cde 0xe84326852f196a 0x1df40ac87b5123e 0xa43db87c7115a) (w 0x1f0a144c05f0f72 0x21cc2ae84c71806 0x25843af85050ac6 0x704271851b0512)) (q (w 0x14bc65a85d70a4a 0x1df40ac87b50c9a 0xa43db87c7115a 0x21cc48187c28513) (w 0x1e644b0875f0a0a 0x175c14483f70612 0x14bc0e08cb509c6 0x1ed4326851b0a4a))) (q (q (w 0x1f1c456877d02b2 0x55a144c0290f6e 0x37040d08d4f1136 0x25c428542979996) (w 0x104c3af84f1181a 0x1f0c2c789c70212 0x9144b2857b01ca 0x332c1d08a7114de)) (q (w 0x5643be83230bd6 0x1ee414482970f6a 0xa43db87c700be 0x2b408f875e852f) (w 0x8a43da89cb13ce 0x1ee41cc83a107ee 0xa43db87c700be 0x1e6418482890bca)))) (q (q (q (w 0x1ee423d8d71052e 0x1d7a056c28900be 0x7040dc84a911a2 0x85400c827e8453) (w 0x1a9c397803d0836 0x17244b886a50d22 0xfdc1d783ad0f9a 0x7342f583090c52)) (q (w 0x180c24082330c86 0x1f1c2718289015a 0x4a210ac0290f6e 0x9fe20d801f0032) (w 0x9fc5b5801b1699 0x1414352869d0d4e 0xeb43e685c912e2 0x190c0e685eb075e))) (q (q (w 0x2b430184810466 0x1edc3e384e30512 0x18cc14e427f8052 0x14aa14bc0290f6e) (w 0x34c3e4812103ee 0x8240108955068e 0x35e414b85910b1e 0x1e644b0875f04fe)) (q (w 0x1f1c11484e3042a 0x12042f580290f6e 0x7343de86030936 0x8cc1448643015a) (w 0x30cc0ec89b88043 0xa4010877d053e 0x1ef4301849b07da 0xa2432180ad039a))))))) (q (q (q (q (q (q (w 0x8d412940218466 0x1f0c3af84ff06d2 0x1ed40ac877d1866 0x73424d87bd0042) (w 0x17ac32180ad0c06 0xa43db87c70512 0x3043be40218466 0xc442e440ad8b0e)) (q (w 0x175c28d81cc8183 0x237c3b581670f7a 0x824038801b02a6 0xcd4439869d0d7e) (w 0x38418687990d4a 0xcdc1fc89a7186a 0x1f342e481c10182 0x17c1d783ad0756))) (q (q (w 0x2b401487b70646 0xa43db80910466 0x3c45aa834680bf 0x2a22056c05f0f6a) (w 0x26ac3de842516aa 0x149429781c7196a 0x1d7c02f87b50a36 0x860108115015a)) (q (w 0x4046a385430329 0x2b61f7809080bf 0x21f2060cc9f04f9 0x45643b82510756) (w 0x1f2a090c5dd16ed 0x6bc36f40218042 0xc2364153837e 0x1edc01087bb0f86)))) (q (q (q (w 0x62a0e6c7cb0052 0x32d401087bb0ce2 0x94436f418b8a5e 0x18145378a190c56) (w 0x14dc33386630742 0x26ac2ad81bf035e 0xa43db80210982 0x9c28d85250316)) (q (w 0x1df444480dd0ebe 0x843dd898b0ce2 0x7343e680290f6e 0x9e3e587bd033e) (w 0x28aa0c5c1050349 0x30dc0a287c101f6 0x824458837f00d2 0x3743af83350a1a))) (q (q (w 0x1edc191888901a6 0x262c3be80270052 0x1eec0e687cd0f96 0x6344a5419f8042) (w 0x1f2c0cf8425066a 0x9c01487b70646 0xf5c2a7866a804f 0x67417b418d813a)) (q (w 0x11cc335854f0126 0x153c331419d831a 0x33a465a85e30116 0x843dd83d912ae) (w 0x67c0ce85ce833f 0x22c6748cb50bc6 0x67601087bb12ae 0xdec07880651405))))) (q (q (q (q (w 0x1ed40ce87ca80cb 0x19c43e54027804e 0x9e01087bb004e 0x843dd846d0f95) (w 0x1edc01387cd057e 0x6ec4d540218052 0x6cc1e0805e804f 0x17e130822a8053)) (q (w 0x153a0cec9590cf1 0x67e331866507b2 0x2f6428e82ef0a95 0x6ec1918873004e) (w 0x29743ed41cd8e32 0x36a41318c0083b3 0x7643e742159106 0x2c2452e87ce83b3))) (q (q (w 0x182c33b42298fb6 0x8ce252876e8457 0x943d442358ef2 0x1fa4001881684a3) (w 0x50c653814484a7 0x7560ea89ac84ff 0x1a92144c52d15f1 0x15820dac1b50392)) (q (w 0x14ec5e341c98a26 0x7260e48562852f 0xa6631a85171839 0x2054203819702ad) (w 0xc5c1b983c90486 0x65c24b87cc832f 0x1f8451381db0c3a 0xdcc1e48363048a)))) (q (q (q (w 0xa7e0448768853b 0xa7c1af80890edd 0x20c214fc3ed18fe 0x4b414f8779004e) (w 0x17cc56d851b11a6 0xd8c14e81971732 0x289c2d283cb102a 0x1f8400482e90792)) (q (w 0x203a096c1db06e6 0x27cc3f2812d18b6 0x241b987e10ef2 0x65e1b987e113be) (w 0x1e3214ecc5b1ad9 0x261a14fc60b16fa 0xa7c06742b58742 0x76c3cb863b056a))) (q (q (w 0x1e320edc3730fc2 0xad63c080238046 0x328c05041db83b6 0x19c4050c0210c92) (w 0x76e0ed8797057f 0x102c20883d90f81 0x76e0ed879485d3 0x1f641eb83150811)) (q (w 0x1a32174c37f05d2 0x1a8438242ef8dea 0x1e944098c1085ef 0x1e4c01043118782) (w 0xd166768020862b 0xd7e6688a690d49 0xb1a1b4c4ff0fb5 0xc2c5ec865d030e)))))) (q (q (q (q (q (w 0x1634557862119be 0x17b4260804f08ae 0xf1427442c78bde 0x2df414b865d0c62) (w 0x15046b4438b8a7e 0xe4660988b6871f 0x821c9c22f0041 0x127c49543b19006)) (q (w 0x89e1138020878b 0x65215ec2450579 0xf045b78d470cfa 0x308422741958a86) (w 0xb464843c188aa 0x32aa016c23b0b42 0x1ab42c08ab31722 0x131c25f853f0a86))) (q (q (w 0x2e7a1e9c60b0982 0x22742d686fd071e 0x195c125862f0c6e 0xa5c1e98a010cba) (w 0x182c26084c7097e 0x4600887ce87bb 0x14343bc84610f2d 0x146417b43f58952)) (q (w 0x158c05380130912 0x4a40b481650aba 0xb7407341658376 0x19220b4c3b514de) (w 0x19bc32442dd9a02 0xed6562876e85ef 0xfde3248c8911ed 0x23221fec1890041)))) (q (q (q (w 0x107601085251052 0x82210c2b30041 0x10743bb44239226 0x192442086468863) (w 0x230c3ad8b1f0742 0x10c432783ed0cde 0xea41da44458eee 0xed621884450eca)) (q (w 0xa6a222c5ff0041 0x17dc010429b856e 0x112e3b68408888f 0xed43bc80790eb5) (w 0x1d744f6843080f3 0x15d203cc079027a 0xfe41f98301074e 0x113621881c10eba))) (q (q (w 0x157c28e851f0e09 0x188c303866d0a6e 0x160c0fc85af0c0a 0x1a443b9867f0312) (w 0xed43bc830d114e 0x8413784310382 0xe9c07080d91116 0xfcc19b83a105b2)) (q (w 0x10c40e0844d07f2 0x1e603c8761064a 0x8206cc5eb1411 0x11363ad8189943e) (w 0xc14346407980f2 0x123c4c284519066 0x8451d89c088a7 0x1e43b283df08b3))))) (q (q (q (q (w 0xaba03cc3b50ef2 0x1b7c3eb42af86e6 0x196c32c80a50c12 0x2bfc15783a10eda) (w 0x18ec218826f1602 0x1d941b987e10ef2 0xabe03c8767025a 0xb2c47b82a714c9)) (q (w 0x17ec18b8af9117a 0xabc3b98021045e 0x248a117c0790ece 0x10c43b787890a36) (w 0x1d9c1fb86710ef2 0x28e444542af80f2 0xabe3b482af045e 0x2c5c1b6891318d9))) (q (q (w 0x1d9c157876108bb 0x1162157c02100f2 0x1d9c15787650792 0x28e45ed42af80f2) (w 0x11743b085870eba 0x116611780790ece 0x222c3b283c904cd 0x161c51c84590bd6)) (q (w 0x1e43b3845d0ec2 0x1e9c5444079845e 0x8be2128af911ee 0xabc11780790ee5) (w 0xed43b340798042 0x1e411a8762845f 0xc3a133c4310c9e 0x24a43138629098e)))) (q (q (q (w 0x10dc37c86f50dc6 0x182c5ef8877052e 0x99c3bc42af8af6 0x67c3bc44598ce2) (w 0x191c2f1843104ce 0x67e22c8ce908fe 0x1dda133c1371745 0x2d643b94459833e)) (q (w 0xd2422c838512d2 0x227c3b3445984de 0xee45af80210ef2 0x7c222ec323131e) (w 0x102c20482dd126e 0x8d421886711912 0xd2413783830ece 0xc8c4c783a10862))) (q (q (w 0x25a43b9845d0eca 0x1d6a0f8c4590ec2 0x7c40108bcb13da 0x25a43b9845d0eca) (w 0x7c621884590ec2 0x8d60cc81370d5d 0x2e820f8c1f10eed 0x226216ecd5d163a)) (q (w 0x7c412689691a52 0x40418182ee88b3 0x22642c182dd086e 0x12ac67f88ab0b66) (w 0x224401042dd849a 0xcb4006820905df 0x116413782dd0886 0x41444c42dd83e2))))))))) (q (q (q (q (q (q (q (q (w 0x7c60f882dd049a 0x1f640eb86fb0319 0x19c41bd840b0812 0xd1c09d8468831b) (w 0x82401f84b90682 0x301c13e862b1056 0x206c01c830915a6 0x25a40f8826f031a)) (q (w 0xe8412685b30866 0xbc399403990fe 0xd041a183990406 0x2dcc40d880906f6) (w 0xd2401c8861198a 0x21fc1d0896903e2 0x218436d884c8073 0x1bb434a413b92d2))) (q (q (w 0x2bc24380c10be2 0x2ef413e86290c56 0x77c1ed879085bb 0xb64185840d0d1a) (w 0xb74196c3a105fe 0x63c0f881170ce2 0x93445585811132 0x25a401c87df10fe)) (q (w 0xc2416e40398276 0x7c408b80391036 0x22ac2c0824d12d2 0x191a01cc96910be) (w 0xd243f18a1b0452 0xb4007413b8072 0x2a5a016c2ff0042 0x9e4315820907ba)))) (q (q (q (w 0x286c1bd8887005a 0x60c533402d831a 0x4ec1bd8887005a 0x21fc1d0824d03e2) (w 0x35cc09c402d8072 0x1f4c07881388277 0xb601c81f1005a 0xcd416e82d90179)) (q (w 0x6643418889026e 0x45c0168889026e 0x93443f896903e2 0x22ac2c085830c66) (w 0xe60018850805b 0x131c37c86990181 0x2f65de862b086e 0x13040068c630c4d))) (q (q (w 0x1a4437c84370886 0x9bc05e82d90616 0x60e44085608273 0x1340c186f7086d) (w 0x2db2057ca43015e 0x43421b80010892 0x1aec36886f90306 0x1aa404786910e36)) (q (w 0x8720ccc24d015e 0x6d413c8b1d0d9a 0xebc126819907de 0x4dc34341998756) (w 0x2b458e89cd066e 0x4340668888815b 0x2b405786a90d76 0xeac1d7818f049a))))) (q (q (q (q (w 0x25a40f881170332 0x93444c818f0b66 0xb445585830c66 0x307c34640ad90fe) (w 0x2be58e827d0d0e 0x2b408384e70612 0x63c2c1802d0756 0x226445585b310fe)) (q (w 0x45c05e402d849a 0xb427b824d03e2 0xeb41d58691060e 0x140427b84370df2) (w 0x21fc12685b3005a 0x2f61bd8974815b 0x1f6c48082090271 0x2b44268817017a))) (q (q (w 0x33443f818f12d2 0x10dc37c86bd021a 0x7c408b85010b66 0xb427b88ab0c66) (w 0x82016c24d1132 0x84413340ad9bda 0x2f619183351112 0x191a09cc30b0b85)) (q (w 0x205c1468199895e 0x139c50041b590a2 0x219c3f18a29034a 0x101c257850906f6) (w 0x21fc1d0824d081a 0x25a418481b505fe 0x8760f8802d03da 0x207c40d85fb1191)))) (q (q (q (w 0xb41848021043a 0x1c34264426792d2 0x4e431584490182 0x45c12682670b66) (w 0x4ea060c02d03e2 0x8743e9881b12a6 0x63c083868d197e 0x9ec43f81f11132)) (q (w 0x6d401083030616 0x934060827d0612 0xf12016c02d12d2 0x82406985a10bea) (w 0x30621283351112 0xc8c05e820b0669 0x41e1d18944817b 0x1e3209cc78b0819))) (q (q (w 0x207a09dc75b020a 0x12ca0f8c8d50a12 0x4e210ec867095e 0x8740f8866b0a9a) (w 0x4e601083a103da 0x41c40f81f10115 0x2d7c01686050272 0x934195898f19ca)) (q (w 0x8766d887768273 0x11fa133caa50ecd 0x255c674827b888e 0xd5c67281f1043a) (w 0x11b443341f18656 0x4e413381f1051b 0x9341ab8ce516be 0x13040e441398656)))))) (q (q (q (q (q (w 0x12ac43987530ed6 0x2e3c0dd824d0c0e 0xb43bc85050376 0x9341ab8ce5153e) (w 0x4e4195898f076e 0x1814338866483e3 0xcac4c783a1005a 0x9341ab821d03e2)) (q (w 0xd5c5af82670656 0x1d4a0f8c32b049a 0x15845ec8623163a 0x11210ec24d0956) (w 0x146c3ca8a1d1b5a 0x9bc31180210ab6 0x6ac08e827d05fe 0x1414016824d0692))) (q (q (w 0x19c44284045903e 0xd5c0828b5f102e 0x4ea133c24d0656 0x14dc10e80451186) (w 0x181428282670cd6 0xd5c54f8b5f005a 0x4e4195898f0742 0x1dda022c1f1049a)) (q (w 0x1143ad87671316 0xd5a022cb5f03e2 0x1143bc832b131a 0x2ab2022c24d19ca) (w 0x1d343f2413b8c7e 0x3394195898f020e 0x14340604107849a 0x13dc02388310183)))) (q (q (q (w 0x84c01080bd10c2 0xcac67281071116 0x11408b824d0272 0x19ac29b80ae820f) (w 0x181444f8671065a 0x9344c783a1005a 0x206c1c88af8815f 0x30441740af815e)) (q (w 0x13dc02380af10be 0x8419b80bd026e 0x222c104820b0426 0x263c1db8a9f16be) (w 0x11408b824d0656 0x299a023c139020e 0x841bd8af512a6 0x2be5af87e3103e))) (q (q (w 0x139c31a813b0ab5 0x193428d881709ee 0x206c1ae857b156e 0x1f4c07886070fee) (w 0xedc54f8b5f005a 0x4e41958357131e 0x2b32060c045049a 0x84060818d0ce2)) (q (w 0x263c1d08047015e 0x41c02281390656 0x1e141e18020808b 0x1d82057c81f008f) (w 0xf142d040c186d2 0x8e407884250566 0x4e6305802c820f 0x1fc209dc2c90041))))) (q (q (q (q (w 0x64c0c8418d89ee 0xb941738a6e8323 0xa44034803683e3 0x19c4174421d851e) (w 0x6760ce82b08473 0x2ab2133c2ab1339 0x15742b185d70a86 0xa464ae851b158e)) (q (w 0xaae3f589490fe1 0x1e040c686850522 0x12bc11c80090ff6 0xb4c0ce81df0356) (w 0x7a63ec81e904ce 0xbf4133c2a10041 0x2fb431382610c0a 0x19342f588270982))) (q (q (w 0xa462eb847e84c3 0x14bc2b18195155a 0xb4c34282610a36 0x656001878d0006) (w 0x1c9c6128be10c29 0x48431386fd0ed6 0x19342f588530c4e 0x26ac0e481910a36)) (q (w 0x20c443984c117b2 0xc8c16981950f2e 0x77c0d584af0472 0x1f640ce83ff080a) (w 0x674257886f03d2 0x9641568206832b 0x5361ff814c833b 0x1f040eb8907027d)))) (q (q (q (w 0x1b0209fc37f051e 0xc6c01041d78792 0x81e18c802083d3 0x8211cc23b0041) (w 0x8940104237846e 0x87e10f8020844b 0x82116c22d0041 0xb2c010423b85a2)) (q (w 0x9862fe802084b3 0x8203ec07d0041 0xc5c01042a1859a 0xa961528020855b) (w 0x8203dc07b0041 0xa9c01042b18bea 0xaa61548020854f 0x82159c3130041))) (q (q (w 0x1dc01042bb8576 0xb2625b802080ef 0x82165c9170041 0x27ec01042cd929e) (w 0xb4e51d802085a3 0x8216ec7750041 0x2a3c01042e5948a 0xbf63c5802085d3)) (q (w 0x82183ca8b0041 0x1e9c01043139736 0xc6641c8020862f 0x8218dc7010041) (w 0x292c01042b98572 0xda65278020865b 0x821c8c83d0041 0xb0c01043a393d2))))))) (q (q (q (q (q (q (w 0xeae4c180208587 0x821dbcd3d0041 0x30e4010407380e6 0xfbe56080208787) (w 0x82202cca50041 0x37f401044598ade 0x117e6fd802088bb 0x82230ca170041)) (q (w 0x371c01044678c02 0x11ce524802088d3 0x8223cca530041 0x304c01042c5858a) (w 0x1206528802088f7 0x82244c8450041 0x26401044959b5a 0x125e41f80208133))) (q (q (w 0x8224cc8af0041 0x1b94010449b8b8a 0x12866ff8020893f 0x82252c5cb0041) (w 0x223c010435586aa 0x12c64278020894f 0x82259c8dd0041 0x202c01044b79146)) (q (w 0x130e47280208973 0x82262ccf10041 0x254401043218642 0x346068802089bf) (w 0x82167c2cf0041 0x2f5c01044018802 0x138e6c8802089c3 0x82144c2890041)))) (q (q (q (w 0x21401044e99922 0x2e605c8020810b 0x82018c0310041 0x41c01044f190da) (w 0x8666c8020820f 0x143e25984b1001d 0xbb617982ed0275 0xd1c179c237001d)) (q (w 0x3c463645118596 0x145e07b85108a27 0x144426ec4dd08f1 0xbce21182f28a33) (w 0x1eca29cc2a70bd1 0x14f641087790012 0x11fa291c52308fd 0x894398454185a6))) (q (q (w 0x89658b8b2b01f2 0x151e07f80d50245 0xe141a184230f91 0x2b611380ac8a97) (w 0x2bdc29d8cd10dcd 0x15463e282dc8a9f 0x7fe0ff82df0cfd 0x17bc41184170ed5)) (q (w 0x256c18582750bda 0xf7414b824b0c56 0x1022125c60b14c2 0xc543ec83d10566) (w 0x10b44bb427586ea 0xc0469a4297805a 0x2154103828e87a3 0x81e1318377172a))))) (q (q (q (q (w 0x105e5508aa70395 0xb72011c0230f2d 0x8c3c042dd83da 0x176420d803c8047) (w 0x1c7430a879108e2 0x13c02187870992 0x1b543968707168a 0x231c04786a30d4e)) (q (w 0x1d6c5db8b5d119e 0x1e041d483a706e2 0x269c04b83f11616 0x3c4288408f8612) (w 0xb2e1658734812f 0x1e140be808f0f05 0xe141528806811f 0xb2c19e80f10f92))) (q (q (w 0x5f4137808f0966 0x138c24d87c8811f 0x1e0c4f0878c8597 0xdbc3ad87810596) (w 0x5f4047877b06fa 0xea41c6408f8f0a 0x126c3c1433d8c76 0x3b21b8c77f0462)) (q (w 0x3b63ad8d81161a 0x26cc3c88781040e 0x9740fb843d0b82 0x3b21c2c88b0412) (w 0x1e444d987810e8e 0x222c10483850996 0xdc43cb849b0f06 0x7dc3c2808f0efe)))) (q (q (q (w 0x9942398b6881db 0x1e4418d89b30f02 0xdc644582091b7e 0x1e0c1c2cdbb0f29) (w 0x23c3bf83710753 0x3b6076877b0f0a 0x2cdc4d38a090b69 0x1cd426285eb0612)) (q (w 0x1e1c076826f14e6 0x1dfc1378a730996 0x3b63c28209011e 0x3ec3aa83670f01) (w 0x9142838997164a 0x32fc17188c686e3 0xdc406b8b37134e 0x45c027838704fa))) (q (q (w 0x132c3c3821101da 0x1dfc1378a730612 0x3b63c28209011e 0x119422e83ab16d1) (w 0x360458681c286e3 0x8c43cb8207089a 0x8243ca83850f06 0x1dfc1b887910ef6)) (q (w 0x1dec1048785011e 0x26cc3c140ed81da 0x1e14047877f070a 0x3a076c0ed0f02) (w 0x222c1d441c3898a 0x23e047877f01da 0x124a076c5c913a1 0xac45b44207865a)))))) (q (q (q (q (q (w 0x2441d0820704c2 0x1fdc3bf89b30f06 0x96c23942078f0a 0x10ac217800f16d2) (w 0x12043ca43718726 0x81e103878106e2 0xdc6260850108ad 0xe84262832d001d)) (q (w 0x1e143ca8a1b166e 0x22241268234870b 0x81c1c2877a846b 0x2c2c58680b2870b) (w 0x2ce44582110416 0x69e3c38d7d034d 0x14342d082b10789 0x3343c681a7084a))) (q (q (w 0x844059875b0d5e 0x224c44582090416 0x1dec04783850f06 0x1dfa0d3c785040e) (w 0x12820d3c1a70fee 0xc5c250420796ae 0x19bc20e41a7834e 0x34c44983a8870b)) (q (w 0x1e144d98a568753 0x31400743ab8f2a 0x122c61b81f3058a 0x946be850d00d2) (w 0x3604219875b06ee 0x83c36a86870226 0x222c229877b003a 0x15ec3c18dbf1126)))) (q (q (q (w 0xea40d38791011e 0x1e143bf83ab0f02 0xe12047c7951b76 0x1e5404780a1011a) (w 0x11ca046c4dd0a22 0x1e52047c4df0506 0x254032408d811a 0x26740f4825880cb)) (q (w 0xda439a40a1854a 0x286c4918173098a 0xa9c18c41138f2a 0x44c0f489ef0e6a) (w 0x286c4918173098a 0x95a089c795011a 0x17420d3c413157a 0xad20f9c50b06fe))) (q (q (w 0x18b20bec17d06da 0x29ba12bc2a30dbe 0x7c431482d705b2 0x1e5c05587948507) (w 0x51a055c08d056a 0xd8c156825f026a 0x2ac5138373025a 0x2ae04681db0f06)) (q (w 0x2ac1e783c90045 0x8e04681db0f06 0x29c42a980fb03e5 0xe841e783cd07fe) (w 0x8c50a877a8157 0x1e1a09ac1130f22 0x13cc28680a51272 0xfb427285bb0f1a))))) (q (q (q (q (w 0x30120a3c117011a 0x16ec3c681e909ee 0x2341ba81470a36 0x1e3427b846a828f) (w 0x104c5f985eb191e 0x2c0431d877b028e 0x346c3cb8aff095e 0xc9419c80d304ea)) (q (w 0x4d43c084970f06 0x29cc3c8808d0f2a 0x18ec14f81130046 0x9d43c18797095e) (w 0x4d43c084971a36 0x1a1a09ac08d0f2a 0x2c04120868d0662 0x14fc6688745064a))) (q (q (w 0x4d43ad879514ae 0x8c3bd8a73111a 0xe2a0a3c1130f22 0x17bc163810317de) (w 0x51c31c89951b52 0x14141258a73111a 0x44c3c881350eb6 0x8e3c680230ef6)) (q (w 0x1e5a081c46d0119 0x1e5408182bf0046 0x5f40464023811a 0x232011c0230efe) (w 0x1e540118797057e 0x2366df80a88047 0x40e4288dbd1019 0x149468141138eee)))) (q (q (q (w 0x51e28b8022826b 0x1de44f987b316f2 0x14a4270417d812e 0x3461bd80d083b7) (w 0x1cc20f3c1e70045 0x7ce1a08423046e 0x12cc1fd832d0e61 0x7ce43381f311fa)) (q (w 0x4142a381b70695 0x14140dd8853171e 0x1de44f987b308da 0x7cc407886701a2) (w 0x208411287fb1042 0x1442068c17d028e 0x6de4d1817d81a6 0x8a0f9c2890045))) (q (q (w 0x12bc1fb40f781ee 0x181429c800e844b 0x286c26284bf0c56 0xbfc1b4800e846f) (w 0x89419084c5046e 0x1642112c8671436 0x8de1098bd31252 0xb9c26484bd0c55)) (q (w 0x367418489a71086 0x89441089ed166e 0x1c2c237823710c2 0x89606887e507b6) (w 0x219c4f681db192d 0x219c2eb832083b7 0x18fc1708220846f 0xc0c4078629029e)))))))) (q (q (q (q (q (q (w 0x6bc3bc868d092e 0x1f940b8801b0376 0x146c4ee869f01a2 0x17c41fb8923095e) (w 0x1bfc43385870e4a 0x3443f283db046e 0xb4c407401b844a 0x76c1d088431616)) (q (w 0x6c4108b37134e 0x6e06887e507b6 0x232424b866f1141 0xcec2f580dd0ef2) (w 0x2184109808d0d96 0x1f943fd88670036 0x13d44bc401b81a2 0x536201814c83b7))) (q (q (w 0x219a112c94307f1 0x6e00d802313a6 0x5240a1806310c5 0x149c01141438b4e) (w 0x4d609a8866846f 0x6c3d981970ff5 0x19bc47e41979416 0x174a09ac13504eb)) (q (w 0xa744ef429f8742 0x4d41f6812d0a7a 0x65c00d87b30ff6 0x6e43380d10fca) (w 0x1abc1d080cd14e1 0x8608b815b0042 0x9541b8858d0505 0x91409f821d007e)))) (q (q (q (w 0x9bc5388a6f01f6 0x83c104837f0b0e 0x88209ac323066a 0x1bfc313863d0bbe) (w 0x21cc407815f1252 0x6ac0ca89ab0392 0x1b4c09a83a1060e 0x130461a8c2d0d06)) (q (w 0x8c15688310a02 0xcd410b820f0042 0x6c1918867066e 0xa3a09ac0d10fca) (w 0xfd4034814503fa 0x85c1078021026a 0xcdc06983350412 0x3443f28323055a))) (q (q (w 0x219c13a837f0036 0x4d65d3868c8043 0x22f413680b913dd 0xab4491823b04b2) (w 0x286c1c9849906fe 0x219c1a484c307fa 0x8600d802110c2 0x149209fc063063d)) (q (w 0xa145c341958042 0x26cc069880f10ba 0x36643988223066e 0x3443f283230a16) (w 0x8432288d50036 0x88c6fb4197832a 0x842858d990e62 0x6562fc8197032a))))) (q (q (q (q (w 0x11b4410815913bd 0x218400d80d10fca 0x7f61618022832f 0x219c0ca8021032d) (w 0x6fc54f868c8043 0xb3c4d5880f035e 0xcd41ed8209051a 0x6c06887e50646)) (q (w 0x146c19084990046 0x1ecc50788211246 0x70a0cac8670042 0x6544188425076e) (w 0x1f920cac8671436 0x218400d80d1142a 0x8601087b3032a 0x843bc80dd13bd))) (q (q (w 0x8643380d10fca 0x6560e28c250251 0x1520cbc4ad0249 0x73434a8183098e) (w 0x83c61686830e32 0x1d2c07e8bb302de 0x14140dd8129002e 0xcda00bc3230672)) (q (w 0x3443f283230042 0x111413d401b8036 0x34607a84668043 0x13940ea803305d9) (w 0x3c07a807b092a 0xce29382c30762 0x8a0e1cdf90045 0xab420840eb81d6)))) (q (q (q (w 0x88e54d839e839b 0x8a13acc8b0f45 0x19f45ec41e183c2 0xd74323427b8322) (w 0x19603285ba850b 0x377a146c22d08c1 0x10a41a242a38e7e 0xad62c18d9e854f)) (q (w 0x26207cc0f90e75 0x229204cc26712fe 0xc8c05842bf822e 0x1fd4001884c859f) (w 0x196286806485db 0x17a218cc0030ff1 0xac426242f185e2 0xc8618b84ca863f))) (q (q (w 0x8a1a2cd210045 0x5fc011417982f2 0xda62e486728697 0x21321c2c1890045) (w 0xdcc3f0801b042a 0x85641587730a0e 0xbb2040c0810289 0x159c33341458012)) (q (w 0xcc00784950ad6 0x165a019c5270586 0x17a21cfc483090e 0x290419a43a98552) (w 0x99c49943ab8676 0x964015807e8763 0x862015c2a105ca 0x126c2bd897701ca)))))) (q (q (q (w 0x16ba072c26f03ee 0x14c1b242e58b06 0x342029c36d1276 0xaa41cb8b3b0572) (w 0xb22068c2c314ce 0xb0c6a0816b05a2 0x125400742b98046 0xe5e2e4801a85a3)) (q (w 0x55a1e2c52f09c1 0xe84015839d0126 0x111c1fc83f305fe 0x232401181c10552) (w 0xf1423f84470c9a 0x1414079402b8312 0x26cc3b1409381ba 0x24c0abc76500f2))) (q (w 0xac0c4802301da 0x243c4a643f5888e 0x6c1da83f798b6 0xac0c4802307ea) (w 0x76b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,69825498636343),(3,222653386473476),(4,106115154387097),(5,6899911046515465175184),(6,128106527785063),(7,1327236),(8,6641589058989466239028),(9,1207009231430066185),(11,2555833703266526626448521251987476),(13,2080894),(16,2072813),(17,1277980),(18,100616656592982),(19,436899746289000473),(20,572010482681241625),(21,16980074561),(22,60480052191273),(24,1482917),(25,1148522371134759008),(27,128108407095399),(28,138546988720183),(29,139654017171559),(30,110621361574204083337199662),(32,22542404427781),(34,56628808704041),(35,139101106339868),(41,1153027620231110837),(43,127556637737062),(44,8449491584205209084037),(47,574464933872088024874136838246),(48,6789226047682825085001),(50,7416460412976784154726),(53,3800425643785031442457),(54,7379517376985113370756),(57,6789163018732545753224),(58,7379521881134630494280),(59,10537279629),(60,139100503080984),(61,10537246853),(62,13758603405),(64,534845713204356845768913887270),(65,130855306838118),(66,6789226074075533967496),(68,4685909879074010144793),(69,17181941856),(70,837725059585220637),(71,9335110948925633495203),(72,35738289102901),(73,436884901539848217),(75,1482905),(76,5192774760820868119049160266809440),(77,130857454321766),(79,69823350923296),(80,1062955627482218659),(81,11678236816),(84,837725059920863261),(85,5213203248255997425521056786341941),(86,15369535651),(87,12885426204),(88,571989591960494130),(89,292766414929207321),(90,4058770120163316793374),(91,436871705521168396),(92,76473007528170154076979345),(93,130855172620390),(94,3173087707797358166040),(96,98966247776308),(97,544758906991466359780726218900),(98,60755828175034758819020933),(103,869299193969451110),(104,5111682259700339756128783385632904),(108,130298638049328),(114,56523517800626947413671954),(115,34088820228122),(117,10268876828),(118,140204713017440),(121,3579064702804546494484),(123,12147925020),(124,99516675170390),(129,1135009364839948313),(131,1031443075414007961),(133,7416460417374965014630),(134,84023517550922875531362322),(135,8052334516090524899441611322310664),(137,1135009370879803447),(138,56629211357231),(144,7449960498),(150,1139516821147672745),(151,255041944922769754453662908420),(153,14610393295969589772304),(154,14610258191279639085072),(155,30239120072723),(156,69825901027369),(157,96768433094796),(158,12282405033),(159,3732381839167863971423395856703541),(161,534845714311278601930317922400),(162,68915892922438773033959521),(163,1482780),(166,1157531219388539032),(168,8449451059505949515878),(169,29318812529597865502449693),(171,9334890254394970251288),(172,454899300183744541),(176,2804229396312455528452),(177,46857153055948558150017808277369405452),(178,32040113302517518958796820),(180,265742618141777946),(181,138554170384412),(183,3579064697305511960596),(184,436899747295633425),(185,15705284636),(186,69822679736361),(187,7121298997548439437464),(188,990879889287708700),(190,1482773),(192,8191345279406278180960),(193,866596112242148767599620784158),(196,2072733),(197,3800421122591875735577),(198,100062068416566),(200,52230493741087),(202,3984933617465307594769),(203,14622968401028111501580779956870447108),(204,139104060186720),(205,10847144917140509089826),(206,1058442131042238627),(207,139101174169624),(209,14966546529),(210,463901001746030614),(211,71637304308217745167220809),(212,1115663762237934755835670639542276),(218,54982024544320),(219,6678158243981638737945),(225,85765598388249),(228,436899197540237344),(229,19344510362924130330935312),(230,1153027619828342944),(231,29016581061176261829951504),(234,95668317429856),(235,7121285486749557260391),(236,819754096751550516),(237,463924093772177476),(240,88520954478620),(242,88521223315552),(243,106113677393948),(244,12953460881),(245,7010591510958527815829),(246,106113677860960),(247,106113677795424),(248,61026586763311),(249,139103589629980),(250,7084274890716094791777),(254,12550692892),(255,29924234791690904189157380),(258,7969822202239789465736),(259,15369412757),(266,5132014190835198998859569940955233),(268,1918641547994135150596),(269,88255274428409791583158306),(270,564556274995850791849297125479),(271,11342749859),(272,549471593689333786),(273,102816552403095),(274,29016617963676006952960024),(275,15369281699),(276,77682818782495316246003764),(277,572013784035156027),(278,11342749829),(279,105563317854232),(280,69823350923317),(281,684616968858689560),(282,31131869235638131820298264),(283,14831845404),(284,15369281669),(285,129754184581260),(286,56631426015279),(287,16040419431),(288,454892702778204165),(289,106115422937242),(293,38387195256960555048837145),(296,100615582302248),(297,864791192536883264),(299,2576133438893125609241816689000464),(300,129754184630436),(302,92919941062758),(304,15906676941),(305,100616656707686),(306,100616522457190),(307,12550791339),(308,122602459422793),(309,55530169475108),(310,100067035111527),(314,7379454304047120261160),(317,38386973837471679024373791),(319,534850550051423518200377278596),(320,3726535069304258707481),(321,59377319321647),(322,140754468470848),(323,30829305676288553679716361),(324,139103590129760),(325,4685752250338071846933),(326,842269348928258181),(328,1671275),(331,463926290647687204),(332,31133455826791098762207282),(333,30527775305758184577409040),(334,1026922973178863641),(335,828762948092346431),(336,129754184630412),(337,58035449928507908072587366),(338,12550758563),(339,129757741654149),(340,15772115115),(341,60453006167584773908119581),(342,12953460905),(343,2576121065840810933146771115139112),(344,15906726117),(345,12953460911),(346,56629546754083),(347,35738087579677),(348,9298212958279038083100),(349,11879669901),(350,127556771430439),(351,13422501913),(352,106115154485288),(353,12550693021),(354,6789226070776596381832),(355,314469716933750288905983565849),(356,102816619405456),(357,102816485285990),(358,12550856879),(359,69822948237365),(360,120957152002205),(361,15772139707),(362,12953493673),(365,1769956439830863876),(366,869297544701878368),(367,3726688208735562776580),(370,60480052052003),(372,102816619503779),(373,138549337989269),(374,1026920779122245729),(375,15571132580),(376,8781713157802637459623),(377,12349513893),(378,3579082731499055996953),(379,1144053408338542689),(380,8560181062994285076582),(382,12953460894),(387,869299193029853337),(392,314455812589472028022488039428),(393,138551217315972),(394,1153027619828457632),(395,1876133),(396,1135007170179113047),(397,15369609379),(398,55617081717385395046588455),(399,15772459141),(400,15369576550),(406,12752216227),(408,67076987772963),(414,571992890763812889),(418,106115154485276),(421,990879888884989980),(422,179777265418316),(423,463909248217538583),(426,1153027620231094441),(429,105564190449728),(430,139104127287360),(431,970583378695953354829417087006),(436,636377652868316370905112756320),(440,53331213451272),(450,2072604),(453,314470019202098680711636156488),(454,4501298322049729994777),(455,436897548205547551),(456,1941733),(457,15369314469),(459,141304223744096),(463,55530773651492),(465,106115020169364),(468,130857723322555),(469,238710573339181060),(472,17114292399),(474,1139539908542079029),(475,139103590449315),(480,97926681133960457836109894),(481,1139539910891798692),(482,2072781),(483,38083487868852574695440400),(485,106115422937258),(486,106115691405456),(488,463906498901516296),(489,4685936918816535224361),(493,218256615219229),(494,4685936918816065462313),(500,128108474212454),(501,869297544769232919),(503,100066900877366),(507,6862760788310314164249),(510,139103590228070),(512,9445602263284059603040),(514,15772115098),(523,138851324337659769702305519426942963777552),(526,2072672),(528,129207985799349),(529,12349513891),(536,10201333784),(539,179226167279687),(540,179227241021511),(541,179227241136199),(542,1638599),(543,128106528039079),(544,128106594902118),(546,16980484301),(547,16980484331),(549,9445602261634725052560),(552,14610258191279907389456),(553,217709812391995),(556,990894732896059540),(558,129208187396260),(559,1139539913710534825),(562,128108473950310),(564,864791196161212564),(566,16980123744),(569,129203757678755),(570,869299743725199456),(571,222658218901580),(572,2072796),(573,130307497394240),(574,4381396661448205424659760448610342),(575,1917132),(578,463924094242054217),(580,58337681383400570317078569),(581,7416419872882147139732),(583,6510092305),(586,120957017759877),(587,106115422937241),(588,16980418717),(589,102815679930470),(590,125357748953229),(591,8560081976655321563238),(592,15369273493),(593,140203773485158),(594,125907236102246),(595,11879653534),(596,14564270176),(597,22542538711057),(598,21762362033678585266511876),(599,141304224292960),(600,1532067),(601,1482885),(602,105559089479705),(603,106115020038277),(604,1153027620029792409),(610,15839568005),(612,12396707466273219805200),(613,125907571605606),(614,114912455172192),(615,89070710726742),(616,114912656949392),(617,114912656490593),(620,17614238570641016491630231957488771088),(622,2072725),(625,12148088980),(628,1139536611618619532),(632,2097405),(636,3579060193705750372372),(641,436889297707253777),(644,141304358510688),(645,14563876960),(647,1532085),(648,1482900),(649,99516675170328),(650,3579082731498989232197),(652,2072757),(657,15705284704),(658,16980353120),(659,14832345184),(661,16624427273292065200537604),(662,139103053258848),(668,130857723322531),(672,13691764923),(675,3247018787734594723859),(676,866596112205264287751437795350),(677,864791196161343640),(678,140202699120736),(679,2576168106353156497966814537695248),(680,869297544701878374),(681,141304291885153),(696,141304157175905),(698,19647000130797662296588317),(700,9445723876418527690848),(709,7121271958905895845984),(724,129757741391974),(731,828762947690086502),(732,130298906320932),(733,869295343665283174),(735,252568181017997329590189760516),(739,130853226463334),(752,727939572995847766944275300386),(775,1139539913710575785),(778,13503584176538450182190),(779,3800475185030400983044),(800,14905536732737445773370),(820,855784545856987280),(823,141304291393633),(831,3689528979070252105732),(832,213862125879372),(833,216056316706820),(834,4685909893919765954589),(835,218255339962372),(837,220459195646028),(838,217706389553168),(839,864780199165861952),(840,224853215133712),(843,3252489),(846,3219725),(850,215507366297616),(852,220455168622608),(853,3219805),(855,1254504710997364850692),(856,3252501),(858,3186967),(860,3252503),(864,7010605022307299950695),(869,59380406329380),(871,3252517),(874,3252519),(878,250091091570731959960937316368),(883,19345137664825822487494672),(890,3252551),(894,216061149134924),(897,13355991172),(898,224307486343244),(903,477432693832384540),(917,12148056104),(921,125355198283876),(923,869299193969369241),(924,1031433178601300070),(930,454892702174224403),(931,7416415369282788204646),(932,31133566390146005507219472),(933,3579064696205866115094),(934,12953493657),(935,4686022487209253994527),(936,819744746271850524),(940,12819243169),(949,3911115109377417396240),(950,106115691372688),(952,1031434826929086567),(983,106115422699664),(991,1783460091014864912),(992,106114751733918),(996,12148031637),(1004,106114550341785),(1006,26295833830209098598187012),(1014,38083524784860919274651664),(1024,16019964363487499526471684),(1033,16624242828372074685399044),(1038,13221798050),(1046,32040260867454665727688722),(1051,824258248953856148),(1057,1783461189653897245),(1060,15705350341),(1067,571992890361061405),(1068,255046176790489851341811548194),(1069,129757741654118),(1077,10201342041),(1079,13422567513),(1080,3579078226250094084125),(1081,436897547534204957),(1083,56631425949743),(1084,855784545856987238),(1085,55531578957860),(1089,55617339782617703163551817),(1090,3911115109376611991556),(1092,3691421716),(1093,3959857188),(1097,3959857172),(1098,53330676531225),(1099,55528894382121),(1106,13423018073),(1107,3726481018960361005072),(1115,129757741818020),(1116,3800421136337113128968),(1117,70125113998057619821199513),(1118,129757741351045),(1120,129757741351061),(1124,16980476000),(1131,102265454100538),(1132,105563988983872),(1133,454899300653506589),(1135,125907571646628),(1139,98966919217204),(1142,101167217844387),(1143,139104127090728),(1148,76472712416232191306178581),(1151,56631627382820),(1152,30240126828564),(1153,2150175606163239298660135277543456),(1154,8412580045369423429668),(1158,1630311),(1162,31132127499067310207008772),(1166,1139539363417817152),(1168,56631157776457),(1169,16980418780),(1172,217710617993306),(1173,1031445275444060308),(1174,220455370039326),(1184,810717758425391156),(1187,53330676359193),(1188,4685909892270431739933),(1190,4685869347227119624217),(1194,22972247214594934089785348),(1199,3911115109379162546180),(1200,12148088985),(1201,69822948237334),(1205,3394466639534704762899),(1207,100066430844982),(1209,106115020169379),(1211,59380540940324),(1215,106114550341728),(1216,127558718136453),(1218,53330676506655),(1220,139103590449316),(1227,328785314464317460),(1228,7181492294),(1229,855785096552456355),(1232,3246955742287815188500),(1233,3578997135614385790996),(1235,4362412064),(1236,35738288889881),(1237,53332488560672),(1240,53330676416541),(1241,35738087776309),(1243,14966800539),(1245,60480052568134),(1246,572013784303591497),(1247,436899746289025049),(1249,495452590436966473),(1250,463924643527991334),(1251,391847256133091353),(1252,250083534935777610992762167314),(1253,454893802491289620),(1255,3691421732),(1256,140754468831328),(1258,4685909893919766347805),(1259,855785096552505513),(1265,30240126844950),(1266,104465886789671),(1267,454892702644117512),(1269,4685909892270431715350),(1270,53330676359197),(1274,3247018800378709966856),(1276,213857293451268),(1278,436899197540294726),(1283,824258248953856152),(1290,55529028624425),(1292,463904850171043881),(1293,16980484325),(1296,3247018808627597598759),(1298,247727119315181573),(1299,869297544702009446),(1302,56630218072111),(1303,2555801506549746424808366040842256),(1304,3578997135614587117588),(1305,69825901150270),(1306,314468810017979609205023555600),(1310,192971404951628),(1318,486444288650280980),(1324,391843407506751513),(1325,218256615219220),(1327,423386749323370521),(1328,69825901404198),(1331,16912760964),(1334,486444288650321940),(1335,34088551882790),(1336,34088551882774),(1341,138551418593304),(1342,218256615301124),(1343,109961364119641),(1347,121502545027104),(1352,55530169475113),(1358,571987392601645097),(1360,3763523139640452431888),(1363,436889300727308313),(1364,3910916932851065831428),(1365,4685738737340166479893),(1366,3911146642273739325470),(1367,328789163828871193),(1368,3579064689608527872017),(1377,69825901084731),(1378,572010484828979259),(1379,1139539363417735222),(1386,128656552230976),(1389,139103993372892),(1391,69822948040727),(1392,2211032740307306873449629182214148),(1393,905319193217540233),(1394,7181475876),(1395,69827176489054),(1396,224307217875015),(1397,16912916645),(1398,680100174488068169),(1399,69825901109307),(1403,69825498669118),(1406,128656552034344),(1407,8523309103),(1408,69825498406943),(1411,25993897523213369436422148),(1414,35738087579673),(1419,106115154485396),(1421,328785315336847385),(1423,53330676531229),(1427,396351403905458196),(1429,106115154485412),(1430,59380406231075),(1433,139104127189044),(1434,3246811620502199762961),(1435,4362584105),(1436,69823350923305),(1437,16913350860),(1441,43985633058864),(1442,88859811120687052333850632),(1444,454889953395154949),(1447,5923146977392594690244548810153988),(1451,15369412773),(1453,3579064697305511960584),(1457,5638727773255976118991888419274760),(1461,59380809375812),(1463,436899747295649815),(1468,35736879603737),(1470,572024230268117079),(1479,3246811622151735681029),(1491,53330676473887),(1498,463919145969852438),(1499,53330676416537),(1500,4685909894469522219088),(1502,60479649685552),(1504,486445391383273513),(1505,3578997142212260896793),(1508,35738087776297),(1512,53330676359185),(1513,55531981414441),(1516,436900846807621664),(1518,240189082819596848264777154576),(1520,3800425643785501351944),(1523,3800425643785031327761),(1526,572016533216960585),(1527,4685972943763988004880),(1528,454892702644117542),(1529,486444289657053225),(1531,1787996128852484100),(1535,3557105699),(1537,32040113316027771239383056),(1549,100617462030489),(1550,463922444571959369),(1554,7247896585),(1558,1787984580960362514),(1559,55529901039652),(1562,3557007379),(1563,7969822189595405746312),(1565,10403119255),(1567,119687235224578136406892576),(1569,65288746528717261757423752),(1570,59380137795601),(1571,4362313745),(1572,2474696637212975630661981030400030),(1573,59380406329385),(1576,9445602263284059660464),(1577,69825901060151),(1581,32439150026777),(1588,828762948092846143),(1591,138550613188773),(1595,3579064707203599573000),(1596,463926292795432998),(1598,572013784035156041),(1599,7379508347242648707124),(1601,842274297670394025),(1602,869297544769233062),(1603,15905701968),(1610,4362526767),(1612,454917443333562373),(1613,65288783480757152201777297),(1620,40134926188561),(1621,56629546836009),(1622,864790645600100416),(1623,101167217803397),(1625,7121298996997744017558),(1627,56630217924649),(1628,3579064689608527888401),(1629,6789226069122295193670),(1635,571991241227903023),(1639,14905428604010761609250),(1640,69827176415279),(1643,819754649326493750),(1645,30829600855720030204215300),(1648,252568181017997329590995107856),(1660,136185797250015031922539012100),(1662,436900846807261201),(1663,30239120105491),(1667,38386715529005403644084240),(1669,138546988720223),(1674,69825565515829),(1676,1842001386934575125),(1681,7969682573058819293217),(1683,102266795630628),(1687,436884901942714397),(1695,1135008823070081064),(1700,10604470301),(1703,12148088997),(1705,65288783422205408773832849),(1708,7969714099905478328343),(1725,1769948742108233732),(1728,3556974611),(1730,55617081717386495296479377),(1740,1031445275443667077),(1745,396364600662204435),(1749,138550613131413),(1752,138542156292119),(1754,29319845722903629657219089),(1756,1135017065783812193),(1758,391847256401567769),(1766,55529901039657),(1770,4362280977),(1772,1135007166018084923),(1779,102266795630643),(1785,1004351101254287382),(1786,1004385735937810502),(1788,30240126771225),(1793,486444291670646861),(1795,855785096552423587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c07683f70035 0x11fc22281570046 0xae0c4802b076a 0x28ba049c4ff10a1) (w 0x26a419b8305064a 0x3741fc8dd5129a 0xaa076cdf90372 0x6260498157822e)) (q (w 0x24e0ab809301d9 0xe62076c15710bd 0x7d406380bf01a2 0x116403e815502fe) (w 0xb4c069816b0a82 0x45c1f6880d01e6 0xbda05fc5050046 0x27c1d080bf0a66))) (q (q (w 0x71c1fc82ff07e6 0x27e00d802307da 0xa343fc8a150f61 0x1ec24a81d5059a) (w 0x55c40682c314ce 0x8c076809f0a4e 0x31e00d833d0126 0x752068c3250501)) (q (w 0xb0c53384950762 0x8c29380d1101a 0x31e06381570126 0xe8417f8157017d) (w 0x2fe0e383f907e6 0x2fc4c289c91115 0xfe41f982d91b02 0x217c04980c7038e)))) (q (q (q (w 0x135c2d0409382ae 0x31e0fb800e817f 0x3464d588df105d 0x1aac31384910a41) (w 0x64c33586a50c0a 0x13045ec81c90a6e 0xe4c06888df105e 0x27c24c85710f62)) (q (w 0x24c1f680dd0046 0xc140e389471baa 0x62444a83a1176e 0x1fe204fc18901e6) (w 0x7e452c812f0e72 0x29f419a8851087a 0x20bc6c0868d1002 0x374019802281a3))) (q (q (w 0xecc593880d0036 0xe8404f8189074e 0x70c1e340ed82ae 0x27c6ea864f0066) (w 0x3b41fc83050742 0x162019c157101a 0x1fe418982c9085e 0x6c4a683af0046)) (q (w 0x55c1d0880d0066 0x342019c0930312 0x224c02cc0df11be 0xc146ea83930066) (w 0x3b4049815707f2 0x162019c1570f62 0x6c46ea8893074a 0x55c3d883930066))))) (q (q (q (q (w 0x125418940598126 0xe840ab8059101a 0x6e401185270356 0xb42019c09f0066) (w 0x152442840598586 0xcf41c681190c7e 0x1c7c02c880d1126 0x6ac0d885270d22)) (q (w 0xfcc0118157060a 0x6246ea89a907e2 0x16440640d1813e 0x149c4d381ab0166) (w 0x3440198b790046 0x2de40118289013e 0x24c04f80d10066 0x16664a81348067))) (q (q (w 0x1ac4367801d169d 0xcc2298337066a 0x29c0094093864a 0x27e01988f88027) (w 0x2552053c5071341 0x16c06240b38032 0x31611382ee80b7 0x50a068c50d020d)) (q (w 0x89c05040ed86ee 0x3ce282816e8143 0x23a05cc2ad0171 0xcc044408f843e) (w 0x41e1df8cc68113 0x86a097c3690af1 0x141c16341358646 0x55e3a7835e8287)))) (q (q (q (w 0x6a0b7c417039d 0xf7c00d417f8ce2 0x6c632f801a8313 0x6a0e1c3d50035) (w 0xf9c00d41cf879e 0x7d61f2801a83ab 0x6a0fcc3d70035 0xf8c00d421b87b2)) (q (w 0xa261f0801a8503 0x6a146c4a30035 0x153400d42c38a12 0xb26335801a858f) (w 0x6a168c6670035 0x19b400d42ef8cc6 0xee327803a8037 0x19ba17bc64f0aa5))) (q (q (w 0x5b4011433d8c9e 0x5560aa802282db 0x8a1afc5350045 0x1f401143698a62) (w 0x3a6074802280fb 0x8a1c6c5330045 0x77401141df83be 0x78e0f1802283bb)) (q (w 0x8a07ac0f50045 0x1dc011407b80f6 0x74e0e9802280ef 0x8a0e8c1d10045) (w 0x79401143b18a5a 0x8e0bd802283cb 0x193203fc15b00fd 0x1f411d415b86ba)))))) (q (q (q (q (q (w 0xece11688d882f7 0x1dc06543b5843e 0x19e0f28067099a 0x20a065c1dd0145) (w 0x9c1c64083851a 0x181c31340278a36 0xf3e16b862a83cb 0xe6a1eac1890035)) (q (w 0x13f44fa43d78346 0xf5411f839887b3 0x8dc272423f8312 0x76c40b43d581d6) (w 0xf860fe88d887bf 0x10141cc81a11a91 0x286c45b41a18552 0x84c40d881f1246))) (q (q (w 0x206a1f1c33b0412 0x56a1f2c2131246 0x1ff20adc81f0a4a 0xb842f480e70552) (w 0xc0c5de860505ce 0x5c40d7815d0d1a 0x216c40885011356 0x248c28d891d0be6)) (q (w 0x56c1ed881f07c6 0x146c28a881681cf 0x1b2c135864d1252 0x206c1098dcd06ba) (w 0x56c40f83db01ce 0xdc4495881081cf 0xeac61780151036 0xe3427283e50826)))) (q (q (q (w 0xf8c069811701ce 0xdc2073c15b103e 0x2fa00ac01f002a 0x824109881b1436) (w 0x19342dc881a817f 0x39c05f84d51246 0xaec1ce40bf903e 0x27c32640238046)) (q (w 0x27e109833b103e 0x207c073c38d0c99 0x206c42d88111786 0x27e05f8767013e) (w 0x312c40d42bb88f6 0x27e04f85eb0576 0x206a15dc4b50ecd 0xb862f58c4b08f6))) (q (q (w 0x3ec3f485b711b1 0xf82173c1251112 0xb9e26282e701ba 0x1ff462d81f3103d) (w 0x216c408804f05ce 0x2fc1c387670576 0xb8404f826f0666 0x326416b8cda813f)) (q (w 0x18cc19489e71636 0xcd40278a1517fe 0x206c10980bf0ece 0x206c109826b013e) (w 0x1d641b0409f813e 0x1cc14781111886 0x1ce12d850d00d2 0xd9c088812b0589))))) (q (q (q (q (w 0x4461bb868f04b6 0x28a095c1c305a1 0x1fe20f9c21b03f2 0x2bf212dc7b1005a) (w 0x27c3d0402d805a 0xaee1d78090813f 0x6e407b8c6f068d 0xb5e4b083f30eee)) (q (w 0xebc170c13d0ff1 0x12741a542d785ae 0xca6287880c85cf 0xca2196c32d0f91) (w 0xb5e16b87b11672 0xd761c6833d0c91 0x138a16bc51905ad 0x111c464432d865a))) (q (q (w 0xf861e2847e86cf 0xfb41f1c33d09e1 0xf8c20e43e5883a 0xb9e17383d487cf) (w 0x1fe21fac2310fc5 0xebe1d083af10f2 0xeac13586331931 0xa3c10488db066a)) (q (w 0xddc131800b00c6 0x2e1f882ff0066 0x215c1d58c9904d5 0xfde019821317a6) (w 0x122c104807305d5 0x2c4de882f04d6 0xfd440683f30356 0xfdc3d88377004a)))) (q (q (q (w 0xcc3bb82bb0ff2 0x16c051400b8fc6 0xba41758a67186e 0x14340348209010a) (w 0x1ce1bb882f04d6 0x1cc49086551385 0x2c1d7857b121a 0x1fe41fb87b1004a)) (q (w 0x1ddc1fa880d0576 0xf9442f87e30066 0x26f4428400b85ae 0x2ac20342bb90be) (w 0x12e4428800303da 0xcd41568aab101a 0xdfc3fc83231112 0x2ae005881f0012))) (q (q (w 0xefc4f18007199d 0x271c0828241041e 0xb5e6c08323139e 0xcd41b9829f0515) (w 0x289c4068325066e 0x207c42882d70ff2 0x1ddc42f826f0016 0xaba055c2bb0156)) (q (w 0x11043fc858b0006 0x22ec004837f00d2 0xa7e417826f103e 0xe841e6828b1019) (w 0x104420481e30577 0x101c03b82ba85af 0xbdc11b81e70696 0xcdc06982ad05ae))))))) (q (q (q (q (q (q (w 0x7f403d8a668577 0xb5e11b81e70696 0x1dc03d83cd0625 0x203401c82d685d3) (w 0xaec1b987f91556 0x34c14f877701ba 0x207c1568209066e 0x101c17b897e8073)) (q (w 0x321462883c904be 0xc8c40687f906e6 0x207c1568039064a 0x217c00580ab04d6) (w 0x2ae4768daa8073 0x203202fc05f0fb1 0x1ddc62d874b07d6 0xe6214fc00906e6))) (q (q (w 0x101c3ec82bb84ce 0xab425c82f7039e 0x10d4428431386fe 0x140443983c1075f) (w 0x1a4437883bf8982 0x271408643e5914e 0x1bac12786b507d7 0x21cc30b83bf0cfe)) (q (w 0xefe28084c10392 0x30b4442892903c9 0x72443983bf041e 0x79619184c10a02) (w 0x1ae42c1824f07d5 0x5a4453868d0cfe 0x7940d781bf02ba 0xc8c19b8015186a)))) (q (q (q (w 0x1ddc189880d1116 0x1fe4417826f1bf2 0x2e9c1f2415d8fc6 0x207c24781c1022a) (w 0x1f8c41787f902ba 0xc140c983e482bb 0x7044d88b1f0ac2 0x57414f881f091e)) (q (w 0x1f8c41784c10a02 0x70c161840e82bb 0x6be575833e82d3 0x299c07a81730695) (w 0x1dc0e182d303fa 0xa3417880ba82e7 0xbc6027837083cb 0x32e2189cdd91019))) (q (q (w 0x6a1dfc7b11b62 0xd861bb83611bea 0x18141b08a210ff1 0x31e421a82451376) (w 0x2c3d883a110a2 0x20da1b0c5010b0e 0xcb4189836f03d6 0x1ddc01987e31a9e)) (q (w 0x1ec41d0836103d7 0x7ae1d081ea86c3 0x1572074c0e9067d 0x13dc5dc433f8376) (w 0xf960aa839a86df 0xfae28884dd10bd 0xf92144c2890575 0xe8419642818502))))) (q (q (q (q (w 0xcb60fa83628577 0x25fa1fac18906c9 0xace204840b0566 0x74c0f182fd0895) (w 0x70c02943f7862a 0x1ebc0aa80a280a7 0xda403e834a87f7 0x221407e8cb880fb)) (q (w 0xc0bf43ff8ed6 0x11d41594403909a 0x11140bd4405862a 0x13c420184ae82f7) (w 0x2b141d084888807 0x1eb4404884d01d6 0x1dcc004849703be 0x1fd427884af02fe))) (q (q (w 0xbc1a544178806 0x1dc0f1835f02f6 0xfec17e873308fe 0xb340aa81fd0552) (w 0x100c3fa82430796 0x13c410a84ae805f 0x42a0bdc4030fea 0x1a1a085c3a11586)) (q (w 0x1ec05b868d018e 0x2bfc580834b00de 0x12bc0bf802f1012 0x35c06984f1071a) (w 0xfac3ef841701be 0x45c20187f5029a 0x2fb2037c4f1082e 0x1f7420f816f091a)))) (q (q (q (w 0x1bc44cb82f11462 0x2de2828ab10d22 0x10e442680ff13d5 0x1a3434386910df2) (w 0x82c05b85051562 0x1bc19283390422 0xbc4048b0115fe 0x12bc20b83eb0fbe)) (q (w 0x31e1f684f102fe 0x10dc31582710b65 0x31c115860b07ba 0x82c34886f9016e) (w 0x1bc19c8ab10422 0x2c04192850507da 0x105c017880915fe 0xfac3ef84af02fe))) (q (q (w 0x42c0bb406f89e2 0x1eb4156837302f6 0x45c017880900de 0x1fd4278817f082e) (w 0x125c176402f8806 0x1be278817f095e 0x19542f8851f0abd 0xc2c315862d0bb2)) (q (w 0x1c9434684c7037e 0x222c19b83db0516 0x20241928b0115fe 0x12bc0bf87df00de) (w 0x1be278802f07d6 0x1dcc03781450f59 0x1be27884af02fe 0xfac3ef808902fd)))))) (q (q (q (q (q (w 0x13c4257802f00de 0x1be1cb808a805f 0x2de017881b0016 0x273c10483c308fd) (w 0xe140e083f905fe 0xfac05b83c50fbe 0x8fa063c02f1036 0x6241cd88790346)) (q (w 0xcc3b980c70fea 0x2dc4f687ad0016 0x1f7c017881b070a 0x57c2b140c787d6) (w 0x7ec31e82211892 0x21cc33f81ff0ed6 0xc14070898510e2 0x30d41fc8337061a))) (q (q (w 0x1fd401284f71116 0x31c40483251a5e 0x2dc0e089ed0f5a 0x206c0198773070a) (w 0xbe1f587df005e 0xb4420682c705f9 0x1ec00740b7839e 0xb9a063c34b0962)) (q (w 0x38611b850b01d6 0x8a017c02f10bd 0x26dc0c0402382aa 0x3840a4817908b6) (w 0x8dc28580eb07aa 0xab41b9840681ff 0xddc6a986688217 0x102c10d82fc828b)))) (q (q (q (w 0xa2405141498822 0x5560c482d2829b 0x4fe1d0813f03e5 0x142c07681f50289) (w 0xfd20a2c1e101d6 0x6241b1415f95da 0xdcc4eb897e82df 0xb1c09541778386)) (q (w 0x5dc0b487c102f7 0x68e1b982c302ef 0x7d61cb83b10c91 0xe5c14241fb8f62) (w 0xc2411241ff903e 0x7fc08b8213042b 0x7d43f14221805e 0x7ee0fd8221028e))) (q (q (w 0x852110c1f5103d 0x1f8a10ac2130066 0x8840fa8215028e 0x51c3cd41f5805e) (w 0x1e840fd875d0066 0x1bc3d841f583ea 0xfe4171884283f7 0x1f8c46d83db17e2)) (q (w 0x7fc0fa806f0612 0x10c210ac097005e 0x7fc10a81f516f2 0x8564e3885083eb) (w 0x7ea110c8ef13a1 0x97c19641f583ea 0x8966c280a283f7 0x3a66a7837d01d1))))) (q (q (q (q (w 0x19a0a6c2810299 0x19e1f2814d094e 0xb2a121c0f708d1 0x382138c4fd00d6) (w 0x2441d0831300ce 0x7fc1a481f503c2 0x7fc01787e302b2 0x3864b081f480cf)) (q (w 0x203464182eb01d9 0x311c1d0899b0536 0x1fe40a2837711b6 0x19c008850b005e) (w 0x1ddc0ff81f501c2 0xd2415d831280cf 0x90c0dc80e187e6 0x1f8c1a4811703ea))) (q (q (w 0x5160ff80670066 0xcc0a282e10fc5 0x1bc0ff81f500ce 0x5161ba83f680cf) (w 0xbf205bc2c3016d 0x25fc206417b82f6 0x5a60bd816883c3 0xb0c0f6837b0291)) (q (w 0x7d650a87e28293 0xbc3d884310292 0x79c206414980ce 0xdd40f681688487) (w 0xa0639b82fc82d3 0xb0c21881690ff1 0x297a0a4c14900ce 0xb340f0428b89fe)))) (q (q (q (w 0x14dc145885083c3 0x73c081428b8ff2 0x1fe414582d10742 0x40e0a480670586) (w 0xbf412181e10539 0x1f8c0e18149058e 0x19c161810300a6 0x19c16181030256)) (q (w 0x142c1bf8c9a80a7 0x2641cc410383de 0xb0c16840998586 0x52605487d08257) (w 0x90c3e082c70255 0x8543bb412b8586 0xde43f1832306fe 0x78603383a100a6))) (q (q (w 0x4ac3f180990539 0xde41bf877703c2 0x26603380530ff2 0x21444e381030861) (w 0x73c406832b0742 0x19c02981f30ff2 0x7b414e87768257 0x90c200840f0fc6)) (q (w 0x14c16182ad06aa 0x266095809900ce 0x14c04c837302ed 0x22a029c0670586) (w 0x14e02980670586 0x2142033c2d30571 0x2c7c1808575071e 0x32641d581c11362)))))))) (q (q (q (q (q (q (q (w 0x84c5e9826b0a02 0x25c029802f0fc6 0x2663d8881f0eee 0x4ae078872b068d) (w 0x26440f894700a5 0x5de02380998f62 0x1f4a0f0c28d0751 0x2f0405f41ef942a)) (q (w 0x24740aa808c817f 0x1fa405f85eb0c9a 0x25c01787d303de 0x2fe0bb87670132) (w 0x14a0bbc02b0ec1 0x26405f838513da 0x3ec1fa87e8817f 0x374046874b1396))) (q (q (w 0x141408b87d3070e 0x257c106859283df 0x24744d585d7110a 0x29a10ac2df0a36) (w 0x8240b0834701a6 0x17ac59685910b1e 0x151c16f82150c9a 0x14144398b8f10e2)) (q (w 0x11c0f788170376 0x2fc029802f0132 0x2fe05f8053128e 0x7be1c688ef0c99) (w 0x1e7c16983c515f9 0xfe41d0830d0536 0x14c0e0802f07e6 0x854095879a842b)))) (q (q (q (w 0x1e843ae809903de 0x240c087412b817e 0xe9461f80db095a 0x2c341fc896b02ca) (w 0x175c0aa879f1352 0x146c4df817115fa 0xd2443988ef0c9a 0x45c2a58147078a)) (q (w 0x1e6c2828099038e 0x1e84029812b0066 0x55423f4099817e 0x26146168450817f) (w 0xcdc19a8da3021f 0x1582095c325091e 0x236c095848f17ba 0x28b421a84f50382))) (q (q (w 0x109c41741ef8982 0x1ec02e8361006a 0x1b5409b8a6704aa 0x203434686af03fa) (w 0x123c1048217041e 0x26cc0488c95174e 0x3ac3f189cf1112 0xd63bb826f01d2)) (q (w 0xd40ac89610fc5 0x129c11240358eee 0xbbc16882fb03aa 0x43c06684eb0a6e) (w 0x2034449888b0412 0x123c1bb826302de 0x17601284f70fc6 0x10d40af812b1019))))) (q (q (q (q (w 0x214065407b8ff2 0x1a42458209186e 0x1ec417826b0a1a 0x3a407587e300ba) (w 0x1fe401284f706ee 0x7bc039880c80f7 0x1742478749121a 0x9403d8c1b0fc6)) (q (w 0x1ddc2b880350ff2 0x207c04c8053005e 0x71c0708098806b 0x207c01987e300a6) (w 0x31a41f9405d806a 0x1fe469f88370f92 0x353c0e3826f00ba 0x207c01987e30132))) (q (q (w 0x78201ac03500a6 0xed43a3405d888e 0x7740e880a280e7 0x11e023803480f7) (w 0x21602e83c515a9 0xa0c31381210c29 0x18fc31a40cb8982 0x582070c5891252)) (q (w 0x2d40df803d10e6 0x278c1a981090f7e 0x38414180cb04aa 0x30b400387290dae) (w 0x273c61a8217041e 0x21e2003c32509ee 0x24742f586450362 0x171c302828d0c4e)))) (q (q (q (w 0x98c03988110982 0x2143fe80070fd2 0x1d9c65687d304de 0x11dc3208634800f) (w 0x76c4e184150c0e 0xc8c2bd84f70532 0x3241e18ad4807b 0x824209846309a6)) (q (w 0x1ce2bd89770b1e 0x88c3478d230ab9 0x5c415484b11806 0x17bc326851b123a) (w 0x1a403985eb0bda 0xf1401e88110a1a 0x1f4c1a4890d0712 0x13dc2bd8877195a))) (q (q (w 0x270c303882c807b 0xc3a039c57b0532 0x12fc28f862d02e2 0x3842c7807302c2) (w 0x85c1078c2d0dc2 0xf43fe888b186a 0x1f4c137832310ee 0xf62bd84f7195a)) (q (w 0x1ce0c483d7047d 0x216414a81f70765 0x105401b8245007e 0x76c21a89c517c2) (w 0x9bc22184c10532 0xddc017857b09ee 0x16c46c40378fd2 0x30dc0fd80a3058a)))))) (q (q (q (q (q (w 0xdc408850d00d2 0xddc03987fd064a 0x243401e87e90222 0x1f4c0238817000e) (w 0x14c0178767195a 0x5a003c0350132 0x34c271401781ba 0x9bc00b84f90fa6)) (q (w 0x3ec1514037902e 0x1f4c14e874b0312 0x11c01b87e9027a 0x141408b8099005e) (w 0x39201bc053000e 0x48c32680fd0bd6 0x23640d080d3123a 0x1f4c6a784b3068e))) (q (q (w 0x8640b08904807b 0x13e42a3824f01b6 0xcac40b806b14b2 0x9bc00b803d0ffa) (w 0x6ec43980350132 0x14c0038505006e 0xa7201ec047005e 0x1fa409e87d300e6)) (q (w 0x1c01b8047007a 0xd2003c09900a6 0x23c23f4037870a 0x353c1a083470f92) (w 0x1f440d0847e807b 0xf41e281591a5e 0xd404c802f078a 0xf60038053006e)))) (q (q (q (w 0x11e0aa83ef0785 0x11c0a483a7114d 0xfe4186830505fe 0xf8400881c107e6) (w 0x36c038401192c2 0x14740a7816502ce 0x1a4434e82910e0a 0xfe462382d90d4a)) (q (w 0x2fc0a48b1f056e 0x7044398177078a 0xac3e7802b0182 0x2cc2c740118022) (w 0x353c26e8346808f 0xbc01e80370022 0x1c01a809900a6 0x14140798196800f))) (q (q (w 0xd650a802e8023 0xde3f68d7b0d49 0x102420881e303e5 0xcac3df8914807b) (w 0x7cc0e9840a80b7 0x30dc3e0805e80e3 0x1a4220850d0916 0x2f0c3198ae080bf)) (q (w 0x1d145368339171e 0x23e0bf84f0810b 0x4fc3fc4099800e 0x77c004837f060e) (w 0x29c45718d588167 0x2fe1d0821b03f2 0x17bc31281c90df9 0x279c5f981cb0d4a))))) (q (q (q (q (w 0x1abc01f801f0082 0x3ec06681090282 0x7e1098ae5022e 0x2ec00d84331be5) (w 0x7c59d801b851a 0x91c124885109ee 0x143423e80bf048a 0x24040ef807d07da)) (q (w 0x2cc3d88213052e 0x33e4538401f81d6 0x24b435940bb94de 0x3340c7827901c6) (w 0xa3404d40bf86a2 0x278c1228b3b0137 0x20bc00a80bb017e 0x240414b801f0baa))) (q (q (w 0x77c03e811700a6 0x2cc3d8802f0426 0x26400387e301d6 0x1fe40e18488802b) (w 0x3ac05987b1002a 0x1c04c87e303be 0x131c0e48928802b 0x3f42958687032a)) (q (w 0x380c290401f8246 0x131c0e485631252 0x346434388010e2e 0x1414107801f01ae) (w 0x42059c3230482 0x141400f81c50a56 0x40408c80b2817f 0x6cc02d80368183)))) (q (q (q (w 0x21c02a4037838a 0x30401b80b3024e 0x35c61686830d2a 0x9044e7820f017e) (w 0x15ec28288770646 0x16e0358850806f 0x141400383ed006e 0xbc00a877700a6)) (q (w 0x2cea01bc0990fc6 0x299a035c1ab00fa 0xfc149849f045a 0xab4069806b024e) (w 0x48c0e28010807f 0x914171809b007e 0x11046d889e314e2 0x463d88505105e))) (q (q (w 0x60c21d811d08a9 0x30b434187190de6 0xfe107810501fa 0x29c428182e3050d) (w 0x3cc01f812513c6 0x141419182411202 0x60c20a8a3c810f 0x46c08c83710392)) (q (w 0x13042828101020a 0x115400d8ae88137 0x6cc08f806b0d22 0x6443b5401b81a6) (w 0x26ac5ec81c910f6 0x91417183a10036 0x26c4f18a710a06 0x1304043850515ca))))))) (q (q (q (q (q (q (w 0xfe080803e8037 0xfc4f1819b14e1 0x6c10786830da6 0x44260808701ae) (w 0x1c1918241006e 0x14c00a87770a0a 0x4601780990fc6 0x74c0f181fb0145)) (q (w 0x560e183730216 0x1c3d880110ff2 0x78c0b940118132 0xcd4192880d029a) (w 0x4410981f50ff2 0xbc04c87e3000e 0xc1c14487d88023 0xbc4458149039e))) (q (q (w 0x1f8c00387b10022 0x34c040401b8132 0x143414782451112 0x22ea01bc15d00d2) (w 0xdc008403f8882 0x243fc837f055a 0x2643f18053000e 0x9540f883ce806f)) (q (w 0xc1c0d5887080d3 0x4341d080cb1252 0x1adc369806906a6 0x30d461686830e52) (w 0xfc41785010982 0x82410b820f006e 0x243fc83230036 0xbc3f180530eee)))) (q (q (q (w 0x2643d882ad0022 0xa7c3fc401b800e 0x14c00d8505002e 0x4401787e3000e) (w 0x154200bc0990f62 0x28543fc837503ae 0x9bc3f18777011a 0x6ec06e80848037)) (q (w 0x5c109801b0a0a 0xbc04c87e30022 0xe8a008c00700a6 0x1a00bc3790156) (w 0x6e008809914f6 0xde2828db10245 0x1fe40a381bb02fa 0x3dc0d7406986da))) (q (q (w 0x34c0d7408180d2 0x1a404081bb006e 0x48c0698342810b 0xd9407d80810376) (w 0x1a404287f90386 0x4404c801b0a0a 0x101a003c00700a6 0x1c417e40118502)) (q (w 0xe7200dc03d03d2 0xb6c5b5403d82da 0x1a32029c76b0d4a 0x2241174069877a) (w 0x206044877680e3 0x25ba042c2330ec5 0xde44b98cd7195e 0x1b5412a8cfe810f))))) (q (q (q (q (w 0x266352868d0d06 0x26e40683b90225 0x192a055c2d315f9 0x1f8c25785251666) (w 0x1c23680388167 0x26e04d87f88073 0xd2a05fc0f514cd 0x7f405f40c185d2)) (q (w 0xe416a80b28193 0xd9c03e847e8073 0x2c01c815a80fb 0x12bc0e64039800e) (w 0x1c005815a8197 0x1ec4257822081b7 0x2c3d040e18072 0xe6003803901c2))) (q (q (w 0x3744e5846d0ff1 0x1d42070c039005e 0x272c19c896f064a 0xbc10980d301ea) (w 0x1f4060809a81cb 0x38411b81e701ca 0x26e2188039000e 0xc0c3ee8185160d)) (q (w 0x2abc4cb80a71932 0x11b441740c18426 0x2cd431983270182 0x84c3a280dd0672) (w 0x30615f802f0072 0x20bc3b689e51635 0x5e403e80771876 0x79c19d80d30696)))) (q (q (q (w 0x26c1a480c1046e 0xbc01c82130862 0x195c0c986e680fb 0x2d2418186210cb2) (w 0x164c2f781610082 0x18c431983270b22 0xfb406e888b0672 0xe400387450426)) (q (w 0xb5a060c443005e 0xe52064c46d0192 0x2aa434384ab00d2 0x164c47f857f19b6) (w 0x13940bc84130296 0x2bfc19c824101a6 0x324406863b064a 0x304236823703ce))) (q (q (w 0x1f4254809b0692 0x84c003874515ca 0x1a6218802f0072 0x2cac20284af15d5) (w 0x258c194407d86da 0x1f423687f91b62 0x1a40598431000e 0xd64197831080d3)) (q (w 0x108c289407d86ae 0x11f204dcb1706da 0x4e448080d3057a 0x23416e846d0ff2) (w 0xbc0f6850b0426 0xe413785d5000e 0x1d3405940c180d2 0x30603480c10193)))))) (q (q (q (q (q (w 0x322070c0f1162d 0xe401780691522 0x1b72060c0c10886 0x33402085450bde) (w 0x196c4288bf315be 0x240454e89630176 0x84c6f3863b0772 0x45c064880d0ff2)) (q (w 0xdd41ea841308da 0x8dc07580c701fe 0x1a428580c103da 0x36c01c802f000e) (w 0xfe156803e8073 0x1e743fc837f0195 0x12bc18a404183da 0x7b400483750f62))) (q (q (w 0xf3418e8a6e80d3 0xdfc15683070742 0x8e01182fc8177 0x235a060c0a51a0d) (w 0xbc0a484b70846 0x1241858b448193 0x1a024c6d30d4a 0x32e42880390632)) (q (w 0xdc421d84150699 0x1304280802f08aa 0xe1406540cd8072 0x1c17b814481b7) (w 0xbdc1fb40e58072 0x3943bb40e986e6 0xa8206dc38501b6 0xf340518267007a)))) (q (q (q (w 0xf60e981e305fa 0xbc16f81610b1d 0x1c07480388147 0x40218b6281cb) (w 0x1c4a080388087 0x32c07287b081d3 0x2fc15282a081cb 0xba401e834b0046)) (q (w 0x90434180488047 0x1c58083250662 0xf601787450072 0x37c0b0806b17b1) (w 0x2cb45368bf301a6 0x203416980230bd6 0x2bdc66883a1007a 0x14141a486390a76))) (q (q (w 0x84c43d851b0e8a 0x32c1a287e301ca 0xbc003803901b6 0x155c0218bf68093) (w 0x176432b8b7d0a86 0x15f431b86b90b22 0x1414290870f0e26 0x1c01c821310f6)) (q (w 0x2b9c0244043805e 0xd2402186390a76 0x394003803901b6 0x10e06583450fc6) (w 0x14140038d0b02ad 0x225a024c6fd0072 0x2032035c02f0c62 0x19641d080231a2a))))) (q (q (q (q (w 0x5ac2c885eb0bb2 0x1ac02485d70afa 0x1f8c00382130086 0x39406d80cb068a) (w 0xdbc4284023805e 0xbc01c8007073e 0x334401e854e8093 0x8c31c853b05ea)) (q (w 0x36d41a483ed0092 0x141400382130086 0x36c06583450fc6 0x92c01c802f01ca) (w 0x1c017850501ca 0xe2011c0db0072 0x178201ec00703b2 0x1a0c2b086d30caa))) (q (q (w 0x26405a80d7098e 0x14140148283003e 0x85c10780070072 0x14fc2df401f805e) (w 0xe428280070fe2 0x8e1c280228087 0x1263ff812d0f45 0xe843b68af70181)) (q (w 0x332035c039000e 0x2c40f4099984a 0x94c00340bf800e 0xb3403d40c18072) (w 0x2fa03dc0eb018e 0xe4003835d0046 0x36c403e40238046 0xdc06a83bf1026)))) (q (q (q (w 0x5c3d88029171e 0x1fe43f181bb0a0a 0x1c0118777103e 0x182404c40178072) (w 0xe8c47680f880fb 0x1e7204cc7a906f2 0xc04c4087810e 0xf40038039010e)) (q (w 0xffc12384aa810f 0x311402940998ed6 0x5d443980990bda 0x6ec3428b8f0052) (w 0x1414003802f0046 0x8342ca40298072 0xb7c442861f12be 0xe2c2a385610c12))) (q (q (w 0xa443987f10a7e 0x8c0dd8685171e 0xe42828007005e 0xe401181b70053) (w 0x21c282803d0496 0x67c0038039005e 0x2caa00bc0c1002e 0x14e00b87e315d6)) (q (w 0x158a043c09b0ec1 0x17b43268aad0a36 0x33c30580b50bd6 0x21cc5808aff00d6) (w 0xb043cd812d0292 0x1c017868500a6 0x21c28280230376 0x1582029c039002e))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c29f838b0c3e 0x141412588730286 0x1c01c80230376 0x151c3ed406b805e) (w 0xe401181bb0146 0x2640748bd88133 0x1a14439806b165a 0x1c01181bb171e)) (q (w 0x1ae01c8505005e 0x1ac595836d05e5 0x5e00b808700a6 0x5c40f833d0509) (w 0xda00bc039000e 0x8c06e80390376 0xe400380850ff2 0x4c0008162806f))) (q (q (w 0x5c42b18b6f00aa 0x1a5c28d86c30d36 0x24a4326868b0d02 0x1a1401785eb0bda) (w 0xe4003802310e6 0x83c10b80428003 0xbc0008a4d003e 0x374094812318b6)) (q (w 0xe401181bb0a0a 0x2fbc643864c8027 0x26ac02585430a36 0x21cc34284c117b2) (w 0x8c0dd80070a0a 0x15ec023401f8072 0x7c0008013032a 0x48c62d802f10e6)))) (q (q (q (w 0x14140dd80dd0252 0xa2000c0230072 0x37400089a30496 0xe4003802f0a0a) (w 0x600b80370046 0xc313807d04ad 0x4e01c84c1000e 0x5c4227841900a1)) (q (w 0x1bd434b851b0876 0x4042401f819a 0xe2000c039000e 0xa601180070102) (w 0xa741e4812d0155 0xde01480790046 0x29b419c8a7d1251 0x6ec06e8b8f0d0a))) (q (q (w 0x1c011802f0426 0xf1401b80790072 0x1c401c886b0052 0x8c01c80070002) (w 0x1d3401e4001802e 0xe400382530002 0x24a400f864c802f 0x275400985eb0bda)) (q (w 0x209c28084c104f6 0x8c24d84cf00be 0xe41bf8003022e 0x4e000802f000e) (w 0x1ea200fc2cf000d 0x8c00f80a90026 0xc00b80cb005e 0x1932009c0070072))))) (q (q (q (q (w 0x18ac2f58153150e 0x21dc15784c117da 0xc009857b0c16 0xe4003802f0046) (w 0xfbc01f40138196 0x1c0c680230556 0xfbc10e401f8072 0xdfc00f8a61048a)) (q (w 0xbc009879d055a 0xd4009c001000e 0x2524135401f802e 0xe401780230426) (w 0x7c0c687f1000e 0x4e00b80390026 0x5e01c83e3000d 0xe4003801304a5))) (q (q (w 0xe429f8ce08027 0x14fc00fccfd000e 0x1943ed8aff09ee 0x1c58080230886) (w 0x25243ea40298072 0x1c3ed84f70052 0xdd424b80c90072 0x1f6a014c0e10046)) (q (w 0x125c06480290456 0xdd401c80070046 0x252400f402981c2 0x14fc56283bb077a) (w 0x23405487a909ee 0x1c01780230aa2 0x4c01480090072 0x8ac3d4401f8002)))) (q (q (q (w 0x7c24b808d0152 0xbc01180090052 0x4c0008039000e 0x400b80be8003) (w 0x400580068003 0x9f2003c5870003 0x60a005c2490606 0x2a8437a81c50e32)) (q (w 0x28400740138876 0x81c0004017898a 0x1284288401f8a22 0x8e00087e316ae) (w 0x31c4db80c30301 0x142c075823702f2 0x5c000402983da 0xbe18b8000802f))) (q (q (w 0x21240f2843f0105 0xd600085a10b3a 0x201bc5cd0001 0x168c0004039884a) (w 0xfe2d08000807b 0x2021c59d0001 0x10ac00040478b36 0x14613080008097)) (q (w 0x2029c59f0001 0x260400040558562 0x19656d800080bf 0x2035c8bd0001) (w 0x212400040718636 0x2061db800080fb 0x2041cd990001 0x2624000408588ba)))))) (q (q (q (q (q (w 0x2360568000810f 0x204cc92b0001 0xfa4000409b8996 0x28e25080008143) (w 0x4d2054c4650001 0x1dc400040ab800e 0x2d6003867e815b 0x205fc85b0001)) (q (w 0x54400040c189d2 0x2e605c80008187 0x2063c4a50001 0x89c00040c98842) (w 0x31606280008197 0x2066c3910001 0x16a400040cf898a 0x35e00383c081ab))) (q (q (w 0x206dc3fd0001 0x1c0da40d181a2 0x386307800081bf 0x2072c3930001) (w 0x8e400040e988be 0x3d60d3800081e7 0x24a07bc3210001 0x23040004007800e)) (q (w 0x3e615380008127 0x11fa000c31f0001 0x14401f40fd88e6 0x40603e847f01ff) (w 0x14a084c81d008d 0x14e054808500fa 0x3ac11b80990051 0x39402940298a16)))) (q (q (q (w 0x42588a668217 0x2cec03e80fe821f 0x8c167880d021e 0x32c0798a6681ff) (w 0x207a07fc7f901fe 0x15423f410f8066 0x1c0c17c4111807e 0x3ce07980cb01ca)) (q (w 0x31e06a80f5018d 0x17c02b825d001d 0x6c1c1843d0152 0x3ca02bc2c30136) (w 0xbc43ea405f8142 0x11e2050c79b0ec2 0xbc43f540a989b6 0xfa06ac7630f3a))) (q (q (w 0xe32054c0210152 0x3ce480847901ba 0x1e743f58bc30709 0x2fc06d81d901e6) (w 0x273c3b040f58042 0xc410480f50ec6 0x3fc01088c90152 0xf6428181a88153)) (q (w 0x2c009810514b2 0x2894553804f16b6 0xc8c26080c70f62 0x3dc41780230ff2) (w 0x2e3bb80a910d6 0xaca009c05f0135 0x316c1c1880d039e 0xb0c199805700a6))))) (q (q (q (q (w 0x14e3bb8033103e 0x24041c180dd0035 0x1fe4029820901ca 0xcc40f82c30666) (w 0x2a4011800b0eee 0x104c040800e8017 0x36c28c80cf0142 0x11e200dc021017e)) (q (w 0xcc0478811004e 0x6e01080bf0036 0x9e00d85190ec1 0x9c047802b0ecd) (w 0x2a4005806f0036 0x6e0658a668017 0x9e02880551675 0x1c413280cb01f9))) (q (q (w 0x156017803e80a7 0x3340678053001d 0x11fa005c00b00a7 0xf6c099405180a2) (w 0xbdc0144057864a 0x203457f8057028a 0x1ec42dd80a50aa2 0x3fc011800b0012)) (q (w 0x2cdc1d080668053 0x203406187b113da 0x3fc40f80230462 0x1ea02fc0290016) (w 0x30c3d88857046e 0x207c02f8231101a 0xa407f800b0046 0x33c00d80348047)))) (q (q (q (w 0x8c0858013004e 0x402880ce8027 0x4e02980128003 0x840cc83ed0451) (w 0x5a00dc4f10a32 0x2c43cf40178042 0xdc2011cde70f3a 0x1ffc00180bd04e6)) (q (w 0x13463b40038fce 0x2aac02b87eb031a 0xfc209800315fe 0x379c69383370412) (w 0x2c08b80170046 0x39c0cc80bf01b6 0x4c00d808f0042 0xc1f180128007))) (q (q (w 0x2e00980211192 0x4c005805d07c1 0x1e6c5e487d0802f 0x1e7a00dc7d30f9e) (w 0x8e3ce87a11366 0x6c01189ed013d 0x1bc28c80db070a 0x4c001800b002e)) (q (w 0x1b413f400380a6 0x8ea005c083040a 0x4007401385d2 0x1fb2000c039011a) (w 0xbc0884017831e 0x70c0bd82428037 0x70c36040238586 0x4e43e740278006))))))) (q (q (q (q (q (q (w 0x3e400740298f36 0x1dbc62d8804805f 0xa60148002806b 0xc297802d158d) (w 0xcfc1e98562805b 0xba01fc0030376 0xbe01c80210102 0x314c2f580131019)) (q (w 0x39441787f917da 0x4e0018001055a 0x4c001800102b9 0xc305825a8027) (w 0x1361c280138026 0x14623f83c30ffd 0x26ac315810702a5 0x39428d80510982))) (q (q (w 0xfb423c83c5055a 0xc305826f0002 0x1d8a028c00318a6 0x1340ec80510112) (w 0x3cc3ae404d8026 0x104c06a80030272 0xb404280470412 0x182c000802108f2)) (q (w 0xa4000800d0006 0xa60018013009a 0x96403f826d0171 0xab407280c100d6) (w 0xc0108385078a 0x314084404786fe 0x8423c802d010a 0x400680030c16)))) (q (q (q (w 0xc0098029008e 0xa60ae80028027 0xb600180011b71 0x11e001800118fd) (w 0x1243b48c5b0709 0x126023826f0002 0x2fb42f5803501cd 0x4b4023804918fa)) (q (w 0x146c23c40358006 0x1da43d1803f0093 0x6ec03c403f8002 0xfc23c851b1356) (w 0x29fc01a802101ce 0xd601680130002 0xc413822b0ffd 0x201465b8056807f))) (q (q (w 0x140463e84c102e2 0x11e424b851b007e 0x11c13a802101ce 0x2600180010012) (w 0xd201fcc1d0005 0x2601680130012 0x1dc147826d0275 0x77c18381f300c6)) (q (w 0xc15680e506fe 0xb6000882e8027 0x1ddc001805b0ff1 0x32a400b4035805a) (w 0x93402281a51432 0x453f8034802f 0x40148012806b 0x183400b80028027))))) (q (q (q (q (w 0xc3fc825b0f62 0x1f8c01a8013005a 0x24047800907da 0x4c00480148027) (w 0x56001800102ba 0xc3d883af154d 0x5e00a802d0eee 0x70c0ef83750021)) (q (w 0x35c13b8b428023 0x214421a81db17c2 0x7410589f90dd6 0x20344458893186a) (w 0xc28084c10f62 0x1f8c008802d004e 0x2400a801706ea 0x26004808f0026))) (q (q (w 0x4600483ed01bd 0x1fe2009c0bb1019 0x4141d082451966 0x2ed451985b301f6) (w 0x182c218882f086a 0x44452800908da 0x11b43d880030002 0x314c00940118012)) (q (w 0x1a43d8804101ca 0xc0f6846d0fc6 0x28d2008c0090022 0xfc5f389991956) (w 0xc02784351172 0xfb4236882f01be 0x240008431057e 0x18406f40138022)))) (q (q (q (w 0x11b4417825b06ea 0x182c137800107da 0x2400880130006 0x4e0d580b68023) (w 0x20bc3fc88a500b5 0x24218846d0002 0x22c3fc40158006 0x9e00480b2802f)) (q (w 0x316c05380131019 0x8c41787b101ba 0x9c0d18001011e 0x440048431002a) (w 0xe8413482c88027 0x13ec276834f06a6 0x7ca00ac003086a 0xb0c156840f0206))) (q (q (w 0x44009837f03da 0x93400a40238012 0x96c3d888510c0a 0x40458003105e) (w 0xb0c00b40018586 0x8c00080090022 0x5a2000c0090022 0x4400980010586)) (q (w 0x2042000c01f0012 0x2600087d50066 0x1fa43d0818b0fa5 0x1f8a008c0010006) (w 0xf9c009c001021e 0x207a00ac001045e 0x5400080178a32 0x14645778328803f)))))) (q (q (q (q (q (w 0x56001801f002a 0xf7a00fc41300a9 0x405740238826 0x26ac0708810804f) (w 0x207c23c851b123a 0x42014c0010376 0x316c3fe881700e6 0x400180290fa6)) (q (w 0x543b38027002e 0x540ff40118002 0x402008c0010022 0x5e01880390192) (w 0x1dda014c2350005 0xb61c280138026 0xce01c80370079 0x440e08049137d))) (q (q (w 0xce0728032806b 0x240198b790f35 0x840158177006a 0x2601680110026) (w 0x54004806f0025 0x1ec2009c1470013 0x444d383f303d6 0x146400980110382)) (q (w 0xc4c6de40158012 0x1fe4138880d0ff2 0x21440188011140e 0x2428c8017105e) (w 0x5c4d387b0802f 0x4c0dc80090a32 0x2600a84310022 0x22008c0210125)))) (q (q (q (w 0x2b44084013822e 0x400480030f42 0x5e06580a2802b 0x2400180750fd5) (w 0xb6000881e8057 0x143404c83690035 0x2aa00dc0090072 0x1ac436780e3000a)) (q (w 0x273c4448059003a 0x57a002c013091e 0x1fe412883771106 0x1c280880d000a) (w 0x1f8c3d880ad105e 0x240018027070a 0x242868098800b 0x247401180e8800f))) (q (q (w 0x1e8440f801508f2 0x57200ac0030002 0xc00287b1015a 0x1244d540338012) (w 0x7043cd80ad0faa 0xc0198005002a 0x139c26c40358012 0xb944f1810d0c0e)) (q (w 0x1aa412782b50d76 0x2e9c444801d016a 0xfcc16c8323139e 0x30d40e083f9061a) (w 0x60a01bc0130006 0x181c19e871f1386 0x1dac32286910b02 0x2f640e4851b0326))))) (q (q (q (q (w 0xdc01584c11356 0xfcc16c802110e6 0x2b40e083f9061a 0x21bc00480010006) (w 0x1401a8033015a 0xd60018009002a 0x2f6421a89991805 0xfcc16c88730f52)) (q (w 0xc0e083f9061a 0xd401787a30a02 0x160198015000a 0x115400c82770755) (w 0x1aa200ac013089e 0x14842778715031e 0x1aba00cc9fd0aaa 0x296c4458da30422))) (q (q (w 0x642ae8c3f17ba 0xfcc18080150976 0x2ffc0148bd107f2 0xc00984350a02) (w 0x113c2ac8484802b 0x5400f8003086a 0x1f8c417850110a2 0x6a00ac005070a)) (q (w 0x20ba00cc00901d6 0xe1400c801501b2 0x5600280270612 0x4001802300a9) (w 0xb4010802f1022 0x5400289ed0002 0x32ea002c009012e 0xddc27d843504be)))) (q (q (q (w 0x19403e401581da 0x20c46c821f010e 0x4002850b0a4a 0x43d0802d0012) (w 0x14285800a8033 0x314007400b8012 0x6e0038083001a 0x14285802d0a4a)) (q (w 0x24001801904de 0xd6c008802c8033 0x1a9200cc0010032 0x368c34186af188e) (w 0x214427d8435056a 0x744178091075a 0x4543f189cf1112 0xc00980ad0032))) (q (q (w 0x5401240138012 0x2b4009802b0ff2 0x2400180050a16 0x14285801a8027) (w 0x1ec200ac0090006 0xec29c40138026 0x20c007821f033a 0x1f404583970042)) (q (w 0x14292850b09ca 0xcd200dc0030012 0x10c4e182090c66 0x1e6c00687a30f52) (w 0xe5c010860b0036 0x4c292808b000e 0x2a009c003000a 0x52000c0010702)))))))) (q (q (q (q (w 0x1322005c01304de 0x32dc65583d10892 0xf6c385868d0c1a 0xfe41f881870fc6) (w 0xc240058237188e 0xc0098019000a 0x1344098812e8017 0x25404e8e0706d6)) (q (w 0x8042f4803b05f6 0x1f401080430406 0xe5c006800f0096 0x1c04184e50002) (w 0x9bc00585250116 0x24002850b0026 0x82405140018006 0x406987e30676))) (q (q (w 0x239c10f8010800f 0x1c00080ef0f36 0x824008400b8012 0x34c003800b0676) (w 0x5c47340078002 0x2e004800101de 0x2cdc11e8857078d 0xfe431981ad037a)) (q (w 0x2c44983371112 0x34c07580070612 0x2400180190002 0x1e4b080088003) (w 0x5400680850a45 0x3c400280d10062 0xc0048001000e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h22 h28 h30 h33 h52 h56 h58 h59 h60 h62 h64 h73 h94 h105 h107 h109
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),Z1650,(R Z2800 u120 120)⟩,⟨(R Z296 u69 69),Z1000,Z1905,Z3318⟩,⟨Z499,Z1187,(R u60 Z2240 60),Z3666⟩,⟨Z705,(R Z1442 u124 124),(R u57 Z2499 57),Z3963⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,(R u106 Z1749 106),(R u56 Z2863 56)⟩,⟨(R u71 Z332 71),Z1051,(R u101 Z1940 101),Z3380⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1232 u120 120),(R (R Z2354 u42 42) u62 62),Z3773⟩,⟨(R u71 Z745 71),Z1553,(R (R Z2592 u113 113) u122 122),Z3984⟩⟩,⟨⟨⟨Z153,Z4123,Z153,Z153⟩,Z913,(R (R Z1817 u97 97) u107 107),(R Z3129 u62 62)⟩,⟨(R u71 Z366 71),Z1112,(R u56 Z2028 56),Z3445⟩,⟨Z594,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2389,Z3904⟩,⟨Z774,Z1572,(R (R Z2644 u113 113) u123 123),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z183,Z4157,Z183,Z183⟩,Z950,Z1865,Z3247⟩,⟨Z457,(R u7 Z1145 7),(R u106 Z2154 106),Z3547⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1388 u89 89),(R (R Z2460 u64 64) u176 176),Z3942⟩,⟨Z797,Z1594,(R Z2722 u181 181),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,(R Z1654 u94 94),(R u56 Z2808 56)⟩,⟨(R u7 Z306 7),Z1009,(R u37 Z1909 37),Z3323⟩,⟨Z512,(R u56 Z1200 56),(R u106 Z2260 106),Z3690⟩,⟨(R u7 Z714 7),Z1447,Z2548,Z3969⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,(R u65 Z66 65),(R u65 Z66 65)⟩,Z899,Z1754,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z337 7),Z1058,(R u37 (R u7 Z1962 7) 37),Z3386⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1245 57),Z2369,Z3821⟩,⟨(R u71 Z751 71),Z1557,Z2610,(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z158,Z4131,Z158,Z158⟩,Z922,Z1825,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z370 71),(R Z1123 u94 94),Z2033,Z3472⟩,⟨Z598,Z1341,Z2406,Z3916⟩,⟨Z778,Z1580,Z2677,(R Z4012 u22 22)⟩⟩,⟨⟨Z187,Z964,Z1869,(R Z3261 u125 125)⟩,⟨Z478,(R u71 Z1158 71),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3613⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1392 u123 123),Z2469,Z3948⟩,⟨Z801,Z1603,(R (R Z2748 u113 113) u125 125),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z878,(R Z1658 u94 94),Z2817⟩,⟨(R u71 Z319 71),Z1018,(R u37 Z1913 37),Z3328⟩,⟨Z525,Z1209,(R (R Z2274 u107 107) u124 124),Z3743⟩,⟨(R u7 Z723 7),(R (R Z1471 u30 30) u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3974⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R Z1761 u97 97),(R u57 Z2925 57)⟩,⟨(R u7 Z342 7),Z1067,(R u101 (R u71 Z1988 71) 101),Z3415⟩,⟨Z578,(R u57 Z1253 57),(R u106 Z2373 106),Z3854⟩,⟨Z764,Z1562,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4145 u62 62) u107 107),(R Z162 u3 3),(R Z162 u3 3)⟩,Z935,(R (R Z1841 u52 52) u164 164),Z3226⟩,⟨(R u1 Z401 1),(R Z1128 u94 94),(R Z2060 u120 120),Z3495⟩,⟨(R Z621 u5 5),Z1358,(R (R Z2434 u107 107) u109 109),Z3926⟩,⟨Z785,Z1584,(R (R Z2695 u120 120) u124 124),Z4018⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z971,(R u37 Z1876 37),Z3294⟩,⟨(R u106 Z482 106),(R u71 Z1167 71),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3641⟩,⟨Z683,Z1423,Z2483,Z3953⟩,⟨Z806,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2778 u22 22) u62 62),(R Z4042 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z885 u22 22),Z1728,(R Z2855 u120 120)⟩,⟨(R u71 Z327 71),Z1022,(R u101 Z1936 101),Z3359⟩,⟨Z547,Z1220,(R u37 Z2291 37),Z3753⟩,⟨(R u71 Z736 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2579,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z908,(R (R Z1788 u3 3) u33 33),(R u57 Z3117 57)⟩,⟨(R u71 Z361 71),Z1103,Z2011,Z3425⟩,⟨Z587,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3896⟩,⟨Z770,Z1566,Z2639,(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z179,(R Z4151 u62 62),Z179,Z179⟩,Z944,Z1856,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z446,(R u7 Z1137 7),(R u106 (R u105 Z2147 105) 106),Z3506⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2444,Z3938⟩,⟨Z791,Z1589,(R u37 Z2703 37),Z4024⟩⟩,⟨⟨Z288,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u106 Z486 106),(R u71 Z1174 71),Z2230,Z3651⟩,⟨(R Z701 u94 94),Z1431,Z2487,Z3959⟩,⟨(R u1 Z814 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2796,(R Z4048 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),Z1651,(R Z2802 u120 120)⟩,⟨(R Z297 u69 69),Z1001,(R u37 Z1906 37),Z3319⟩,⟨Z500,(R u56 Z1189 56),Z2241,Z3668⟩,⟨(R u7 Z707 7),(R Z1444 u124 124),(R u57 Z2503 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1750,(R u56 Z2869 56)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1053,(R u101 Z1941 101),Z3382⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1239 57),(R u106 Z2366 106),Z3811⟩,⟨(R u71 Z746 71),Z1554,(R Z2593 u122 122),Z3987⟩⟩,⟨⟨⟨Z155,(R Z4128 u62 62),Z155,Z155⟩,Z916,Z1818,Z3198⟩,⟨(R u71 Z367 71),Z1115,Z2029,Z3446⟩,⟨Z595,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2392,Z3906⟩,⟨Z775,Z1574,(R Z2645 u123 123),(R (R Z4009 u22 22) u107 107)⟩⟩,⟨⟨⟨Z184,(R Z4160 u62 62),Z184,Z184⟩,Z952,Z1866,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z462 u42 42),(R u7 Z1146 7),(R u106 Z2161 106),Z3551⟩,⟨(R Z674 u142 142),(R (R Z1389 u89 89) u123 123),(R (R Z2461 u64 64) u176 176),Z3943⟩,⟨Z798,Z1595,(R u101 Z2729 101),(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,(R Z1655 u94 94),(R u56 Z2811 56)⟩,⟨(R u7 Z315 7),Z1012,(R u37 Z1910 37),Z3324⟩,⟨(R Z514 u3 3),(R u56 Z1201 56),(R u106 Z2262 106),Z3691⟩,⟨(R u7 Z716 7),(R (R Z1468 u30 30) u157 157),Z2551,Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,(R u106 Z1755 106),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z339 7),Z1060,(R u37 (R u7 Z1971 7) 37),Z3388⟩,⟨Z574,(R u57 Z1248 57),Z2370,Z3823⟩,⟨Z758,Z1558,Z2613,Z3992⟩⟩,⟨⟨⟨Z159,(R Z4140 u107 107),Z159,Z159⟩,Z924,Z1831,(R (R Z3208 u94 94) u125 125)⟩,⟨Z386,(R Z1124 u94 94),Z2048,Z3488⟩,⟨Z599,Z1352,Z2408,Z3919⟩,⟨Z779,Z1581,Z2683,(R (R Z4015 u22 22) u62 62)⟩⟩,⟨⟨Z189,Z966,Z1870,(R Z3262 u123 123)⟩,⟨(R u106 Z479 106),(R u71 Z1161 71),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3632⟩,⟨Z679,(R (R Z1393 u89 89) u123 123),Z2480,Z3949⟩,⟨Z802,Z1604,Z2753,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,Z1712,Z2824⟩,⟨(R u71 Z320 71),Z1019,(R u101 Z1932 101),Z3351⟩,⟨(R (R Z541 u73 73) u107 107),Z1210,(R u37 Z2278 37),Z3745⟩,⟨(R u7 Z725 7),(R (R Z1472 u30 30) u157 157),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,Z1765,(R u57 Z2927 57)⟩,⟨(R u7 Z343 7),(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),Z3417⟩,⟨Z579,Z1288,(R u106 Z2374 106),Z3866⟩,⟨Z765,Z1563,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3998⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4146 u107 107),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z938 u3 3),(R (R Z1842 u52 52) u164 164),Z3227⟩,⟨Z440,Z1129,(R Z2061 u120 120),Z3500⟩,⟨(R Z625 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2435,Z3928⟩,⟨Z787,Z1585,(R (R Z2698 u120 120) u124 124),Z4019⟩⟩,⟨⟨Z284,Z973,(R u37 Z1879 37),Z3300⟩,⟨Z483,(R u71 Z1169 71),Z2223,Z3644⟩,⟨Z685,Z1425,Z2484,Z3954⟩,⟨Z808,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2784,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4073,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z887 u22 22),(R (R Z1734 u33 33) u42 42),(R Z2856 u120 120)⟩,⟨(R u71 Z328 71),Z1023,(R u101 Z1937 101),Z3372⟩,⟨Z548,Z1222,Z2329,Z3754⟩,⟨(R u71 Z739 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2588 u113 113) u122 122),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4120,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z909,(R (R Z1791 u3 3) u33 33),(R u57 Z3118 57)⟩,⟨(R u71 Z362 71),Z1105,Z2022,Z3427⟩,⟨Z588,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2385,Z3898⟩,⟨Z771,Z1568,(R (R Z2641 u113 113) u123 123),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z180,Z4152,Z180,Z180⟩,Z945,Z1857,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z451,(R u7 Z1139 7),(R u106 (R u105 Z2148 105) 106),Z3519⟩,⟨Z652,Z1372,(R (R Z2456 u64 64) u176 176),Z3939⟩,⟨Z794,Z1590,(R u37 Z2712 37),(R Z4026 u107 107)⟩⟩,⟨⟨Z290,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1892 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z493,(R u71 Z1175 71),(R u60 Z2231 60),Z3661⟩,⟨(R Z702 u94 94),Z1432,(R u57 Z2490 57),Z3960⟩,⟨(R u1 Z817 1),Z1639,Z2797,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4057 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z849 65),Z1652,Z2806⟩,⟨(R Z298 u69 69),Z1004,(R u37 Z1907 37),Z3321⟩,⟨Z503,(R u56 Z1191 56),(R u60 Z2242 60),Z3670⟩,⟨(R u7 Z710 7),(R Z1445 u124 124),(R Z2511 u33 33),Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,(R u106 Z1752 106),(R u56 Z2875 56)⟩,⟨Z334,Z1054,Z1957,Z3384⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1242 57),(R u106 Z2367 106),Z3813⟩,⟨(R u71 Z748 71),Z1555,Z2594,Z3988⟩⟩,⟨⟨⟨Z156,(R Z4129 u62 62),Z156,Z156⟩,Z917,Z1819,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z368 71),Z1118,(R u56 Z2030 56),Z3469⟩,⟨Z596,(R (R Z1338 u89 89) u122 122),Z2394,Z3908⟩,⟨Z776,Z1577,(R (R Z2646 u113 113) u123 123),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,Z958,Z1867,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z465 u42 42),(R u7 Z1148 7),(R (R u106 Z2169 106) u122 122),Z3609⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1390 u89 89) u123 123),Z2467,Z3944⟩,⟨Z799,Z1597,(R u101 Z2736 101),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4063 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z868,(R Z1656 u94 94),(R u56 Z2813 56)⟩,⟨(R u7 Z316 7),Z1015,(R u37 Z1911 37),Z3325⟩,⟨(R Z515 u3 3),(R u56 Z1202 56),(R u106 Z2264 106),Z3696⟩,⟨(R u7 Z720 7),(R (R Z1469 u30 30) u157 157),Z2560,(R Z3972 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R u106 Z1756 106),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z340 7),Z1062,(R u37 (R u7 Z1973 7) 37),Z3390⟩,⟨Z575,(R u57 Z1250 57),Z2371,Z3824⟩,⟨Z761,Z1559,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3993⟩⟩,⟨⟨⟨Z160,(R Z4141 u107 107),Z160,Z160⟩,Z926,Z1836,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u1 Z389 1),(R Z1126 u94 94),Z2055,Z3489⟩,⟨Z605,Z1353,Z2418,Z3920⟩,⟨Z780,Z1582,Z2689,(R Z4016 u22 22)⟩⟩,⟨⟨Z190,Z969,(R u37 Z1873 37),(R (R Z3263 u123 123) u125 125)⟩,⟨Z480,(R u71 Z1163 71),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3633⟩,⟨Z680,Z1421,Z2481,Z3950⟩,⟨Z803,Z1606,(R u56 Z2754 56),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1724,Z2832⟩,⟨(R u71 Z321 71),Z1020,(R u101 Z1933 101),Z3352⟩,⟨(R (R Z545 u73 73) u107 107),Z1213,(R u37 Z2285 37),Z3746⟩,⟨(R Z728 u143 143),(R Z1473 u157 157),(R (R Z2566 u58 58) u178 178),(R Z3978 u62 62)⟩⟩,⟨⟨⟨Z87,(R Z4117 u107 107),Z87,Z87⟩,Z906,Z1773,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R u7 Z344 7),(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),Z3422⟩,⟨Z580,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2375,Z3868⟩,⟨Z768,Z1564,Z2627,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4147,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z940 u3 3),(R (R Z1843 u52 52) u164 164),Z3231⟩,⟨Z441,(R u7 Z1132 7),(R u106 (R u105 Z2144 105) 106),Z3501⟩,⟨Z628,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2437,Z3930⟩,⟨Z788,Z1586,(R (R Z2699 u120 120) u124 124),Z4022⟩⟩,⟨⟨Z285,Z976,(R u37 Z1880 37),Z3306⟩,⟨(R u106 Z484 106),(R u71 Z1171 71),Z2228,Z3645⟩,⟨Z687,Z1426,Z2485,Z3955⟩,⟨Z809,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2786,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z889 u22 22),(R Z1735 u33 33),(R Z2857 u120 120)⟩,⟨(R u71 Z330 71),(R (R Z1046 u5 5) u22 22),(R u101 Z1938 101),Z3373⟩,⟨Z551,Z1225,Z2333,Z3756⟩,⟨(R u71 Z740 71),(R (R Z1497 u94 94) u125 125),(R (R Z2589 u113 113) u122 122),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4121,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z910,(R (R Z1813 u97 97) u107 107),(R u57 Z3123 57)⟩,⟨(R u71 Z363 71),Z1106,(R u56 Z2023 56),Z3430⟩,⟨Z591,Z1328,Z2386,Z3900⟩,⟨Z772,Z1569,(R (R Z2642 u113 113) u123 123),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z181,Z4153,Z181,Z181⟩,Z947,Z1858,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z452,(R u7 Z1141 7),(R u106 (R u105 Z2150 105) 106),Z3524⟩,⟨Z653,Z1373,(R (R Z2458 u64 64) u176 176),Z3940⟩,⟨Z795,Z1591,(R u37 Z2714 37),Z4027⟩⟩,⟨⟨Z293,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R (R Z3316 u120 120) u124 124)⟩,⟨Z496,Z1177,Z2232,Z3663⟩,⟨(R Z703 u94 94),Z1434,(R u57 Z2493 57),(R Z3961 u22 22)⟩,⟨(R u1 Z819 1),Z1641,Z2798,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4058,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z859 u89 89) u113 113),(R Z1653 u94 94),(R u56 Z2807 56)⟩,⟨(R u7 Z304 7),Z1005,(R u37 Z1908 37),Z3322⟩,⟨Z509,Z1199,(R u60 Z2243 60),Z3689⟩,⟨(R u7 Z713 7),(R Z1446 u124 124),Z2541,Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,(R u106 Z1753 106),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z335 7),Z1056,Z1958,Z3385⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1244 57),(R u106 Z2368 106),Z3820⟩,⟨(R u71 Z749 71),Z1556,Z2606,Z3989⟩⟩,⟨⟨⟨Z157,Z4130,Z157,Z157⟩,Z919,Z1822,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z369 71),Z1121,(R u56 Z2031 56),Z3471⟩,⟨Z597,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2401,Z3910⟩,⟨Z777,Z1579,Z2676,(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z186,(R Z4167 u62 62),Z186,Z186⟩,Z961,Z1868,(R (R Z3260 u123 123) u125 125)⟩,⟨Z477,(R u7 Z1149 7),Z2188,Z3610⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1391 u89 89) u123 123),Z2468,Z3945⟩,⟨Z800,Z1598,(R u101 Z2742 101),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4064,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z873,Z1657,(R u56 Z2815 56)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1017,(R u37 Z1912 37),Z3327⟩,⟨(R Z519 u3 3),(R Z1203 u22 22),Z2267,Z3742⟩,⟨(R u7 Z722 7),(R (R Z1470 u30 30) u157 157),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3973⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4112 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R u106 Z1758 106),(R u57 Z2923 57)⟩,⟨(R u7 Z341 7),Z1064,(R u37 (R u7 Z1974 7) 37),Z3412⟩,⟨Z577,(R u57 Z1251 57),(R u106 Z2372 106),Z3825⟩,⟨Z762,Z1560,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3994⟩⟩,⟨⟨⟨Z161,(R Z4142 u107 107),Z161,Z161⟩,Z932,(R (R Z1839 u52 52) u164 164),Z3211⟩,⟨(R u1 Z392 1),(R Z1127 u94 94),(R Z2058 u120 120),Z3491⟩,⟨Z609,Z1355,(R (R Z2430 u107 107) u109 109),(R Z3924 u107 107)⟩,⟨Z782,Z1583,(R (R Z2694 u120 120) u124 124),Z4017⟩⟩,⟨⟨Z247,Z970,(R u37 Z1875 37),Z3293⟩,⟨(R u106 Z481 106),(R u71 Z1165 71),(R (R Z2195 u59 59) u171 171),Z3635⟩,⟨Z682,Z1422,Z2482,(R Z3952 u107 107)⟩,⟨Z804,Z1614,(R u56 Z2765 56),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4071 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,Z1725,Z2843⟩,⟨(R u71 Z322 71),Z1021,(R u101 Z1934 101),Z3353⟩,⟨Z546,Z1219,(R u37 Z2290 37),Z3749⟩,⟨(R u71 Z733 71),Z1487,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,(R (R Z1787 u3 3) u33 33),(R u57 Z3116 57)⟩,⟨(R Z360 u136 136),(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),Z3424⟩,⟨Z581,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2382,Z3871⟩,⟨Z769,Z1565,Z2630,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z178,Z4148,Z178,Z178⟩,(R Z943 u3 3),(R (R Z1844 u52 52) u164 164),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z443,(R u7 Z1135 7),(R u106 (R u105 Z2145 105) 106),Z3505⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2439,(R Z3936 u62 62)⟩,⟨Z790,Z1588,Z2700,Z4023⟩⟩,⟨⟨Z287,Z982,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u106 Z485 106),(R u71 Z1172 71),(R u60 Z2229 60),Z3647⟩,⟨(R Z699 u94 94),Z1428,Z2486,(R Z3958 u62 62)⟩,⟨Z811,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2788,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4077 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,(R (R Z1737 u33 33) u42 42),(R u56 Z2862 56)⟩,⟨(R u71 Z331 71),Z1050,(R u101 Z1939 101),Z3375⟩,⟨Z557,(R Z1231 u120 120),Z2344,Z3757⟩,⟨(R u71 Z742 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2591 u113 113) u122 122),Z3983⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z912,(R Z1814 u97 97),(R u57 Z3124 57)⟩,⟨(R u71 Z365 71),Z1109,(R u56 Z2025 56),Z3443⟩,⟨Z593,(R (R Z1335 u89 89) u94 94),Z2388,(R Z3902 u22 22)⟩,⟨Z773,Z1571,(R Z2643 u113 113),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z182,(R Z4156 u62 62),Z182,Z182⟩,Z948,Z1864,Z3246⟩,⟨Z454,(R u7 Z1143 7),(R u106 (R u105 Z2152 105) 106),Z3545⟩,⟨Z659,Z1384,(R (R Z2459 u64 64) u176 176),(R Z3941 u22 22)⟩,⟨Z796,Z1592,(R u37 Z2716 37),Z4028⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3317⟩,⟨Z497,Z1182,(R u60 Z2233 60),Z3665⟩,⟨(R Z704 u94 94),Z1437,(R u57 Z2497 57),Z3962⟩,⟨(R u1 Z821 1),Z1642,Z2799,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
