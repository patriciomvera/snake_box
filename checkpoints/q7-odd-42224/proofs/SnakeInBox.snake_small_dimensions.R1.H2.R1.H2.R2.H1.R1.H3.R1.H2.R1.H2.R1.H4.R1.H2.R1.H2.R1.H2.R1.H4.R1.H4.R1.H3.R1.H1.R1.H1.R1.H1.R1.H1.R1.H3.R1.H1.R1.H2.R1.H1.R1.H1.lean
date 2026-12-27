import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (lf 99517145063587) (lf 117111747322053) (lf 15638257893)) (node (lf 2214731785) (lf 58827831877675) (lf 53331750363153) (lf 130857723298000)) (node (lf 100615985488019) (lf 12953460911) (lf 123159866572952) (lf 3244301)) (node (lf 14966579351) (lf 1414164371814629402) (lf 123709622460577) (lf 3375425))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 179227241021511) (lf 7449960491)) (node (lf 1812111379) (lf 11068262641749675245580) (lf 679955) (lf 2056371)) (node (lf 720660063086346376) (lf 3959873587) (lf 16846119067) (lf 3522841)) (node (lf 106113677910169) (lf 35738356244527) (lf 15369789603) (lf 3457353))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 114912455598217) (lf 15906726117)) (node (lf 46732801155093) (lf 3288719399) (lf 121510330785941) (lf 25502392412)) (node (lf 120409073901723) (lf 29140480991253) (lf 16980353243) (lf 3408169)) (node (lf 2885984291) (lf 106115691405471) (lf 130307497435301) (lf 3490133))) (node (node (node (lf 24740152582149) (lf 1490998) (lf 24740152582149) (lf 24740152582149)) (lf 57727112224777) (lf 5167947789) (lf 9298226494919463764140)) (node (lf 14295408773) (lf 16040583343) (lf 1777753) (lf 3195139)) (node (lf 2214846487) (lf 1396146124410372118) (lf 6510338079) (lf 3391797)) (node (lf 55528088969251) (lf 106115624206496) (lf 13208364209916567142438) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 117111478853765) (lf 15638257833)) (node (lf 5436219409) (lf 102815948431523) (lf 15101206733) (lf 130857454665904)) (node (lf 18143619768341) (lf 106114751766673) (lf 6241869851) (lf 3293455)) (node (lf 35736342749209) (lf 105015911211163) (lf 1013431976714698912) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 56627600613411) (lf 44535120453701) (lf 16846266603)) (node (lf 3422740499) (lf 97318390292645) (lf 119860996235410) (lf 1126035161941164210)) (node (lf 972865490711134344) (lf 3959840787) (lf 68725987057755) (lf 3277083)) (node (lf 12953329817) (lf 4362592311) (lf 1876069) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 102264782405656) (lf 110510650499205) (lf 110510650499205)) (lf 127005338427555) (lf 8560262142083443769480) (lf 130307900350637)) (node (lf 99516071190675) (lf 7449468967) (lf 990910679573217476) (lf 16980590828)) (node (lf 10805797005) (lf 1387137825643986964) (lf 139103322218701) (lf 3195179)) (node (lf 3422871587) (lf 105015911309471) (lf 1044961022799544484) (lf 3424599))) (node (node (node (lf 11611021453) (lf 126456722931776) (lf 11611021453) (lf 11611021453)) (lf 10920940892388331929608) (lf 14027432133) (lf 1648378493627318318)) (node (lf 1237015) (lf 35737416622121) (lf 6510288969) (lf 3285391)) (node (lf 4228112411) (lf 105015642742935) (lf 15034212570) (lf 3522869)) (node (lf 29140078370853) (lf 106115624206496) (lf 9076870068535266394310) (lf 3228003)))) (node (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (lf 99517145063557) (lf 125907840311429) (lf 128108474212521)) (node (lf 10805715081) (lf 129205167055019) (lf 14027399313) (lf 679987)) (node (lf 10330573011789929414664) (lf 12953460905) (lf 14967087323) (lf 3211543)) (node (lf 53328528744465) (lf 138001260044443) (lf 6913040483) (lf 3227973))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 99135754527523827993837576) (lf 1941613)) (node (lf 10403111059) (lf 130303739076749) (lf 51132995510293) (lf 16980599003)) (node (lf 1270064574955216914) (lf 12148170915) (lf 68725987057741) (lf 3178785)) (node (lf 15101075617) (lf 34638576148511) (lf 59930162520101) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487970) (lf 1794253) (lf 15906676909)) (node (lf 117110136283283) (lf 11879702695) (lf 990910679573102740) (lf 7449862207)) (node (lf 87971266199692) (lf 99517749035156) (lf 14832804045) (lf 3375405)) (node (lf 11476967587) (lf 1581121) (lf 57731273482311) (lf 3359067))) (node (node (node (lf 918828891648401540) (lf 1736788) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957412) (lf 13758931085) (lf 131407411994799)) (node (lf 2080579607) (lf 35737416572945) (lf 48933972287513) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 855784546461073558) (lf 53332690051153) (lf 3473719)) (node (lf 55528894308389) (lf 55530505183301) (lf 9076870068535266164902) (lf 3375461)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3342703) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 1026932878649892996) (lf 7449976939)) (node (lf 14027202705) (lf 1417261) (lf 696403) (lf 2023635)) (node (lf 119307280507029) (lf 3691421747) (lf 14967070931) (lf 3375385)) (node (lf 10625756967207516225552) (lf 1126004372998013082) (lf 6913024035) (lf 3342663))) (node (node (node (lf 40134925950981) (lf 3539325) (lf 40134925950981) (lf 40134925950981)) (lf 10847144912193109418018) (lf 119310502125765) (lf 68726792429613)) (node (lf 46730922074131) (lf 1062946280693907596) (lf 12544200348022960848916) (lf 1135045110511911098)) (node (lf 12550627475) (lf 12282388627) (lf 139103322218715) (lf 3260711)) (node (lf 123708011454609) (lf 4228309039) (lf 13134568226422340206628) (lf 3375445))) (node (node (node (lf 756688309946753156) (lf 116560312827956) (lf 756688309946753156) (lf 756688309946753156)) (lf 22542605918217) (lf 5436448837) (lf 139104127590605)) (node (lf 99516071190661) (lf 12819226795) (lf 1540282755513466902) (lf 210014103650366)) (node (lf 120956615032972) (lf 34638307680279) (lf 1826911) (lf 3359023)) (node (lf 8338730055520019054755) (lf 175926223028256) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 1433759) (lf 2064508) (lf 1433759) (lf 1433759)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 16040730801)) (node (lf 10256632915856673923090) (lf 106114751783085) (lf 119311307448473) (lf 3522821)) (node (lf 10671579287) (lf 1107989974220062870) (lf 12986944728738332016672) (lf 3391803)) (node (lf 55528357404677) (lf 55531042021381) (lf 57731273498665) (lf 3506533))))) (node (node (node (node (node (lf 141839281831940) (lf 3506535) (lf 141839281831940) (lf 141839281831940)) (lf 125905424130211) (lf 125907840344261) (lf 128108608659657)) (node (lf 5435957257) (lf 10994736874783114616866) (lf 1513254010118275088) (lf 130857723297968)) (node (lf 86871620378770) (lf 106114751766697) (lf 1794139) (lf 3162383)) (node (lf 14966841503) (lf 1414164371814563866) (lf 1013431976714764496) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3539315) (lf 10000375941) (lf 10000375941)) (lf 8412526037914533249156) (lf 1638599) (lf 7181459499)) (node (lf 3422724115) (lf 11068532859376786292772) (lf 14698586323) (lf 1859795)) (node (lf 7969714099905612644488) (lf 3691405347) (lf 9224371956933029675162) (lf 3162395)) (node (lf 123705863954585) (lf 35738356244511) (lf 15772475619) (lf 3490121))) (node (node (node (lf 9740061028098951421956) (lf 3473791) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 127005338443943) (lf 8560262142083443769540) (lf 16980484331)) (node (lf 46732801122309) (lf 7449485359) (lf 121510599237829) (lf 208915598770268)) (node (lf 120409073868947) (lf 169328347856932) (lf 123709890928845) (lf 3424553)) (node (lf 3422855203) (lf 106115691372719) (lf 1062977070778040516) (lf 3539285))) (node (node (node (lf 1207006484530044932) (lf 1523770) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 10920688686960707141640) (lf 7315628109) (lf 1957999)) (node (lf 14295670933) (lf 1450033) (lf 6510288981) (lf 3227907)) (node (lf 4228128799) (lf 1396149973036613654) (lf 778331) (lf 3424565)) (node (lf 29140078338083) (lf 12953567408) (lf 13208364209366475784230) (lf 3490145)))) (node (node (node (node (lf 10872832132) (lf 3228009) (lf 10872832132) (lf 10872832132)) (lf 99517413531813) (lf 125907571875973) (lf 128108608430249)) (node (lf 82209907429036952849055752) (lf 129204227498147) (lf 14027432081) (lf 129757943038128)) (node (lf 18143619768329) (lf 12953460909) (lf 6376087579) (lf 3326223)) (node (lf 53328528793625) (lf 138001528610987) (lf 1013431976446263456) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 99135754527527676485877828) (lf 15906726059)) (node (lf 3422773267) (lf 97318390292621) (lf 1744981) (lf 16577781943)) (node (lf 972865490711117960) (lf 92484965266054652776169490) (lf 68725718605909) (lf 3293467)) (node (lf 15100813465) (lf 4362592303) (lf 57731139264581) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 1245208) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 8560262142083443753096) (lf 139104127639725)) (node (lf 117108257235091) (lf 7449600047) (lf 990910679573217428) (lf 16980590812)) (node (lf 14832378011) (lf 169328347742228) (lf 15101305037) (lf 3244331)) (node (lf 6644097059) (lf 864796144299262110) (lf 1062975421309026468) (lf 3473751))) (node (node (node (lf 13758505101) (lf 1572928) (lf 13758505101) (lf 13758505101)) (lf 10920940892388331913224) (lf 14832771277) (lf 16040943847)) (node (lf 30238247673875) (lf 35737416605737) (lf 6510288921) (lf 3293443)) (node (lf 6375596059) (lf 135802505322663) (lf 15034212510) (lf 3359031)) (node (lf 24741763391493) (lf 12953452704) (lf 9076870068535266394278) (lf 3260771)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 125908377182341) (lf 15638012073)) (node (lf 11879456905) (lf 129205167022243) (lf 15101206673) (lf 203416228479026)) (node (lf 10330573015638421454856) (lf 11879653521) (lf 14832853203) (lf 3227927)) (node (lf 53330676293657) (lf 855786745484361882) (lf 7181475939) (lf 3162439))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 99135754527527676485877768) (lf 68726792478821)) (node (lf 7748434236364146507923) (lf 792728653582860428) (lf 12544200349672429731908) (lf 16980598971)) (node (lf 10671579283) (lf 12148170899) (lf 68725718556749) (lf 3359011)) (node (lf 106113677861009) (lf 4228341815) (lf 59930430971973) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 1376296) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652258) (lf 1925325) (lf 16980484301)) (node (lf 10268876933) (lf 12819243183) (lf 6376022039) (lf 25636487262)) (node (lf 990879889287708812) (lf 99517749035156) (lf 16980353237) (lf 3391789)) (node (lf 12013838499) (lf 35738356162593) (lf 61029942616135) (lf 3391835))) (node (node (node (lf 148437157003280) (lf 1835104) (lf 148437157003280) (lf 148437157003280)) (lf 8560081976655523119240) (lf 15906611405) (lf 131407344877742)) (node (lf 3691192343) (lf 11215841098488869093392) (lf 53332287234073) (lf 3457285)) (node (lf 10805829783) (lf 1107989974220161190) (lf 53332690051105) (lf 3506487)) (node (lf 55528088969221) (lf 55531042054213) (lf 9076870067985174806694) (lf 3391845)))) (node (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 1026937276964839556) (lf 7315742819)) (node (lf 7674638256168252833928) (lf 26941055131685) (lf 6107603027) (lf 2023603)) (node (lf 88520954929289) (lf 3959857203) (lf 16846151899) (lf 3408153)) (node (lf 10805829785) (lf 1126002723126591642) (lf 13060772241828668530722) (lf 3375433))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 110514274869385) (lf 68726792233005)) (node (lf 46732801122323) (lf 1062944631225090188) (lf 121510599237843) (lf 2072701)) (node (lf 14698111123) (lf 12550824099) (lf 15101305051) (lf 3309863)) (node (lf 8265006124671624741008) (lf 4228309023) (lf 13134550210374361710628) (lf 3391829))) (node (node (node (lf 900803498022609028) (lf 1474612) (lf 900803498022609028) (lf 900803498022609028)) (lf 57727112241189) (lf 6241787981) (lf 139104127590573)) (node (lf 117108257235077) (lf 16040452267) (lf 1540279456575832086) (lf 210014103650366)) (node (lf 120957017686156) (lf 34638307581975) (lf 6510338139) (lf 3309873)) (node (lf 1351717) (lf 1441187619047604256) (lf 13208364209916567371846) (lf 3375457))) (node (node (lf 11678236816) (lf 1400875) (lf 1712209) (lf 15906709713)) (node (lf 87421443301523) (lf 11879702701) (lf 123709622395033) (lf 3547567)) (node (lf 12819095707) (lf 9076653868811560468630) (lf 123710025179345) (lf 3440955)) (node (lf 55528894275589) (lf 11953868503918762827780) (lf 57731273269289) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 99517413499043) (lf 112713432342661) (lf 128108608659625)) (node (lf 3288604689) (lf 10994736881380318601250) (lf 1513262256791060496) (lf 1071986469257216176)) (node (lf 100066162565266) (lf 97318390276241) (lf 6376104027) (lf 3211535)) (node (lf 8191210140627843104918) (lf 11584834533905444192282) (lf 8302034753247350751392) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1884359) (lf 16040960235)) (node (lf 5570207763) (lf 11068532857727317475340) (lf 14295916691) (lf 1859763)) (node (lf 972865490711134356) (lf 3691405331) (lf 1810525) (lf 3195163)) (node (lf 123708011454623) (lf 4362592315) (lf 15504007331) (lf 3539273))) (node (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 8560226109437932765320) (lf 15906726061)) (node (lf 10182981044251920580612) (lf 3154468903) (lf 121510599237781) (lf 208915598770268)) (node (lf 981886983952621714) (lf 169328347856916) (lf 139103322218709) (lf 3457321)) (node (lf 6644080675) (lf 106115691372703) (lf 1062977070778040484) (lf 3359063))) (node (node (node (lf 9731940485) (lf 116561118134336) (lf 9731940485) (lf 9731940485)) (lf 10920940892388331929636) (lf 6241755149) (lf 7449960551)) (node (lf 117110136283269) (lf 26941189365801) (lf 5973385289) (lf 3252619)) (node (lf 6375612447) (lf 11437260579116744491030) (lf 778271) (lf 3473717)) (node (lf 55528357404707) (lf 12953567392) (lf 131407143297191) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 125908377247941) (lf 15638241481)) (node (lf 9731940489) (lf 129205167038635) (lf 15101206729) (lf 811091)) (node (lf 48930482233367) (lf 11879686289) (lf 6107586587) (lf 3457297)) (node (lf 53330676293663) (lf 138001528610971) (lf 1013430876934635680) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 99135164195684672269221896) (lf 16040943787)) (node (lf 10134659219) (lf 130303739125925) (lf 51132995624981) (lf 16577773750)) (node (lf 1269787) (lf 12282405043) (lf 53332555767885) (lf 3326235)) (node (lf 12953329809) (lf 4362592287) (lf 57731139264549) (lf 3260747))) (node (node (node (lf 110511187370117) (lf 98967321215016) (lf 110511187370117) (lf 110511187370117)) (lf 127005875364007) (lf 876621) (lf 16980484325)) (node (lf 12147925139) (lf 91277957943850287122169894) (lf 972894631594852500) (lf 139105000063196)) (node (lf 10403094669) (lf 12148162724) (lf 16980386013) (lf 3309867)) (node (lf 87650737709102135901454371) (lf 864796144030826654) (lf 1062977070777794724) (lf 3490135))) (node (node (node (lf 11610988677) (lf 116561655005256) (lf 11610988677) (lf 11610988677)) (lf 92919941079177) (lf 14832738501) (lf 16040943791)) (node (lf 1677910035) (lf 26941055115281) (lf 5973286937) (lf 3326211)) (node (lf 4228112407) (lf 135802505322647) (lf 14967062686) (lf 3408183)) (node (lf 55528357437477) (lf 1613893) (lf 8781695141208057757862) (lf 3309923)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1026937276964864197) (lf 1049465172316979368)) (node (lf 14026940553) (lf 1053937981860438178) (lf 1008921229187940496) (lf 2056439)) (node (lf 10330573015638421438472) (lf 12953460881) (lf 16846135515) (lf 3277079)) (node (lf 53330676293649) (lf 1126004372998078634) (lf 6778806307) (lf 3211591))) (node (node (node (lf 22541666164741) (lf 3473789) (lf 22541666164741) (lf 22541666164741)) (lf 10846928735012546469922) (lf 99135754527527676485861384) (lf 68726792478765)) (node (lf 1220629) (lf 1062946280693907620) (lf 12544200349672429731860) (lf 16846250171)) (node (lf 12550660251) (lf 12550856883) (lf 12839366271999406669900) (lf 3178789)) (node (lf 123705863905425) (lf 4228341807) (lf 59930162274341) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 1409068) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 1925339) (lf 16980484269)) (node (lf 12147957909) (lf 16040468655) (lf 6375923735) (lf 25636487230)) (node (lf 120957017735316) (lf 12148048020) (lf 16980353229) (lf 3457325)) (node (lf 11476983971) (lf 1441187619047604256) (lf 61029808365607) (lf 3244381))) (node (node (node (lf 1302673) (lf 1867876) (lf 1302673) (lf 1302673)) (lf 1044928033423917192) (lf 14832738445) (lf 16040960209)) (node (lf 3691175955) (lf 11215908654132681342992) (lf 123709622493385) (lf 3482023)) (node (lf 12819112095) (lf 1107989974220161174) (lf 12986944728738600517712) (lf 3522871)) (node (lf 29140078338053) (lf 46734143692805) (lf 1908841) (lf 3424613)))) (node (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 1630279) (lf 7315742763)) (node (lf 1204243) (lf 59926672416811) (lf 5704933395) (lf 2056419)) (node (lf 119307817394327) (lf 3557187619) (lf 14967070875) (lf 3424537)) (node (lf 12953329823) (lf 9224227823600260169882) (lf 15504023779) (lf 3408201))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707747) (lf 119311039013063) (lf 13429720636300764741676)) (node (lf 29138736029701) (lf 1062946280693858444) (lf 119311307530437) (lf 208915598770268)) (node (lf 14698373275) (lf 12550824083) (lf 139103053766869) (lf 3326247)) (node (lf 1335331) (lf 106115691405495) (lf 13134568224772871192612) (lf 3424597))) (node (node (node (lf 900812294115631236) (lf 105565330604086) (lf 900812294115631236) (lf 900812294115631236)) (lf 57727649128487) (lf 6241755205) (lf 130307497500845)) (node (lf 117110136316053) (lf 12819226791) (lf 1540282755513368598) (lf 3162371)) (node (lf 1302559) (lf 1396149973036711974) (lf 794719) (lf 3195187)) (node (lf 24741763391523) (lf 1441187619047604256) (lf 13208364209916567371814) (lf 3408225))) (node (node (lf 1187857) (lf 32438747504683) (lf 53331750395977) (lf 15906709681)) (node (lf 100615582834835) (lf 106114751783081) (lf 123159866671304) (lf 3383707)) (node (lf 14966579355) (lf 1531963) (lf 123709890961617) (lf 3522875)) (node (lf 88255274378863047984037892) (lf 11953940561512800755716) (lf 57731139051561) (lf 3359079))))) (node (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 125908377215173) (lf 15638257865)) (node (lf 5436088337) (lf 102816082665643) (lf 14027432137) (lf 130857723101360)) (node (lf 1253401) (lf 11879686313) (lf 6241869907) (lf 3244303)) (node (lf 1318945) (lf 105015911276699) (lf 1013431976714764448) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 1646665) (lf 15906726115)) (node (lf 1812127763) (lf 11068532859376786243596) (lf 14698569875) (lf 1728691)) (node (lf 972861642219094152) (lf 3959840803) (lf 53332555817045) (lf 3244315)) (node (lf 10805780625) (lf 35738356211743) (lf 15772442787) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 8560262138234951729288) (lf 139104127639781)) (node (lf 10268876947) (lf 7449468971) (lf 119311307415701) (lf 139105000063196)) (node (lf 10805797013) (lf 1387137825643986964) (lf 15101305045) (lf 3522857)) (node (lf 2886000675) (lf 105015911309487) (lf 8707908163813707907236) (lf 3408215))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 10920940888539839889416) (lf 7315496973) (lf 7449927727)) (node (lf 7822230218758660702340) (lf 35737416622125) (lf 5973385241) (lf 3260675)) (node (lf 2080595991) (lf 105015642841255) (lf 123710025195679) (lf 3506485)) (node (lf 55528894275619) (lf 106115624206496) (lf 135805189808295) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 117111747289221) (lf 15638241449)) (node (lf 10805715085) (lf 102816082649251) (lf 123709085524113) (lf 811059)) (node (lf 10330573015638421454868) (lf 106114751733905) (lf 12765570287955625000986) (lf 3178773)) (node (lf 35736342700049) (lf 102816351084699) (lf 1859683) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 99135754491495030974873608) (lf 9224444023324234498218)) (node (lf 10403094675) (lf 130303739125901) (lf 51133264076821) (lf 16980599019)) (node (lf 1270046982769172498) (lf 12550840499) (lf 68725987057749) (lf 3522847)) (node (lf 15100813457) (lf 34638576148527) (lf 59930162520133) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 100066832859176) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704162) (lf 181426532859980) (lf 15906676941)) (node (lf 14295408787) (lf 11879702699) (lf 990909030104334484) (lf 16980476124)) (node (lf 14832328845) (lf 12148162708) (lf 139103053717709) (lf 3326251)) (node (lf 11208532131) (lf 860289795624386718) (lf 1892455) (lf 3539287))) (node (node (node (lf 13758734477) (lf 1638472) (lf 13758734477) (lf 13758734477)) (lf 792726454291169416) (lf 15906480325) (lf 16040911023)) (node (lf 30238650343447) (lf 35737416605713) (lf 53332287332377) (lf 3350935)) (node (lf 6375596055) (lf 135801968320663) (lf 1843297) (lf 3424567)) (node (lf 29139809902597) (lf 46734412161093) (lf 9076843046387410583718) (lf 3342691)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 954875284611965060) (lf 1925227)) (node (lf 11879587985) (lf 1053944579064422562) (lf 1728595) (lf 2023651)) (node (lf 84122774184073) (lf 1466419) (lf 14832853147) (lf 3326231)) (node (lf 10625756950164884619280) (lf 1126004372998078618) (lf 7181492323) (lf 3227975))) (node (node (node (lf 40133852209157) (lf 3506557) (lf 40133852209157) (lf 40133852209157)) (lf 10847144907794660253730) (lf 114912455614661) (lf 68726792429645)) (node (lf 29138736029715) (lf 8707655931444491223180) (lf 12544182333624451366932) (lf 16846119099)) (node (lf 14698143899) (lf 12282388643) (lf 123709890978005) (lf 3227943)) (node (lf 123708011454617) (lf 4228341791) (lf 13134568226422340206660) (lf 3342673))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 15705260236) (lf 15906480301)) (node (lf 14295441557) (lf 11745452199) (lf 1540282755513466950) (lf 25636356158)) (node (lf 120957017735308) (lf 1499191) (lf 9298167940976811344076) (lf 3522861)) (node (lf 12013854883) (lf 175926223028272) (lf 56631493189671) (lf 3277149))) (node (node (node (lf 1433745) (lf 1884262) (lf 1433745) (lf 1433745)) (lf 1044931881915957384) (lf 15906480269) (lf 16040960177)) (node (lf 3691241495) (lf 97318524526761) (lf 123709622493337) (lf 3514795)) (node (lf 14966595743) (lf 1107986125593821334) (lf 12986944728738600517664) (lf 3359035)) (node (lf 55528894341157) (lf 55530236715013) (lf 57731273498697) (lf 3457381)))) (node (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 6912811079) (lf 7449960547)) (node (lf 1543675923) (lf 59926672416805) (lf 745555) (lf 2056403)) (node (lf 119307280507017) (lf 3557187603) (lf 14698569883) (lf 3490073)) (node (lf 15100813471) (lf 1564735) (lf 15772459235) (lf 3424585))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 119310502125705) (lf 13429788191944845393964)) (node (lf 46730922074117) (lf 3288719403) (lf 121510330785989) (lf 25502392428)) (node (lf 120407194820755) (lf 1482805) (lf 14832853205) (lf 3375401)) (node (lf 2617548835) (lf 106115691405487) (lf 13134568226422339960868) (lf 3473749))) (node (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (lf 57727112241161) (lf 7315497029) (lf 139104127393965)) (node (lf 12147925125) (lf 16040452263) (lf 1540282755110715414) (lf 3187075)) (node (lf 2214846491) (lf 1396149973036711958) (lf 6510338079) (lf 3375413)) (node (lf 29139809902627) (lf 175926222913568) (lf 13208337187768711561254) (lf 3440993))) (node (node (lf 2214731789) (lf 32438613270563) (lf 44535388905489) (lf 15906513073)) (node (lf 100615985504407) (lf 11879702697) (lf 119311240331416) (lf 3178761)) (node (lf 12819095703) (lf 1414164371814629418) (lf 123709890896033) (lf 3350935)) (node (lf 95119098552483) (lf 11953940565911115702276) (lf 1621353597059760200) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e42519c0eb0221247e21584d70f8a1e6a3e4c577123e1f22518c6530d8d28be1a288cb096928b628084d08f631ec42274a2b865e0d4a514c22506f5289e08989d707bd27be2c885f9139e27bc2dc4a25822a1d841a24a2386320d82510c5530995287e2a384f509a128762408432925f0ddc1ba82dd125d286e353835294330d4450bc6a70999285634786c314271c842dc4a118b2e16644434a0f8a5e12d2506c3190685282e07780eb112928260f88319068d1eee3dd843110621e724f6c3f313d924ae34884b48e7f1f1439f474592561d12503c6c3132f265c25a4a0581e60d7a501c41f0bbd24ee18482f900f51fde35e872192761fda38ec8270e391bee37d87208e0b1c140394a018ec204524ffc0e3069d05160be814493fb01bc15d46f58dea1d12241c48300e61ecc414870293f709141b949f9912e09aa3a1c8270e8527de109834c93eb08641a949f38c02171244bc8970e851eae3d5844e93e309ec1bf49ef8fe61d024f6c5910b6d15ce2b9810e93bb02c44ee49eb8b761a3425b49e987e624724f3c39f06e5279610785c493c713c4020811493c31a7430885c48faf030425b47ad881a172a0f5c1eb04d51ba63eb844f0dd21eb24efc06f057927760bc81448e3f1f9438f49db8d3a167c44586c693b3102c2e449d7912e1c72378c7630de220cc36149d5851a0aea4e9c31b117d231e0d188c693a308bc1ae49cf8bf208bc13249cd845e17ec13349cb8d621b24236896c91db064c47686be938b14f44e249c981820d2a3e2c83d0f891c3e19a83bd072d031600180c50dba20a438749c7881a13224e2c4a3099d270e2ce84070c0617224e0c215082617224dfc6430d0126f633585a30bd126ee07f807a93730ea41eb48cd919a1dda41dc83b107a1d7a4dbc89b10590bfe17f807a936b19042cf85c29367036c26649b1809a102422349af862a0c0403d47a7812e0b5403d46df8dbe1e9c22749ad86360d0a4d5c4250c16108a4d4c31b0692269e3e086be934b209c41946b18d9e1b2c32186530d61268e30c861f0b6d268624c84d8933f10c4041842a933b030427883450d2212da2eec5910bb9266e44983429333216c0f88874932f20cc3dec8270f7926561d9835e930b26144c9c07b132304d41e48396930b0a1c4c2498f85ba09da4c6c4070b8512e624d852b0971262e09c8906931316842e249878f52113a4c2c3c70729260e196834e830b04d40c246fd8dfa1ddc1c0494185120e6a38bc335026a0f244a046ef8e2e113c37787b0926b0efc49a49818aba1b5a4bfc3970736257e0ba895e85ef0bdc03d497d91c20d3a4bdc55d12f31bf441d86d692ef09041e3837092eb13e406b812292e70a84153861d050925c620384d092df1a8c265496d8d5e1ac6358845692d7123427d858c92d32394416496784ee073c13c4965848201ea4b1c8cb096d258619e833b0015257e16c807a92bb080c13a495b8b3a170a4acc20506a5255e102834c92ab0f7c4a9c9130695254632685c4929f0c1c32a868a929b0c1c13c494b848a09d24a4c6390d7d251e25284cc928b138448e49438d2e17124a0c375127f1a541cb493d854e24a435f493b903620d249cc4070b9124de44985ba926b0f0403d43798d360de2499c23d066e0dc2498c2d3125f05d403d492d84061722495c6f50ec924a641a875590361d5217ec2fd00f51fce41887f2924f08041a6492586620d32491c6550d91248625184ca923f1bc43ef49098d46168448484cc923b126425b491b8e221c9641587248ea720c43a9491981a2241a48bc33301920d3a48ac65b0d91244e44187828e9320ac3a44911865e0d32487c48d0891243627d8872921713e443849098196002a483c4a501651fd641387f4920b0c44341490386221a222eac5d50da91ce640a87389203239c1eb48ff91ca1f6a47ec55d09b123ee44d873e91f30ecc36b476b8ed620f438c48f780e6113c382882b0f5123d61b9837702fe040a25ec6a3097a1722479c547099523c635988ef8aa61b2a476c8a507bd227644e83d68fc71f943f148eb8aee20be41788310fb923a619980d1069d239e36a88d591aa20ea3ffc8270ffd1dd637d877491cb20f441d48e38ffe209c42048e186660cc400548df90821dbe413876e91bb136446dc84111b3209c3e448d782f6148a46ac83d0f011da637d876891a719d42c448d182221d863b088310e35233e31886be903b1a4c360881d119b20f441648cb8dee1d9a464c0cb094a132a463c1b500f5231640e86929187038c1a948c180d20af2385c0730dde1c2a45fc1e9068522f6034809a917707dc1a148b983aa094a45bc6510432171245ac1f1068522ce18d86c3068a1f0644288328def1bdc3e048b186360d12457c499096922b615e82b903a20a5a454c193115122ae45283d891530f64453c6c1114b1e0c451c831105d228625386a8913f16440f6822f0b7217743f887fd907a1ff244ec35d0f02226e41e876a913300140048220912f209c3c24895800601cc370882b0e091b9600186e38dca1b8a449c7651123206c3fb488f86320d123c4c6fb0f11223641887ba911714e42a48456911302d41a948878006113c37188250f5522163788762910720c43b0488187120ae20cfc1af033e01ea43fc609048a09da1d3c0f70abe0e9c43ec4d90d220d7a43dc4070991) (q (ReplayFast.packedGroup 6 0x1d243824b498c0e2d1e35585a5049617aa4f5c7f3111a0fe40f989ea901f0ecc36a42f58eb60bd231ec63d089e203a5a2c49b09652d0e178818f07bd1ba637485349683059c1c04b238b2a2c8a59fc7c509b52c061f58b0107c907ae01a81ea967b04c41c04a8b86ba2a2c1af4b3b831e1bca59cc5a10b952cde2138416966b09ac0df8268966718841414b3180de11e2597c3b106bd2cb60c983d8965719343634b2985da09aa593c0e906e92c9640a87aa964707842dc4b21863a0c7c0f78b1e94530e7c5144b1f8dca2b7258ec03b031e04523f6c2c30da91b7e3d886df0dda1e3419387ed07f92c6e25a845d096d2c660c483a307b12c5e17483a107ad2c560c4816f021d2c4e24d850509692c460b181650dad2c3e52f819895eb158457a4b0d8cc617aa585c8430eb2176a584c72f10812c1e10b8354960b1ac443c4b0383260e9456c88d507b12c061e289ae95ff0c6c54f4afd8f060f5a57dc55d0da52be600380e695ef126c29384b495eb0edc36b49a588062692579c12d0ab2148a578c3a5151d2bbe2dd87fb0ff21da437b83470d221f5a576c3eb07ca0f1449d4aeb93921d844f14ae992260f5a573c0c115cb22c4441878315c70e941ec4ae1883a198c2f44adf83d2255256ec3ab075a1bca56dc5910bf216e232cc6590c8e115a56cc3a513012b5e0f685b895ab0dcc1bb817f15a702b40814ad18f8a1c62567c40b0b852b36196834c9597030c4434ac98da62b1e46d84d6958b149c29687b094eb06540ef81ef14e92b0e3798797084115ce079849909de1d7c3b387c50e3e1bdc2b94ac18b22177a2b9ca810ae612d255fc02502b52af62ac8a80957705ec0c1852295732abc42d4ab790460d1a55ac27f0b320732559c03504cd2ac63b68a04955f03040798824955b127425a4aab86422814554c76f10822602553c8df0da92a96012800a9547037c066800a95432a3c3c18883117d2a7e0608344953b188454dc073102e19a254cc333019a0d3a54bc6550d9d2a563108a9380061d341414a9183b62222547c2eb07ad2a2e1158a8a951b1a543654831875e20c2545c22714152a260208a8781e62a0a542c7730f42136a541c1110e32226c4ca49878b9217142378416927f09fc1bf483d83da09aa418c32104560d72415c69f099520a619a828903fe08f40ec869706ee0dcc07f83c700f60144182826e904f0a245388456904b0c643e883451047220c3b648218d6e148a40fc59f0d51206e029849101351c3e09e86b70e1d205618e831f0dc92046239846f099d1cd635b8735072d202e09a83c90725011e023809a85f30be418487e890031a6c49f47ed8b2a23123f5c33d120d1fa649a807b026a0e4a3f2c33b07351f6634f84cc8fa71a9c26747d186320d7a2f8c31906b917b62f686970be11cd60a1800a83fb1b7437287350f5618dc0fe47cd85721dfe32284568ddb1dfc376474f8efe1d3a39ec77f0e791cb63bf872c889f1f6422740738fb201ca001c7d900051cae3ec872a8e0f205438346e7902a1b9a384c8250e111ebe412880a8e6f209439b4713904a1c4a3cbc8250f2d0cae415832a8f4720ac4c346e190561b823c7c82b0f1d1be641486f88f2720a4408472390521c8a3c5c8290f2505c63c5817080331e2c00c47478f161d1a3abc78b0ead1cbe413872e8f3f209c3cf470d90621c32381c8310e051de641887788f431f943e6475d8fca1e8a045c81b01151bae40d86ea8eb3206c400473390361e82287c83d0a1d0b3641e82cc839b20f40e6469390461a4a397c8210d251c3640f86928b371fb42cd47098fd2166a383c7eb0b35143e3e8850e8e071f4c287444f8f5e113a195c75d06550b363ac82cc839b1ccc0e641718e5e05c2045c70d011501ce38480728df31c0c03946f38e0e01ca00cc6f900311bae379801880071bac00146e78dce000a376c6ed000510a62748428930b0cd44c24945928a242a44fc5f9113d2a062738a809473184c51c49b189f226c24eac64b13a925de19a897692b30cc44ac499586422652521c33112ad22e616b88b885b70b6c5214a81893203cc26c4a7f863e0c740f786e48dc31b840014a7d8ef220c441f4a7b845e099a53cc28b056929de30085e88efb1e2c3be493187021d7c3bbc83d0eed025e04b8930918b20f446242fb861a0bec03d47ef8006166c376877f0fdd29d605d889494e70a241ca4a718d6a0e5245ec0fb094e02ca409c05311791b8e09880030dc61c9a3d4c44f0cd21ea4415881294df13ec246858487130e24159492b92560d12536c47308ea0ae2535c6c114d31f041a54997932e1b02533c3350d6a0a341ca4a658ca21732531c1d70d5129862b2856311ed297e52f8072885315d421484d694bf1c0c414873094bb194410785cc873301dc03a83ce87270e64350839294b70c644e848bd892222f252cc06902a1295e3a28264939f273c3a2834694ab00842e44a538932281a2e3c46d08e6171a528c37506e603fc4b24a4f8ba6135a526c6890d1611cc312845694970f141e1807a942b2854378834294930c6445f4a47861e0bf2522c49909b5269630685c28ec71d8c4d286c0948718b414a4a41842a171251fc1ff05120aca51ec28903b128ee09c815494730c4c02a8276946f0c6c1a4455b893e156c26b4a3580d2069c0ad46dd90521b740014791904a) (ReplayFast.packedGroup 6 0x9da643c9c101c21a8c26740ad894a02b42674c85848a0dda081c0b10205320e1d586670da932060278c7f842a09e2493c331124d31f61d9898098f70fb448e4c7995b20c845844c778cc617b2632cc65107d31d641f8c7391461af2638c4cb01a2002a637c833129131b616c829498d703cc1d98c699552318a630c3391496318403d4c678c4a19ca632c8a31291318e19083b306c93186080837498bf015413c4179832a0f4c1bf81c1057e2252081c1790205317605e80370229316e2d1866b0be531664db86c098af092c1bb4c55824a0074094416991ca1f142b1850f09be1b5c0b480f895df13c42fe8aee98a70014004822298a309c40498274989f085421fc20300150de621f842286e30de41b847ff883e13a42ae87ff0d1a2b22498c31b12620d0a329c653189b190c22b4c4b85b20b740ec492584122492624c4a7015e148a1a3c1f1063e02dc1a34b538b262d4a4ddca1312911e3635589ba87f71b743c683fa988f04ac0b98126988b091413b812b024e05cc17f4c4383ce1b92620c60112b530fe0f885be96c318045b04a318aaa28c214bc2bd0566191414b4c37835a30da61ec31104e130ee33585a30bd530e618389de986f067403d447582aa054423a807093cb167432889e4986b11c420b4c3383520faa041c083010215e25aacb5509ad30c64b486d4985f0c1c3414c2d85ba0f8a615c1e317dd30a631a86be984f064c1ef4c258a5e13bc49548d189ce03cc18c80c111a22a7a611c319140a1db43b788a310821afc36086d70daa141423186190dd130861cf83e2983f199447b4c1d8aca1b5a60dc22b044e225260cc30b0ca2170c2e2868b043611a420b4b978bf61f2e07984ed083e1f2c26d86910d1a0d845cb85de8f971f3c3e587750eb20d8434785de982f14445264c158326260408986fb108d304e34884da91ff1b5c47f857683c318cc0f0888698231b5446f8362981f03cc20f8a44981b038c4794c0b84d223ec1b14c098222301e05c80bf0dc1301629588f6980708bc1d483190be2095c3b68839108e220c35f86c10daa1b5c5b688bf1803118c33285050c79095e18c87890ed21dd412b83d6954f17bc2f482250cc62a9c2f84bff91461d025fac55b17ea1b025fec59d0b42094a5fdc5290d812fe636086bf08c614a43d5425786ba095c1a14bf7832a0f7a5fac8a30f8d2806500834a97e70d2c1a18bf1817a20525f7c7050de61b8440a80b706892f5e0d6819d14962f5a495c0c10d8220e441987690f7a24aa577c3f315dd2fb611285e297d720cc35f483583e220d42df4be987560eb447b4a7f869629fc1a24a0f8932030450748eb91d61b025f3c7690685275e1ec89d7022520be41786c097cb0074014827497c70b841e54be18c661afa5b9cb730869238e4b486be8bc3238c2f04bdf813e03e25eec0dd04322ec25edc5250d8122ae35f83a911552f662c88b8497af24ec1f14bd588da106a46ec37306ee0e7c07488dd0db12f165e285c297a7239457d4bd18932135a054c0a901f12f3e06a834e979b168c3544bcb81b613340108126979310244d94b2d81e613ac502869109b12bae0608aea85ab1a2c34082d50ce52b6e0f88ada92f72cb44bd8780978f107426e4bc5805a105a12cc5f70b2209625b6c31911691cce061889484b31f1c3e587f30e661d642dd843104b2177a3ffc5db0ffe210457d42fd978a2db4525819d05fa0f8a5e2c1ad061e0faa5e1c6af0d911dae1b0876b02212f0624c84b509ae22343e34bbf81822092577c0c115dd2ef6462875e9777168410489389007107c40149cb8c9a1b244e5869d0b851f8639987e09773081c10d800a97630d4450c833306622ec25dbc59d0bdd27e64fc83de976b1a9c26549518c1e25425d9c4f909992ec6209800a975f1cbc4194bad831a0f625d5c8cb06892ea6243847886270b5c1894ba783f60d1a539c33b14e52e9619e8139072d2dd65028b7515010c4e0ea829485ff0c4c17f4ba386320ea41af4ba1841624424cec883111a2672577c1f115de1a3c3468963068d2bbe0f88aee973f12342254b9d89ee1a9c5cdc5471733035c2654b978eb21dc23ecc7d908da20aa4ddca4b06e60dd412689ba972b127c250888697270a4c0ec4b91866e0ce40054b8f81e203b444a432586460c9437048038bf6200c347868d13a22dd426b4803845e177c40288030eea1e844e8869109ad2e3620385c917171a8c2664b8989de1f245404b8786160f9a5c2cad70c7220d644888350d7d2b863e288e509ae2b843694b8386160faa56bc63915ad2e0616f824e96ff16dc34684b296fb168445b4b7b8702029c5bcc37f07021874098872d0f612dde24d852b16cb2d943604b758f421dca5b8c4e70a5e1af44168833106e1f143de87e316e12476273891c96e71ccc3df48af89ce22ba5b8c52f0932157450784d9021215da555c3b315552dbe3cf883296db292c1f24b6b816a12da5b4c4ef141d22a629788a887630ec41d786f296cf11c40ad4b6590661ef42594b6385d623b25b0c59d116d2d7e24e84b68747156436b415f8746057c1ec4b5d864e16543864329865212743864b5b85920b0c132415f82be0e025acc16102212d5e16187a8847308e41334b2f864203bc5974b558d1a177a5a9c7ab0b2a1b925a8c12d02a92d3e17483ab07ad2d36036815a9697))) (q (ReplayFast.packedGroup 6 0x2f5e20484d095db2f5c5764d55844a0e7c1b84d53839e093a65bc4f1196d354629284d09a9f18c42e24c2b83ea30aa6a6c59d0ca22632536c06f056629b4014815a881f038420784d09a9718dc3744d498d6a351e35b84569a8b132401584ca8a9f14f42a784569a87146c3544d418ec60d0a668c5a30d6a334269fc6af0c952fae3188bea9a7b18c42a64d3b8816002a69cc4f110dd1ca639481309a6f21c42a988789a6b1acc3664d338caa1b32698c32d13ed1e663768798991702dc05e86ec8b7317cc2fa858f191616e2697c41f09ad34b64ce883e9a5701b40ac49cf8f12273a694c4fb00b9116e22d88f683a307441cb4d2783520f82692c0d51305348e104821d1a4312940054d17865e27fa3b0c1110ec2282268ac1d5049d343e53086d29a1703a426e4d0183d20d2a2a6c54d0d9d33ee1978bce95fb086451549cf873e0f5a4abc22f06c525061058354914b0c8467d486981c6260a433c3bd07c9217617788f690af0c641d4835c90a3183c1098c3c909f0bac0f482a2909b26e445286be90171de43b647e58aaa1bfe2a084568b4f3274659807a871b0aec003807b026a11d217bc3d7114a252215dc33b12ae2ba442d41ff8512202c3f282890b4e07fc17c885683ff1f9414485a710ba219c04b838d03fe0bdc15d81350dfd0e3642e85a705121f941c68867012e0b8c1cf8851109e0bec32b81350576054410280b5109a0f5c489888e90cf0a2442b485d8fca0a242d38393026a0bec42b438d851234541c68d010725215e32b82b8871b1f9414485a7071a195c15d438d812e0b8c1cf8cd7000e250414485a71a1e076c1028d0b071a055c0a88525016a2bf442b886710d2217418c89ce95fb325457e4d01826a0bea3f2c00712820a242d384570fca04d4680800712821dfa574cd170b4e0a2400389411a161f3435a82e305f6115c09a865707260aec1cf809703b6054405a886b15d20d2a44ec2e3044a227268fc2891017202c17d8d14896312c43604d15800e25041448d149a3b1aac68dc24b06e5346641f86d49a2f001c4a0828905f234562d387cc9a271d840874cd79a161acc43c46ff88e6055a36ec6dd0dfd28fe060884a904f03cc42545a7800e250403785a7104d0c1611f8cd685ef28fc18282f69a23151c2c24d0f840e340c15d4d0d82f6025c169807b012604aa685c33b05120e541cd817b0b4e001c4a08d0a98970a2400389411896209c1c9806f026a342e17d87cc8f5b081c32e87ac9897312c2d380971a1605ec17d4d0b8512001c4a081570fca34262a884569a0719246814c4b8b4e0a2400389410f99169e144800712820cec037806908ae24d42d387e50d6a05ec4c283cd18960b84158862e9a0f053426747cd8572195c3e64d05840a230a681c65d08ad340617d82b899ff0f5c4898b6c943b00fc50e4cfd82aa0564047807099f70ecc1ae4cf9865e0d3a4a0c13d0d6e25844a049eb817e27aa556c0b9155933de1df839299eb18346654cf38432230a678c81517f133be0fa881498df22146374ced8c7207b449e4ceb8dae0b2c3694ce98d6a339e1df829107291bf609686fc99cb0fcc5bf47e58d6a1f92671c6390d85338632085c499bf1adc09e839694e318ac5384cdd92f21e0266dc76917e533665f086bf0d8218dc29488f691cf239c1ec43cb993a0dcc0ec82d90795297e0f781df0dc9065e52f819699af0cec2d281ff1479335664984ca907b17f441e4a918f861fec54884b6961b08945864cd38cae1dfa668c28d0c8a19ac3174ccf8d6a18ac1ce4ccd827a2082665c6a30b852e2e5c585c29993263420384f917152e4e34d8bce8907169c5c944298a5e1b0441688e515f6138c3e284990aba20cc3de84b3106e1f8c2148981059626840b685770aea021c22c848282d3127c0b44c458c1231124f2c60113c9209e19d8826870b0c9c1c24c0f89ca303a61cc6571871283e2778a0e956b0c9c55a4a798c9229e239ac6b70e6927b62fb89ec9903184464049f38b3a27ca5c9c33b1725269632789a488f313dc23c4c418c9a310253cc20714f10e1613f83848fdf186c3f743a187ae0f7c1d081950de5331e27d8b9e956f0c640608ab706c1331650287750d25330e288856c9983139420f84990b2217dc1f985bb0fe21fe43e2875d0dee136c21884b701d200c405a8126997f0a341cd400f801e031265ec4070999192e32586c8972f08bc5cb4cbb807e00e444a4c6d8a6e150c22b4b9b87ee07ec2dd44798d322e6a154c5910bee16e2033c067005a007c15482ad072e026c0a5847883a30efc1cd81d105291cd60a1833d0012001422a873518da0e6a5dbc2450d562eda62fc30f18bd32e6070800a996f03041f984b6996b0ef419a8372976f18145db4c5198a2016c13a4cb3866a09041e38372996316940054b7396e612ca657c5550d9d2b062fb8ac0995b12942674cab87da1722654c4810af1329e09c8158994b00b43e94a038bee16445014ca397c22fe2650c4810869327e1f883f7110d32761bb817f06e5319e3458c670d112dfe36188330f7a1fd45bf4c9b83ee0d2264cc06502a1286e2528a1b192f0804108800a992b228c36047eb82721faa643c9c10826321c2cf8c938aa2324629f8456991f133426583ed0a4a1fdc2db4c8d899a132c236841895232a442dd4c8b83b60d42644c271003e) (q (ReplayFast.packedGroup 6 0x996692886b04ca21ca389c5970cca1c3468c4467977a26b2132c26510b509661f9825884cb01942338d1b1216138443b885310e221e443785fb0ffe157420f866504ca218c56c8847107e21143b488a30f4226b44588bf91b621372132c10706ae138442988770bf6107c3ff86650e26215406b826513161a546b687528e27157417581e917b60eb439f84d709ba1a4425080f906861c4c442883317f11cfe0f487cf0f8e1da43a388a3117e09ac6ce8bf884cb035c4c5833510ee107c2ae88530bf613845bd875310aa0bac0f48bdb073e0dd41b980e9044a137439f82648ea707fc005806d02a2056c09a813d0aa20bec3e68703851a115a233c85308ce1c0c43183a506362b6442387890efa2b8c1c08187025a242c35d84fd1a6e035c0aa470392161b3647884fc88cf36842338863074a0c6c5e6446789321574032887709c20d5c08383350d66371442a8bdb073e2e941cb839504f61c0c23380a9001a36ec0054467825a07a4175875311060a84427834b002218c405a846702961b32381c2eb108e23945b340a98aba2f6c1d583ad05d612643c187c707be26840ca89e715ba1c2c389881501522f7c5628a2e88cf07a4175855d0ea6220c150884f117e017c233831d063e056c57d86ed0a4a199438187b097b70bac5ed4dc58d6636326e1ca3500f537061eb83d905e2065a6dfc71501f136f60408196962f0c6c5718b1702be065c1d2808507ad36ee359839505261f943654db9878e0dc416b839494b304e452c807a9b6f15040aa4db585d60f7a5a5cb4b050536ce2ae82450d562604369839f0cc60dcc3528d6a9b63027c52f4daf83d222fc614834b1b5b0c7418f8aca8153239457d89810c3e0eb405488c4975b0eb45d64dab8aba2f4269ac65f1a6936a618f80f89b4b11b46d24d99935a22c41eb81ef1b3129d653a88b09b4f05e41eb4da59882193420b802d13e5017603a81750242007c02e4da38192036400540659a4a01926d0c4ab09f9346e214887898af15744c088db13411c8639085be80cb019462b84f9023f108c12286ab0c1217bc3528377193a047c6bd4c5789fa015c6bd80ff0336315c09048978f522d3c44b8b5a99e333ac3d486d297ef244c4d64bcd95b2211c3c487690efa2b8c1eb88b1135a02ec061817896f704745bd44a98d660cd435582bb130a35f403481a7146a05442a08555027212a45e6845697b733741eb4b5193020f6441f818711462f6c0ad49cf985233c230ec1e905d62d3c1eb83df075a065438586f3103220541a1875f110a239441986d3185219a2032c0650232315a032c85b10d6214c439861d10f201942a988f110c60c6c1d28ad9108e1e243be8ae30702061c5a8473389463332032c85b10d6214c439887109320194431831b15b2211c41f87890ed21df43868b4f15c622c41a1815f038a065405d873280cb13f4439886b10a61574438861d10f21acc4e780651b1a2152032c8710aba1384175806501d226843e787c516cf1e245fb89e680cb001430e88790d660cd43558b7b132601940ad87e50a8212a45e649cf963e273c42a4b1f8576261400581a700d22ba609c8150939f1aac27082eb15d203a407e89a11a36273c3e74ae9866a1aac5bd899300a604824f3c1e905d61d7c3c088bf06960f5c051c0a3063a030c58f461d8852242c438886f0846279c431831b074a2b64423883f0f121da43be88a315e20d0c1bf86c10d7e07c430e85290a6218f24f3c98b13ce002c19a86ab1b42047408f8b671b4621540368ae89b470bac0f48d9f10ea16746d186a9004a12ec0ad4d9f83d217f46cf4da38b3a104c2e5802f0c62017c49e4da1866a1aac5bd8b6713260194574c15b0976154429f86a90b46115a4f3c3350d5616941258ae90be6215433182eb13ce24024c5c33501fa262a6cfcb850c721a3c6ac4b678d3e1ad435b84570aa22d9c2674d9d8072205262bc6ab018e034c5c88c5695bf0bac56f4d9b8a5e1b0441c8769105a23941a1834b01460c7406186e10dca1c1456e85610dad366605d81789327264c355824d078e0dea62bcc5700152dee0d3892e96832d045bd4d9786a208446464d8b924e0d3c6c5834c979b1abc5e64d778b4a35da6cac01f005a11126c9c0d101ca002a6c8c431133e010a6c7c02b0b9101160698045034e048a6c6c813130935c61228d7117220dda4d9c4131365362e014800a9b130c543454a1394261afa68dcb911a36002a10dc4130436172a00dc01b0241361e0d981a100f536160108c8c985f18246174cd399a621522e3c64f0c82115a202c40508ad11a62e68021082e171c23485849b07069c03d4d81814203126bfc1211afb034c063800a9af70bfc43f4c5586ee0dc462a8b9090270c340d388129af302643414d77849617ba4aec23d12b935ce0228d7290db138c274886c9aeb01140954179831a05e26b9c1a7025535c6025824506e20ddc6b48be5012e048262ac04b18aa049c04b802904dd28a61eb8a2904c52d5e30c8b56973314945cc4c77844a107463b4d6f97c22d5a6b6c1a7130935ae2f989ab0bd532e60678cb89ad309146448b908873132c21c84ce9acf224c2de4d659ac217220b9c15502b205cc04781ba9ac714c435e4d61881a115a6afc5a10d5135764d284569ab70c542488a4c881f15442074d59934e0d0a6abc53908ad) (ReplayFast.packedGroup 6 0x26440948db91b050dae06d800a8693259c005421580020dac10a8065008a216c02b843f10ee21c42c8849906921f66431831b16122b621a4c33519661acc4c8807b034e0d221b5c001042a01941b5806500890dae42d886d10ee21bc438871719820cd465986b303b607dc4c882ff10aa01ec32a88c0842b0004032821510ea015c21f861112ba002c0698c4706d510fe07e80c7024d085643a806500021f6410a88bf01ae154c64384cb12de129421f8950917f21dc436871790de21c438b88628fb3183c00047538d661d2632686c8842b183c19a8cb30d66264403d82ff00a2069c4b38279025208544a2461d935a1d7c44287770f0a2c5a26fc2eb129218e449e82f710720eb41d5878907be01fc0cb44678636119a254c6f716d5025e3e28d0b012d07fe34f86b519a9065666e83d8800321cc000886a831b09ec0ec404581ae154c008c82b0d95000669281ff10a60114255885b020e000443183a50636260442387690efa0d0c458838103be07bc6c0400181ae12ac032810706fa262c47888790aba000442a8c4b001601b4008839f130223545a8401181ae262c625800b081e1f645338c911469000643b8bdb075a0eac0c6800d001600043c087830f0a239444187430da6003c33185f5168d00060f482eb1b6a06543828749000220e46148932800300043b4875700220d2a0c6c1e90c3a1e0c44188a3139e0d0a022c8711a3621c4429885b03fe21dc02280b501a6031c5c8800b1a3a0e7c05488551a3e218c18d8ae51162242c0c681950ebe221442387770f0a1b541bf8b4f153902a60f48953151d0116438885310b625dc429885b03fe21dc03283350d6615740228b1f10aa2f6c1cf8ba51a3a002a022c87109c615743598335001a02a43c087c5134203a40228992815321c42718357020e137c25488551b6a02a40ca888315ba205445f44df951e12a442a41ff90e621ac0ff875310a6035c4c184de928b03f400544df90c6019456c88470f1212ac5718945030e21e409280e909bd1d4e0ff80d7066a07fc032896510f20d3c3a94a4f8b2217e456b49e7880e1834221475390b6214c083898b0ea6061c0cd81a700f60f1c4f384e910de1f6442a8db50f06228c35f89490c62246c43a47d9930a299c35b87d908ad279e2ae84ab11d61494415898510aa07a46da87810f061e143e288e511061d0c3698343001e1a44527475390a612ac083812501d2137c3a9496591e207fe0ff8965016a218c56c88470ed20354458885a83ff25942e78d2510e2214c0ff885a92cb259468d887092cb25944c1885a92cb2594429887112ef23fc431496590e2019419a86b310a626442ae84e312ca03a44d087cf0f8a1e244bb8855130a35cc58f49779b6a06544f34965866a049c0928db9012201ea4a2c86310e21aec69b882b15b2211c3c48af11a6621523a9c55d0da6216c43888530b9e25943c087830f0a1d4c3e288830e86251442a44df8aba20fc42287f311461e84360852509a20fb426f8875133216442fc85ba89bf101c5cc886f092e107c26f496590b6157443888530b9e1b4c332875310aa2594499c9491265259641688390f8a1da43a38945917e003c34885d309bd0046008897292672eb45a786c10d7e14c4294863d11ee06546da491b8c1a3322044c0890af1003e17581e9117e09ac1a5831d063e003a0ffc335016a034c063800b03fe21540f4834b110a1e145478b4f073e246c6dd8878923714bc36088390f1207a46da81951b35242e18d87890ed21df46cc83d891ff2b6442387890ed22b8c5a78bad14ea26b2370c71104521b82427c72f0ef5206e5fb8ae28e2f2b6420f88450f4236aa032c06510e51b361ec83d7010a0b9c0cb436b85fe320204bc8e5012d099600980c4823b10a4438406580ca09944c189271b450196032886a812f1f143fe84d70d1a1b5c6aa85de80cb0194270809710b621dc485886f083e157408e80e909ba1f1c3e288d911461f6c4208ad910c61b3443c86bf0d821b5c3698c8308c614a41d6836a823b21c42ae806510ee242c437841f04ca138438b8879059e211c41f88450efa228c3d086bf0d8213742ad84d708c61a4408e8863074a2d0208ec0d7023225dc08e83c900f50b3e06b855d15b21b5c16788628e2f21c40328877121621bc20f87168bc70b042f147178aba13841ab810711e2218c1d28ad90636211c422877d0f420e0426e855b014e059c098891b01f10dae33288f7032a32a2167c39f02390a4633286ee823b046438b88fe823301440d38120812f346c13284e11b42015c04b80e901fa03fc08c811d0aba268446c884115b2218c19a86b3069201ec12083c7072a0a3c1678291001609bc3f28abe8693015c30982ff1036259c5528278812f09946d0805700ca1384427885b10ee126404b8121016a031c069800b12660e7c1b5886306362b6462b8847107e1da43be888d0e1a0d241c0894515ee2c6c053801714210dae499823d12ee0f2451c807a812f015c0d3819b11fe01ec1b5809712ee09dc431861106362b6443a883f0b221c32427c2651b42015c03284e110ee157424c8965062e0ce419b83351722218c00680d3074a2b6462b884f108e20fc29685270efa1c341c080a7142125961bb8b7b047a35fa47fc96506e1213e005886300960e94090818711fd1cfe43880dd1305)))) (q (q (ReplayFast.packedGroup 6 0x1b541ec8b4f16861afc36081890e0a118c30c852b0f45227601a8114912b11b40ac4865910632541a2852b1649217e5958da51881216654f8cef13911e9e18f87a688bb117423185be8de318e437848038d3e1adc35a89448fd7101c4e18d2309991c0e05d8bab02f11b6649b8a0c8d9b00fc60d460b8c7222aa296c3a91136239429687d109a61b5a2eaca7d06fd154e18c83a90e2614b43af8781105a283444785270d7e1b0400980bb0a5614cc0fe8a11037e1a4c3ba88568a5b0c641d4889b11ca23142ea88568a4f0ea41ec86cd02c22c4446f8ba281930ccc064835084eb08440258279113a09d2000c00110e5011663788ba800321ac02283a1000110161098bb08417107c063c60510ed0006063800110b612ac08388610752082a132c3510426365a063c0c7008a09941d0885884cb031c432800110be0ea4083820b8632260442387690eea223c1a1835d04ca2e8a063c0c71a3505d642d820b024f03541aa40c790e221ac02283a110b6154c1d48127008a000418c855d09c612644d580f501ee03a40ba88550c1621d427e86d90ebe1e043dc87db0e0614942968527018e10144314703896a12cc2bb80b507e6061c437805702451b662ae8553075225e20bac4e30aba0ea4381889b0f8a23940ba88571b561b642ec84158c1221da202cb53109e1faa063c60b0d76101466b80c70016012c10680d300da00bc69a841489fb030c1fc896309f91fae5718da713591e9e05d895089fb030c5d34127824e011442d83a181aa2a6464b8354824f21c4093886a82f302ec5af4127824e154c18c804500020ea427e8499135603d407b860b10ea10144318c7915b21e9c2ca884703f61b943c4877d074205e4571440580ae1aec66b80c70016083403689d50fca200c09e80d3080a00ba3d3c9ad10762b62305c65b0d9e1f943578914824f21c42a9804510aa21ac27083a909fa15744d580f701ea1c0c44d87c511ca05d442b8dab0db2182c09347038ebe1e044478a0d07ae030c0f182ef05ce22520bac55d0752226c3e288e502ea215c6d586d9024f176443b4105988e04140934045808a21ca1d3c84510861e843ac84e90bf6107c5aa4045808a21aa132c1bf01ea09921b9cc4b01ae1a9c34f84a3094a0dcc005840f00da115c146839b1a1a22041598631005a354435e437398961a9c34f84a3094a002c1ca840f0e0501161b980010f4e0114429886110f2216c1d489810aba211c41f87890eea228c1d48a8f10aa03741d3887716c221d467d8863175a254a1d3c22f13a2255c4c9831701d2218c4618d05042e1fac005404586e60e9c0224a218a7a35823d3c85300021e9c43049cf881617324d5caa90fa105d6271889b0f8a23940ba40d981b22c1a4c9c8a511be1b5a4c8c76d11062db2450c33d11411bfe1d48257108e1b5a2aac5550d61150651886cb0d92150462641758be236ac63b86d8818f1acc063833d02722e941cd828d050e05d40a8815500de1bfa4bbc33d027232fc22b4951893a28ba2eec22f0bb91d6e11788a485e701cc3ad82f292470db41a948ff924621e2401c0d31a55154e0008860874f21cc43588ff0002154c42984f909c2254443083a90aba21bc43c8803130221dc423883f108a1e243ba88a30f422a3c1d3885516c221d44a989659a2e218a4a9c83113720bc466c455391fe154c4a988528aa7154c4ff86a10d95254e000895190c2216c3d3c3a90f4d25166b084ce927b009c20c493385d60bda47fc37310e51d4e231850516a50dce429886b00020dcc47f80d506aa0d3c19788e110c6085c56c875310a923fe435887110b6157421488ff17b621e4431892310a91e663cc842092471acc491417582ea0f322aac55512d9242e43b88dd8bf621ba45fc37f10c521b609e8db68fb317bc2f481cf17011e9e12b88471301022604280888ea7235454747178cc61b8611285ec887f04e45d2869f01650dce1d4886086db0874104800a8693323401684cc859f284407c86e10bbd00066928000842b138c43841a78bee21ba032c2130c1e0d4406c8986800321cc43582150002019443c81a70d56091462a80ff085236cc438883f11461b0429280d709a225bc6b582cf1356108c21d82770f4e04aa167c6090bdd069e43b842510f210a443882cf01fa03fc0d384e90691069e43c82cf01d210a443880d70aba069c34c8b990d8223ac41681870f8a04ac26e8057083e21ba0d3c879059e03a4214887101ae15740d3812b0096014402b8b9110de294420f839f09ba236c4c041a790f20b3c07f80fd01d210a4438855d034e01ec659886315b221143d084dd083e0d261a4886e859f10a44388119059e1a6441f8b991929046606b8127024a04640258b91125d085643580650002085435582450d76315407480fd01fe0db44388d3701ae242c478896f0d4e35ac5f1837286db157412286ab0932138c26c88d910822b6443183350b4e237402881a70cc604ac6b580d319610d2602b861305fe26c41a44215842a1a640008065121610fc38b885b10ee21c42c884990fb2015c34a869b117e0db436586c914e21f9238bc86d10ee21bc438855d0bee107c1f98499012e1ee42598525151910fe212800100ca1c5c02b843f10ea1844223895d1a751c5e03282150d32242c436887710ea1d4c38b490b81ae288245fc6950d36) (q (ReplayFast.packedGroup 6 0x290447088750c1e09d21e6c4ab07992d46190822f13a2264c44d8b5099ff2194605854b0a76115a677c86504090f361e6886e99bb337442d43cd94820f3266ecd251095335e31b85b699ab0e944318c4990b633ec42543cd80ca21d216cc33d02722e941cd82d9051a067c1e6815710ca060c0378c4908ad321642d885315be2152355c6ab1909332629288ae9963214c4938ca995322a8c53e8354993b239436a4c9786a6363c4c34c818576302e6be8c0a92af0c844ab88a498f7239463cc16b0dad31de39a836c82eb05d442a416587b20f5c042816481170b9c04546058d5618122d3c3350b4d308e2718daa982b2abc61143cb89d6305219bc33707952fd62948bf4823f13ec08f49938766264a02ec17f00b918163028d7098eb0bac4804703863e1c0a2eec5f90bb910fe19e843e9317033c4c54bc989f22f22637c6011a991eb62d087ac98af1aac6bb4c4d8662341249ec47112790b5e16b8d1498971aac43b40bb8176311e18f8344958313ec5604c118d8214944148b151afa0f1c1e48dc2981f005c48e4b15866a1b0429281ab14ce337c607845696272c5458988f6961b0aec66f8395174a0a1c146800b033e115c0368b0c928321544c289409583015c5604c0f80de35f40ad4c0b82b63026036800a980b2d0c60286c097ef216c42a8863130a2bf25e6c5330c6e1af258fc6d507da34b2572cc290f461eac42c875f110a23943c28c8314620f62534c94903ee29a254fc3a912f21e043c1889b11ca228c64a83630daa2f842998b1e92f30ea44dc83d912f22f32398c63915c91c8e09887230e6128c60c48a3093d30c6454f473789ca27a211ac73704692b96455818915c91ed63da84848cbf152432f86ce95370ea44c8c99114b500fe175883d07aa00fc0b0819682df2db43af889b10ae08ac1d48cff0dae1b54178816f15352f9641688390f8a23943c48a8b19061b541ec8665031e29825f1c7c30f7a1da44198a9f13921afc4a48be1063a0c7c0fd81fc979b063c1794bad8932154a5d5c1f11392221448a878510660eac1d6850f16862f842998c04974f20b441c88e50f121b5c5a18b4f0aca1bca5cccd410d821a3c41987f50b752e0618c82570d252cce0548aa1185236b2572c0f307520bdc4a4897905de20b4379889b0e6e28141b18323046d0e0e1d48c0f0f9e1f1c46c8789114621041eb83d90d7e1b0436b86d51906021430c8ae486571b94371874b07060b1c59941c98f4a211c21884d50dad070e3c4874716862d3c382832b038607241334b7b8e1a20743978783107e14cc41983d71ade1b5258fc2c90f5121f6079804105d62a3c4268c0b163e1e0431d86350456226c3e28a6110f907ae3a382eb03d61e2437d874716862cd43828b8f18112dae10b8a2a96cf29ac22dc0410f021e6c4168b4316322d3c21a86c117c2116a0b2c165032d2cee0c48b3a96bf1f0c41c86bf0c6231ec4ad412f8f1204ba3c3c3a90d7e22ac426882d106606240c782e9113623943fa870b0e0a1e1c36a881907f207cc334861f0b792c96506891316492c86416883911ca1e2459286d694d70c8444d877711ca20c41c086d50dae142c3d4495786fe071c11b486582722d540aa4269808209a225cc0c10a5629ac060852b0d8220e441987690f7a2a7c25c80171029143e3608c9510721e0c097c76916862a7c59089c881570eb41d583a5018221940c78be90e0a14ac24d87250d8220b441c850f0ed204bc0558a9e90cb0f7c4aa878303de2192086c3a916d62d3c1ec8b43031204345b3882d0d7e1b0429988f70c321b54423877516bd0436295849b0d8220b444d8957021a04244cb4b6b8f022d9e44d8b5f81e6255a5aac53b0a9625de4bb86b508ad2d463c08b25969e0f640b28dc0963f063c01e8a26961b152c0ad4b09865a084c1a8860f020e109c1bb823d15450dde5f28c50822f091430486ab17ca2e441bb8c9d022e35ea57bc6b10a9214e422b865317852b46463812b024a014407d807a958306ac06a812a9483252431c88330fea27b24edc04b00151ce62c8841f09320d5c3fe88e5118a2b445608c83063a1c5439c8234882f21dc21385f50bee21d43268af713b6290420b845309120b5257bc60f0c9a276c2e146ef8a661bba572c53314c12b4624c83570f8a025c4628a450aca36a2102c217040a002a390c9490c7207b4390490f8c26243a562c4fb157f015c552c613091a1094224406584260d446d185a100c92a762fd8852951b1afc41987f513da21d2545c49909ca34ba53ecc9710a529465288051036a04aa4fdc6ab13f500ae00e802b173d29d61eb8ab1053b1de4451837f053a1afa518c18f0e09275644d88e5114a2c3436a4989841226220b9c13902e6329c059806f0d3e129c4bb49ab92a221ca013c027082d26164a9885492f30b041618c1092c71a2434586630c6231d436a48db91b61b5a44ec0bf113917962f2868492a70aec55149518a82346a476c27b054521765228ad102211fb616082f28f0f0c945454701952e34fc3f245558fda0bca2a0c5550a8115c601f826a811730a442e40838106044a031c19317e60d2c3808add017a2d0c178803b0f021e0c3c388ed11ca228c3608bf90a6230a430c80630da615c4045494583e207a431e4937914630a443248c1930a0c3446049158ebe221447287851066) (ReplayFast.packedGroup 6 0xbfc29c81a312d5047e008885b07a2212c000811b005621dc01f88530c1221d408f81f710aa19544a78c2f091219ac0b0411f9096004442d83d1000221c4015803f10a6010c43083a910ea21bc1f9811b10ee1824427875f0ece226c37b85f1044a057408f858f0d1a21bc21184e50bda17bc25981230d2a149433a86c6823f21c443a886f07e6047a0aec01110b621c442583d1000200ac01f8853008621841d4811b109e1d7c44d85f1044a1d9c37b88e510ea21bc1f988770c12138421184990bda12cc331866f0a4a231c08f858f0bde1b6c34a855911a61b1a08fc01110b6212c1e880010236213c3b2889110ea34f42de404390ee18246258117023e0914622804318a9046e438802b10ee00fc429860910ea004442d83d11096000443c811b10c20ea418c815d03b607dc42a8307046e18c42d881fd0b6a21bc0b68057091a243c2f28272846f0c641d486bf109a22ac4168833010a226c47285f116220b0411b41fd90e221d401588791096004442d83d1000200fc429811b10c20ea418c83f3093213945bb8b7a82db004442d81fb09c21c0c5bb849916f616c42d68b530a662dfa08dc877022e047c6228057023505761d48319141a35043af88850a5614cc44d88e50f0a20cc2f886d513722f8416087a8823721dc6258117048a0574622811b18a9057643b8609022e047c62281250087012c07e842318ae002a01fc02b10ee21d4008885b07a2212c00081f1008621e442788850f0a00fc43784fb091a181c09186810ca6195429c885512d6061c6da41238cd619bc463888b0b1900fe008885b10960f44000887110ea07c40218879109e22143c2876511221bd43af8777113600ac43b856f0bfa0fcc2df842b0c621a3c2c98595024621841d485f1174608ac01f885502da218c1c0837f014e059c30f412390ea004442d884b07a2000443885fd008621e40f883f30856213c3b288910ece1bdc3af87c506ae048c0ae416d99a2197c0b0cd570d9d05762ca85930d1a1a3c1f985bf1096139439b8703096613f437286e70a4a11743a987ab0e2a26840d5850317be161c0ae856c8247212c2fe887903e20fcc21585950b261a34347884f0eca22442df88850f0a1d9c37b875f0f8a138438184b7096613f437286e708ba1d4c4068715134218fc5ef82eb02da05841ea40438022216c43a81f1005621dc1e8884b000215bc30e84df0356218c42a8cd1057635f467f402b90ea004442d83d1109600042e785910e7e07f443c804310c21b6420b80570c2612345cf894f07da21540fb8a0d0ebe1d9444d8891174616f407486310d020b54229866d0836231c0158122882f004442d884b10e2173c2c8873f07a2105c00046d987a2000443884fb082f21bc20b83f30db207dc42a86550a99010e1e8884b000207f443c88750e7e173c562804310961cfc12a85cf002221c442d83d1000221bc20b83f31982139420f873903f6079c3cd87b91b2205e436e404390961cfc12a85910b9e0044438885b07a2000427084fb10de105c1f9841f0e721e6c3dc87f10862267c0bc8b9b0b76010c0f386dc885716ec449884e83fb21d439f825510e2004442d83d1109600042b781fd175a21820fec8750e7e173c43883d1109600042158abf1096004442d825510ea21bc1f98a8d148218cc66084e503f6079c3818b7703f910ae42588750e7e004442d825510e20f44000856f09c213ec43785f707e62a3439c841f16ee18dc319879b0856267c3d187b48e7f004442d88530e7e2a6c430473f9096004442d83d10002214c0f885f90b221cfc43c884f0eca224456d863107a2212c2a68000909f26b41a58863016a06ac2a6886d0ca51cfe008885b03e20f4442580010ade2e1430e88550356218c15d8d7d10ca302c292853b0a96115c3608a67073e2c8239ec4a31ac2134406d800b0f5a115a366c69f0d6a1adc6b084c88bc3178436a461f807209ac202c2eb05e22d2a01cc0390d9908d611a87aa87b7036c6ba416f87522db412b875f1072211c44d8be102de1f42166c59f0c822632032c5510a7e25da008c33f00ca0f44425887101ba000427b82cd002221e2166c84b067e019443883d1059a218400084f70752037430f8853080a0f4400084f701ba214c50d84cb0a4a21d42a2812b0d82061c2bf882d107223943c486d507b6198c17189630d0e17d430488770c621644647461f90960cfc032887101ba0f441668861000213dc1d4861f10ea2ec45ee836d10aa23245478525114d187e16683d110960cfc032887101ba218400084f7075224cc42a88f30d4e129410283508a8b015c0258c8c8023151400843cd88c62de2166c33f00ca1cfc425429d8bf22f6213ec21d06a108de039873b093208dc0e5872e84eb09f4116866705990196032812710f105d636a86690c42187c1bf8499109d057e190889b0eee2394452837f0daa0b2431089570cd21cf440c412795ee26aa032cc4910c6337443083211096216c4d5856f19aa12ac1e68877024e214c0ba8609158209d4470806510ea18e417b894911560bbc173829d105a065c3c1877702bd049e4d5884b035603542b7825516421b04292853314d621540938a35040a085c0aa80b1024a34a40904a6b95e230a45358780879b31244318cdd10c20c84425885b135615bc66a8b5110a605d4560886f079a))) (q (ReplayFast.packedGroup 6 0x4442d83d1109600040d5856f0c3a218c0ae886100861234015860d09f616a42e784250892110c026840301461494295853314de15640b081650c2e30a422b88550d6e36320b2c6bf07561eac3d88be90c7a1d3c1788daf0ebe1d944628755063a2054030897282c320b441c88e5118a1da4369831d063e0d2c3328aca81470eac008885b07a2212c0008871035615bc30e88630d82350441c831d063e1e243b48757069602d40618003102a1d3456e82f107be01fc4b988550576219400540438022216c01585a910e20f4442580010ade028c0ed81610d1a010c1d481230aa621dc11b863113e5048e0f48b210d7e1b04231861b0a5618f2021c01110b621c40b080a3038a21bc01583d1109600042b788610252214c30780430b2e048c0ed85a909ca059435f86c10c62118c29585cd0c7a1eac1f681f50e061b92091c1611096004442d83d1000221c443080a30252214c02185970056183c0e2868d0b1e076c437812310aa07d4272841f02d214ac2998a1119561c0a0b4c4e50d821e9c5b2882d0dca1b9c1f7871502d21eaa0b0c02b10e2004442d83d1109600042b780a302c221840cb88530c1e076c24c855310ee08dc2ce8d4e832f0c641d482571642211c34986bf0d821b5424d84630c3225120b0c1611096004442d83d1000221c4051812910a6010c437802b0b5215bc24c84e5032e14ac29981650d7e07f442a863d18221c4c18d886283fb07d4614829f0f560f5c40a870d0f05059641688390f8a23943c48a8b190605920cbc81d0682265a0b0c84b0022216c1e8800110e2028c0948853008621bc1d2886309ca05843af882d01761afc3608c1108c614ac42a8c2903ea078c443412983b6004442d802b0b5221c41e8884b000215bc0f488550ca2048c59086bf0d82118c295863d0c321b5442387890efa0f5c58b82e310c60aec46082b507162c52091c02b0ca20f44425800103560e7c1d28863066a0aec4608a6719be35f434e845710ca172c208800a814721bc008885b005616a443883d1109600042b7812302ba2184051858f0d1e0d0c6a0875f110a14ac29981ab0f8a23943c288330d7e18c430d863d02da214c30780431906139420f8a8b148a15640b280e9073e04a41b8826d08d105b63478343110a20cc35f861b089e1d343c287650eaa1bd430e8aa1169e0bac6da83ad17d236f403f8263039625ca0aec3a9023f28343af8885113623943c280f98be21b5c36a82c902c9028e051886f0022216c43883d11096000443080430932139420f815d08ce1c0c5bb8b6510c614cc08f87c511ca05845458a450daa159414880f8823f004442d887107a2212c000875f105a0d2c1a18c11018620540b688548147004442d83d1109600042b78853014621841d48b250dfd046e15d88548147028c625802b10ee18042ce801110b60f44425800110a606ac2b7861d10c621bc2118c570bd235f4331866f03fa21c42728499005618042ce801110b60f44425800110a606ac2b7861d023e218a051c85310de2a74008885b18060f44425800110e206ac2b7861d10c61264272815d16ee028c5b28b210a4a14cc08d412390de004442d802b07a2212c000856f0846048c43b819700862184506888513ca1e142938854832f048c008885b005616a44388853032e1a3c1a18d410ebe1d94442852b0a66239437a878510662d3c35f861b089e18f4678859b05d636d453081cb0102098a0cbc85310e2004442d8499032e21841d48b80832f004442d83d1109600042b788530c3a218c015812310ee18042ce81ab1896315c2f48d7d0cc619bc0cb81fd964231d436088550a4a219460541978246312c008885b10e213841e8884b000215bc429861d10c600ac43b86010b3a06ac24c811f873e0eb41d5811f16ee2d9429981970ebe20b458a8daf10a9065e1d583ad073e212c008885b10e235f401586010b3a0f4400081ab093215bc4628ae10ab207f403d807d15ba065c40a800d0186002c4328c84823f12641fa811f118a2b8440a85590de601f403d81fd81fe0612091c8710022216c1e8884b00021264270802b0b5215bc20f812304aa154c0fe868f0b2e16641a18d410ebe1d94442852b0a661f1447287550f0a20cc3d1844f148a2a2c64181650d7e1c443a6856514c20e9431e8bdf050a0bbc4aa807f054107f642581230022216c1e880010ade21c424c82550aa6218420f84e108ce218c0ae870316ee07f43e288e502c229145458c830daa05942b286650f0603e43778c9483fb1384438801110b62ddc38183d11096000424c875f0f7220b41a5834309663044061831d0a662154372816d98521eaa0b0c39f083e1f143fe8a45151603a43688bed06e1057620f849907ea047c3e288c5148a2a2c18e831f0aca1b9c6df41238022216c4388853153a048c3478597068635043af87650a661f1447286f51516320c53082f10ae1048e008885b10e213841e8884b000215bc429861d10c6300c54e81ab02462ddc0518b210d7e1b04231852502372ccc42a82bb181635f443240a3883e046c3af879b06960d0c4cf80a28247107c24c83ef07ea047c3e287fd118a2914545831f0ac61594167411f8ebe20b4258834a8237107c3e287fd151600fe36885da80570f444258001005621dc01f88530c12046c08f84fb091a048c34086890ca6) (q (ReplayFast.packedGroup 6 0x18dc3348d0e83df107c2fd81df03de13b402083d913ae1e043c1878501e2239444188a30f3e1b5436b8c8317de1afc21986650ac611fc4a2424787b2065447389f90f06159433382f111062fcc379424193f209ac59d874111062fca11ccc13140908de6a28c7083ff0104275855d032617e420f87ff0cca199c0f3847d090207f45f488f701e20f2a0fec55b0a521f220f3c5790fc210ca0e2cd45019e002a0cbc3a912f505be282849f09ad05b61d48c1482d3300c0b741618dd214d42c981190fa9057e24486571661000e2fe81f11a822e64360831d063e0fdc41c80030f121d1c39d8b4f047104665f98815177903e63488d591a8218cc28386e8814b17f41f886371069028e1aa834d06622a8a02bc63916c500ae31c89ba802303cc44d8c9d0e2e0d8a007c3d11096000457b800f03b6212c1e88001005613dc0518011080e18340b489090b910046051801110b6003c0ed884b10ea26640fb885310aa015c309894c814721e400781db10960f44000802b09ee028c052860f018a31b40ae85a10b8a18c435f882d113603e4138867f05fe068c2c640f98022216c112823d10ae2182062c59f19c10296051825510f2004442d800f10960f44000802b095615bc43a816110c60e9408c8861014a14b40af40a586360e940f381fb0ebe20b445886bf0b6203e406280a50e190466051884b07a2046401541618146004442d800f10ea07dc42a830703b600ac1e8884b000205b40b0819710ee3344636884b0056028c182811f0c120044430885b07a2000427b896f09961a642118aa6832f0044425885b07a20004015800f03b6028c43a81f710aa0c1c0b0886102da21e42b78591032e125c0e28007051207f40ff852518da1b04241882d044a226c2f841ff90960f44000802b09ee13220fec93d083211bc15b41c58022216c1e8884b000215bc43c80a302da00ac00781db10ea07dc42a830702c221842c88197092e21bc2fb84f7023e21d426584cd191e14dc2a1893d0c62115c14682b6832f0c6438680f882c313dc414811f02c20904659826f0d3215120b6c01110b6003c43a81f710aa0c1c0ed884b07a2000401584f7073e0ea44308829066a047c5288699191a15145e5836f04dd047e065836a814721bc43c801110b6003c0ed884b07a2000401584f710a626640f4811f014605742d08855119219444f988771216300c4308b91083e05b443183a501ae23cc415873d051618bc0ec8663044a17820b6c84b0056004442d83d1000213dc08f800f133207a442a82bb02bb028c464800a823f00ac1e8884b0a8e000208bc24706e102ee06d8bd68147104c05d400f87a2212c0008af70022216c1e8884b000215bc007815d10c1003e00780a31096015c1e88001005613dc4878425022e3112051c00f0022216c43c802b07a2212c000856f10a6187406b8863143e262c203840910ea002c26f811a801f004442d802b07a2212c000856f001e028c08c811f10c10466000854709ee035c268896f173a06ac23c811914a204ac07e83690096014400585a7066e080c0b2c93d02b505864638ad113b604aa05dc0db09a1028e007884b07a2000401584f7073e0e941d4886310c20cd423c80d714a1003e43c801110b6212c1e88001005613dc255856f10a6003c05188750c3a2c8406b854710c61afc36084d111e6118c20684a308ae0dcc30b88550dd2158c5ed40a38022214c437887910b600ac25583d1109600042b78d9f01462154292861d0356035c43188651901003e42583d1000200ac27b839f074a0ea44318861066a02ec007852511921b340d580d712de1344479840d0826002c25184570c820a4c1ce862f026a19b42b6807b09263442094c59d0c0227cc2e18c57024700b4005400f80560e9443183a910c20cd41cf801110a6216c43c884b07a2000427b84ab0d82350441c831d063e1da43a3834b016a03142a3898b10560034586800b0846215400785f518ae242a05dc3a510c60ea44308335073e0044429886f10f2216c42583d1000200ac27b88751b3e215406b81ff1619028e2fe86c11732350441c83f7063a0c7c3b480c50695010e38088548057212c1e88001008621e4015864d0a99010e01585a910e2004442d83d1109600042b780430c1a028c0ed81610246214c0948861063203e444188a3111e02ec35f86c1095a030c3868553038a1fba07cc7830eda20fc07c412989f6015c487894b0849048e0b080a3005616a4008887110b60f4442580010ade04a4091819710c10586051804307a2212c000839f074a0ea44318861066a059409488528147212c008885b07a20004015804302d2183427d856f02ba2184051885300ae243c4ae800b01fa181421240a38146004442d83d1109600042b7887102ba2184021802b0b52187459088630d7e1b0429585331666215431e8d8d0c2e1a7435b8d5c8147004442d83d1109600042b7887102ba2184015804302d22e441cf83a510c60594429816101461a3c2958533068605b44428855106608da0b2c4fb00ae27ec552416190a6004442d83d1109600044388043035600ac0b480a30a4a29bc2ac85330a560e94431839f0ade0574430860d0b52058424c8877189616740fe81651852215411bc2bb162907f624c882d10722b843b484af069505a6306804d0816331a0b0c8710932) (ReplayFast.packedGroup 6 0x115c1e484a30a7e15ac666402b85761544037840f048d000e43a8879001e15bc0018863074a00ac07c81c910c20a2e1908a0504af0e943b6876f0ef2228c420838117c21afc36086d70a16352a0e4c02b04aa21e40018863074a21d400781c910b60b2418d819503cb2b8c58c83d7031e0bcc16182bf0baa1b520e4c8750006218c01580f910e2043619688e91b1503e612a887910de003c07c886109e20fcc5bb83a501e60e0c052873116322a7a07cc86f07e6095443c83a5001e03e442d82c9032a2b9c4ce8b1907ae063c41f855481f30cb443c886f001e13c41f98b7704aa0e94083849916ca14940528b1907b20f5c0c3818f05c603e443b8c4b0d560914304887f02062b54644805b011a054a07cc5f71482107c179866705821782052c4990f021e0c3bb88e5111a228c5ae86d70daa24744a48565017202fc195402b90de21e42b7800310c6214c052800f10ea00ac43080f910e20e9449988550082025c27680f303922a0c47080b5160d03e62fe83a509e20fcc086878716ee18dc3198b66814b21d400783a510b62664164831b15de02944d680f916322d3c1eb8d590ebe119c31987770b2a10141bf402b8006218c1d2887510f224cc42a886f065a00ac43881c9012f025c00741c9830e230c2a380e3040a056c2528388812f13b402083a507b2275c3c0878311ca228c36b8be10d8214142698b5d06e500ae001886310ea003c43784f110f217f41f98b7708b623942558041074a041c27f84990dae1b545b285590aca1494299802b030e161423d84350f4a1e743c487f311462d3c4d18c0480570e941ec89d70f120722001c56f10f221bc00780030056218404b816d10b5025e430825510f221d44a0832f001e1cc44a488330fea18e452082a910e2076c461402b800621d4007809710b6095443c886f0846079443882570a8e00ac43b819510aa091430480470bda19bc0cf4195929207dc17b882d05ce0a2c4728c1c8057003c12a81e510e2095c2a385910bee00ac42a8047030e067c0ca83c703b6083661c82f0808f0aec183820d05e20f241e3807b092601a402382d902ad0bc619a8a6719be115a106c2bb00de30e40ab820d05b304e4005419587b2065447387830ac6199444187f317e60aa431b87aa805707dc0154257801e08d442a839f04aa079443883350a8e299c15d8cdf08ae30e4037820d048f002c0678ca6846b0eac1d6894903ee20e414587890ed20f7c0f9cbf31675079627683f309321f5c5bb8be2812f025c19a835704aa21e4437800f020e108c5d088550c72252441688330ffa23943fa86d70daa158c33181e510ee312c1228ad50b7217b20f2c5910bee320c50182a90cca16dc0f283f10469025e43c886f007f0cd41cf89fb10ee17dc2c8800f09da107c5d08855129220b43fe803f012d05865338854800721bc0078853008215bc43a887909da000c43083a901e605b40b0885a83872d5416c4161801e24cc42a89d7130a061c6778354800721bc00780410ade21e443a8357038621c40f98257048e216c4cc800302c2211c3c4876907b22d3c1824161814a17f407c86d70daa158c44b81610c660fdc41a424792660cd41b783d911aa091a174c19f19dd091e36b85630daa003c27680410bfa0f644eb87830f12135445181c9048e2f8435f85b5112d095e007804110ea17f41d582e910b6266412b82f104810ba619a82e9001e01041e9836f12922ffc41e42e9873e0cd417487831146252412c42e9873e0cd41ef82eb04b321545338855130a0962123c3f10c6e10c45b786be83e721bc43a800f09da01042fe856f10f2107c0f982470e321e043cd843108660fc41748189031e2d3c1b542e982260f7407882e905e20daa123c86f10f221d42b781f3083e003c27680410bfa2394641838b10b6266417f8246871721bc43c88750ade07cc47286d70ac6164420f85fd0ffa176c3328a0304520a740e18871066a003c1b78372871324f4267437389da01042fe83d913ae1e240768c9f03910dbe42a8187130a33bc46141f3883e003c27680410bfa0eb41d581f30f021e6c218843307e22d0c1b541f3883e16442fe87c50ffa280c2ed82290da2199426b849f0942327c218879d0fe616dc2dd863703e62e521b5c6f90f6612120e1c33506ae17f41be8879001e2bbc1f9885b0e42261442a81c310ee334412c83c9078e0bec03d819f00d233bc1c4815084b3337c22b8a2b0a9601bc6538204838712641f98aef09da01042fe8591083e0964522843101e203b43cd87a5038623121a0c21312210cde32785c283fb1adc35441e78aba107c2fd81fd03ce1ffc23e8481183d0c161508b3a85ff063c0c4804116761be43d982a10ece22143ae8833086210cc35f845f090907be2fd804103de091a137c1930aba107c4758bf50a620bfc33286d3108e20fc422878911461f8c6138c2904dd0bfe3d588f70f2200f424085790fce1f7c37d879f18ba0ffc21640639226018a167c33513fd0b2618d83a50f021e0c3bb88e51106228c1c086d711621afc360816b0a1602dc1e6423981e6226c3e28238856f1e243b48b4315ba0a865f98a5f016e29fa0e2c1c509950a7e070815a85230eb41d58bee85172524177883919b61bca137c08905e509b632b868a84af0eac1d68add00e62fcc40b875f110a239441986bf17c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc213839f074a0eb41d5886303de0bac14e894903da20b441c87c50f121d1c5a183df15862914074810b145107be1968258822b157408a4095880e111c221809500b2007c00e8b8c83932c0c43140038006003c0e488631606079e57b88728393000c35d86b3039221cc4a88d370d95072657b8002822b2aa446d8b2c815b07c44d6403f96fa22dc55186a513e9004635f86c108c614145ab4003807e21841d4800f10f2000c437842312f621cc0b6885b015a084c08a887103922154008878107b2061c2a380e311862d34470401189da08e41058010839321c400783a912f605b442d82130c1e0314008882d0d7e1b0461486310c761ba42e685031ac105be19788c2802313b411c8011083e21da08ac00f10f20ea44bd816d10b6084c1c1860f10ee00444f9882d119d02b6007887910c20ea44bd816d10b6214c5cb8877015a2d8442a40ad89da0ea45478781002217d443e403f90de000c01f8423176e21dc20f800f09da02b412a85a910f2072408a885b12f6079c0f783d907ae06240c7820d107e211442188a30f421d6435f86c108c605bc374861b0c32178c179420d99060bca0f7c7810f06239445186d70daa1afc60086c083cf25ec0f387890ed20f641eb8189031e0b9c3798c2b17e50456001886f007e02b42118bb710ee0724438800f020e084c19681148393003c27685a910f22c24307885b125614ac2998be50d7e2b9442a863d041e186458f8a64825f14a40944119866a27da056c003007e108c5db887710de003c27683a510c60cd41d583ad073e09542d48879015a21c4097885b04de21cc08c8855041e151c15d82f11972197403789fd161a0e440ac4119883e13b41d581c903ce1da408c818f16762fcc0fa81e30521046637d84ed18ba04620f3c7cf10721b040b7810282330eac3c486fb07be044c1778add02322e3a0e4c41f09da0eac01b803d15ba04645c782910dca1d7c2508b3e823320540f1859906860464442849f1066040a097c003007e003c1d28863066a041c109811586a20394068800b047a183c1bb40ad801e13b41d28863073e21e424c8b0910b602b442a820f041902b649585330a5603041d583ad015a04bc38d8115031e2cec47b88590f8230a2097c0c1133a0fd449b40ad87560eb401b803d15ba23dc42c88150b2e2ef201fc0ad095621e401f8863074a003c4298003025e21540e4885b05920c6c5718b43169e2cec150875f110a1ddc472883306fe1b5c36a86c10d7e18842318a6083930cb4679412f874a2bc43c0878311ca228c56c86d70ac6040e35f86c11852118c37440ad807e218c007885310de21e443884f1074a01040018107084613fc05688550206216c48a8afe8207194424c885310de08645b0835510ee242c05a8aa3083e16842e583ed0f7612da056c00f10f200fc43183a510a622a4439886f00820bac57887810f061e1447288a30e3a1d0c36b86d50d7e1b042ac85630cc604a42928103015a061c2c340ad89e2278c44e80b90dd900fe429887910de02b401f8d1710b60cd4007804109da25ec4398547025e215415d8cb9035e061c0cf81ef13ae0f1c6258b26835f0aec0ad8865181104be5478aa117b602a43c1831d063e158c05e88a30dda1afc094c63b0c6a1ec2081c1dd166a098c2fa86e1121500fe007885310f202b4438886f09e2000c083842309fe00fc42d892b018224542958533015229fc1a58855174e1eac0ed865111821afc30b86190d6e115c48082e313bd00fe4d5885306fa0cfc5fb82eb151e1e043c188e511461b5c36a86bf0d8230a42ac85630c62118c29287a3007e0f241e3807b033e124c2c2403f866a003c01f8cdf030e28c40e48667019a03e60948876815b21e442980f9015a216c00782b710721b0429286bf0c62041c00183ab073e0cd4097885505760bc465c840d00de133c0ac815b145a1a6408181af125d04be007885b10de214c020842300060a640f482eb048217d4485812913e6315c002821e815b000c1d583ad073e21bc007804110f204bc42a82eb015a21cc0c984f3184e1e04472886f0846079c57d88771896198c2ce8a76815b000c1cf8335015907fe35a881e825f2bf407280d114ce002c3d68d4714e502b62a380e31186337c1b6843f015a2e9435a8d6081f321c44d5887110de003c278887910a603e442d892b01571494299800f025e1f0c060839f123a0fb4055885502be0bc2055c12f107203041d582eb15be30a40c78a61015503e6437800f10e20e7c19a837d10a6000c19f8bf705d6337c01f8187031e03e40e441eb8a56126c4cb41c986aa0db409c8ba502aa1ad42a5845681f321c424c886f001e21e400184f107560eb402080b5019a2a8c06f899706da16844c3852b0a6617d45f481eb107230a201fc4f110a601041ef8a270f0a03a438e89e3016a0d5421f836c8007003c0018873007e025e0cb8860807f00fc43183a5012d00fe01f8097800621cc4bd800e80af08440728350807f0e7c02b800f10de000c43c8875020e140401f89ab10b621c411a8855005700ac1784057800621cc43c8875001e214c02b8855012e21844d5887102d2216c07188e9040a0d5204bc86f001e214c0018873032621e443a80f9012e218a07cc853001e21e443a800310e6015c42a886f020e14040ff89ab10ee21c4668802b05e2) (q (ReplayFast.packedGroup 6 0xe007804710e6025c007804710e625ec02480ad007e000c017840710f2003c023887303260e7c1d288630056215403188530c2213ac2ae88eb0a4a21ec0b484d0815b216c43c802f0b52003c0238873032600fc00184e10aba25ec47585250a6214a40568853056e018c41c88470d7e2bec30c863c815b101c3088c87015a080c65c8cad001502b620384bd1272029626785a11971018e0078879008e21cc42d897b032636d40f480628093011c439800f02e625ea017c00f008e21cc43a897b005e003c43c80ad10b6029442a803f008e21cc0cb810b10c100be0078879015a216c0528855007e011c439819710c2064c001810707a213842ae897b160623ac1d683ab10c6149415d8109066a32e40af840100de002c0ac815b001a04d40dd807d0092336456e802f107220540ed8be6815b003c0238873012e011c439800f12f602b442a816d021600fa0b9c03f074a0b3c431416d808e21cc0078097007e1384071832d015a2154461820502bf011c43988790aba003c0c9810707a223ac581852502e6218a056c04710e621e401f8949105a23941678ad910c5011e023815f10b5011e0b6800f000600fc0238175080e02b441688390c1a23943c487690b921b541ec83d703b60b0c0f9417589ea1a8c2cf8c6d10f505b601f8003008e101c27a800f015a20e415b88530c22151c50f887b02d332e4351892c82bf011c001803f09ea123430689e702be0b34636415f90f61094252810d86da270a056c03f0006011c203887909ea1b0435f85250c6233d443d40478ade00fc25588790006003c1e88875008e216c0528855015a21841d4831902d2043443182c904ae0f641eb8b1910ae063c3f6410d8a8e13d415d8cb9143e20ac20481c3001502b6007887510f2011c42d80a510aa000c01f84f5021a02b40af886305920c6c0f240ad821a003c43a8879008e216c0528855000600fc27a8999091a151c0af8863015a206c3af818711ca0e8c2c2415f8a8e00ac15d83c71972067c0d7410d801e21d443c804710b6029442a8003007e13d4085c39f074a00ac43140a5846a0652023c875014a21841d4804710aa00fc2b784ab10f2003c055828b10c502ae19788e9015308141a640a590ea0cb40238855007e000c27a8c0d11861294102408b8802115a023c879000600fc27a8949105a239402388610752182c36b81870ab21234688404790f2252441c8789007e011c0868852808f0bac67683df00be061c071854702b500fe43889ab10f2011c438800f0156022c4308ab9008e000c30680a5007e2152052c04710f221c4055808b10c20294431832101521e043c1889b0eee228c4ca83810d821afc2848533168102a60458861014a218c190800f015629d2052c32f069a2a641b6408b8156003c05288630152216c060808b15ce0b24458831b0312063c1eb875f122a042a054c0030c1a0cb4054885516fa086455183528153057c0528863015602a208cc98906da273c00540a9951e1e0c45186c10a561afc094872d0f0223943bb800f0dae159405480b9017e04c41c286ec81532a3c3c088e50dae003c273878311461b042998c290f0a1c74446878905d6000c3068b5f163a2c4c13a8876814b02ac00180a510b602a4429808b10aa083c32889e11181022e00780c109ce07ac495853301161e0c441888d126e303c4e4408b87b20f5c0c4818f05ce022c37988390ed22162054c00f0182000c30680a9122a21544e4865103b6299446084031a91029605580030c1a02940f78119078e214c0cf8a8f0f06228c36086bf0a4a18c44c48aa306aa055409c836c8157000c1cf83a50752218c43080a510b602ac429816d10aa083c183865113be04220b6c00f018205b40c782ef07be25543c181f5192a14cc49b416d801e0eac1d68add0e1612e442c8129134d02ae0078003073e0e9443183a910c2029442d80ab0a1d029619a80a482bf34c442940a599be0294551835506da2e9434e86b51ab9029630685a1041226940628456808f21c44d5887510e221e4052885b001e030453488551756214c2b784e7093205b449581eb10c214945f187d707da057c084804710c62b9c16488b1063606240c783d70ebe042e1798777057e0dfa023c2f1008e0f1c0cf4109873e0e941788862814b21c443a88790216003c43083a901e6139c0528255021225044318321132a2dd444d85650f0225e2084c00f01e60ea44a48731105a226c64e82390bb20d8a052c8610752214c49980a510aa218c4a98cf8814b003c24c81090f021e0c47288a316ba1b5c5e686bf17c2158c3d580a507f216bc19486e48213126400784e716862d3c1ec8b19021228c42c8820d0a5614cc10888f6821732c40ba83a50216218c625829d03dd05d6196893303de218c007820b02121e043c1878511ca228c3a186d70daa2f3435f8be10ac602943d485b30b6a2d6a084c003084e003c5a18b4f07b22c6438586f3158620640848bcd17c23012084c4e7105a20cc3e288e50f7a29140ba80ed02120c9c37283f91239082e007849909ce000c213859104162d0c5a78b190e161c14106852b0a661ec4108cbe10cca30c2106c997103a0c9c603420b8b2217e424c84e70f021e0c3c488e5114627ac1948a910dae2f345f085630dbd07be42a832d03de26141e382e906a5042e196800f09ce) (ReplayFast.packedGroup 6 0xebe1968c4b0d510c361d6830c868b06e418a83e68277072c22b813b0a7e33f20b4c31b068a1d7c44d8b2f0ae628140b488d1075e02060408b0e8a9328fc438454792da19346574251839e09422a2c4790965150e0028009043d14ee551834e8a7309f44384537914a0d8407988488a6b239463e417982f22c02296c5191a85147e28f85210d51149e0d2807a8a37120c06e81b7024a12cc0c084ad135e2932086c46302190e2e1c583371319143e241868a82ef12d425981770372142e03d89af076e1a22280c90d036e12ca182c5fb0609072e22881ca89f714fc399400180ee000227bc60f14b902ee27c80ba89eb15bc2ab44df8ade140224ac56f092913562b78568899b162c43944c98b0a21ca25ec58910e512e62c38872896b160c43944b38b1a21ca0dac1b510e506e60dc88728347068c43941a5834a21ca258c53b10e512be29c8872895b14dc43941b7836e21ca24dc57b10e5124e2bf8872891f15f4439448d8b0221ca245c49310e51226247887289071234439447f8ace21ca23cc48910e511de2a1887288df152c439446b8a9221ca234c54710e506ae0d5887288cf13dc43941b1836221ca231c4f510e5117e03c80750fd111761d689be88b7191c4c6444f86220f9a221c31706361aa435b8862887f000c4354419887a10dc266418d8766063217cc3b3083103960728b6a85670be4159442d8ebe226c45240658272019204fc31b0d8207246a0882d11361ddc472809e8857312c65a4201840208fc20a8c3c85a30c84462428b85a2354a122c245062228e4525828a881f269c52443b5880e2e3425e84ce87230b0443141a1894a0db425e410d821a0344207417982f206844d7428f926a0e5a0bccb0107c60f0c6c340c382f2030c5a941c1876a199c0e041b385d606cc0d0893a815b0cec14780ac810715742b7811501e60ee41dd84dd09b2020c5618497084e1404264437b98960dea1c7c2d1049d019e235847300da04d40a5893b14da0af4440828707220e3c033807a884b1584588857688371a4450342f78b9e0bda049c5cf01250a7614e887685170a2c43b410d821a21da20cc9d510ed105e4de8876881f1fac43b440990be21da202c7d910ed100e62b887687ff31bc43b43f599a221da1f8cc5b10ed0fbe5b0887685ab173c16a43df93ca21da1eec95b10ed0f6661d887687af27cc43b43d5988221da1e9c78d10ed0f365a4887687972d1c43b43c7938621da124c24910ed093612688768487090c43b423f847e21da125c24b10ed0ede3378876875b19ac43b43ab8ce221da1d4c5a510ed09161228876874b179c43b43a38b9e18521c5c60310ed0e263038876870b173c45c42518b9e0942129c5cf04a50e0e2f9887686ef17b443b43738bd621da1b7c5ef10ed0dae2f48876869b168c43b43378b3a21da195c5cf08490ca62e78672864b180443b431f8b9e1ab2186c6410d010c26188860f0d1505d62958174860b010453d40838322020a17fc769116102be0578144845307dc11442f785c219ca0dfc1bf06850bce040843285e30ef419a839485df14bc3604147828e08c2175c3eb07ca0c2449a42e9919628da160c2e7035a30dc49a82c085cf0f941f58315126907be0d48813126a2e1a032c06502a9070e5f8834a8097012c63f404783de070c05e8046859f18344c642cd86660344096890685930ccc48c42c781e623f2161c39f04dd0b0618083e280231b5c00886d4857f0e0446686be853f01b414f42b78d422f3a154cd03167104be360812f0d7d0a8626c84d701da1e6214ec6070cd61a0a149c0b7188d051628e814485230c6c462428b8c1235a44fd427d8d6223bc357854e83670fac1f181b3126907060e086db0d1a2b1a137cc65130107ae13781ea84eb293c137c6390fed070658586da837f082c009837f07021b5431081c101422a4a04fc20b00260ecc4ca88a506fe1b5404f81bf152909b66ac868f142509a618c804484b318344e542578bf609a2123c41f0bf608bc18c83430ebe1d9444d87fd0dea27441b085df139a0eec1dc80f50b3232ea049c09300ee1244633421183d20842085c52f0aba126408a80f317122a041dd83b903221f3c3e387050eea22345b480bf021509062ae8cf0847b2ebc361423b83d20c641178a5706850636190877d0eea0d741bf8225031908e61db8c79070108d618d88ba846330dc1438cf6845318e44a4883910661da43fa803f068508460208a00841b0a4c1ca420b876a0dfc16386d483f7190c5e141f388a2115433041ef98522fe20f5c5fd15ad0796109860f04f100060da8d87000107860f8826a83bb193c34541d99a26223a0e5cd61066d072636087c11161070e40a8345016e00ba0ddc1fb188506be38d8112833f146c2b641978a3215b20cac47708ad064e2ac8b74831f1d141314189863628ba0acc13b02b105d624d84b482e707741148ab482db122c186826c8217301c192810b0e1905a606089e909ce03cc689415f8ebe1f14540412781be09f2085c1cb06c10426193893e815b08ec0ec402b80562d4c2dd81e10b6d025e35a8cbe804f11c40134063978a1712024c31b177a22c2023c1f5069500be372881503c60d0a015c52b1689003e1ae835f046608c45054003805e21cc001802b001e23c40e4403f8d1e16f2017caf7000500ae001812710e1))) (q (ReplayFast.packedGroup 6 0x13ac57d86630b15027643a8525013a218c1bc892919c50de643a8639000621ac1908ce3054e20b402f889b0eee26541c0812d04de06c40a880d5104d0a0e1d68456842b00b413488790a72000c435802d10ea08bc2fa85fd10de09a443c831904be089c25584990506085427e83790352157422e87cf0ed208d45048863016a1acc43686530d91117661184a10f310de624181b7121a0de210ac4e1042a120c0db837988ba12cc160c4af08d6115a141c4ab1096152407984e70ec109a61348874846f1adc0d884b1027a055c01180690afd00b601680a284572154185855a82d7142c34584bd08fe26ba09dc13d02ad028e431809d80060b04435402d805a155c2388503045e0cdc12f825d04b617d4113832107660274416883911361ddc3b48757132a26b4074885b116e21541c0812d014e04ec153863102520f742c486ed07da0db400c8333094e02d4059409d87660c84016855708e208bc12e825b0bea089c1158225013a226c3bb899501460dfc1c088e5000621ac42a865106161a0c33186db066e22dc42d8503046e188c0b5423782ce029c141874d0e5604c2051c89b132a1ddc1d983210a0616a4001886b01460dfc42d8281135a1d943aa82370c760a9c23286c2846f23943d587a90e121b6c0b5c4d3052102761d98321005a155c238850308a208bc19b85a9000621ac12e825b0bea08943a8875f135a216c45b8855014626543b6876f0ef221041bf8381050204b404e813b054e18c431d89890b121eac1b687af094e17fc2138063095a08da09dc00310d606c409d409d8aae0c841d9822f066e17d445b8855070204b41bf8281005a11c4281800310d6097412d822b013a0a9c09d848d0a1502762fa8631025218ec2c4872d0f520db436d809d02d604c209dc05f0962055a051c0e9066e03cc42581b701aa0494090837917260dba016c55708e2140c22a8451045e0cdc12d85f509f622dc3088863005a14d441686c50a4a14bc0518870805b0cdc2fa88b710aa16a431886350c7626241ee85890f562a8c016836d0f5e04ec59b85fe8c231cd41b6891089f70cdc2fa822510b60c6430883430a061d7c472861909f6218a30cc88510661d7c3bb889b06320ecc36086bf132a18562988b4089f713ec09e85590dae1b4c1cf866310020dca308c85b063221c42978d4088e317d4117822508e2182e19b85c7131a182a238c47110e210a42abc5f50953272c43c447184b608bc1128557066e000c43585f50b8e184422b89a508f21a2c4d7850b10e20cdc1ee858907da11b423884bd096606040be84e1084613fc1b784990d361a64254885b13120db46d180b289530c641a187670952054a308c33708a60c3424180628aaf17d411782250aae171c305c3dd1ac20eb42c1455788c6155a304c4a310f5081e10388548c0f32f44b884a308e6115a302c925122e368c301c36d06a918063b189ac8bef139c42e45f3916e21522afc3a90015083e107885485e7259c12941638abe058c2bc4087810e0bca0d1c1a3099917be19083b306fd17b653288548bd70ecc3ad88df0db517a629786bc893b01042fe84f107e62dcc21a879d111a1fcc4f5849c8bcf20bc2ba45e5943a1c122f1c30b10a90b4e1f283eb073205fc169807a892b35e424a43718752092c62583cd06e1005e1018016810713ac3af87670f8a1c7c3f18082814727fc05188e101c632922f0c4df09a1177e55588608bb716d4430420d8d6a0cec10643bf877e0e5a2eac32107660e0457988f886b3226c3e2835906c1160606e80530b01158619b83c7131a076c3188d588a9b118c2a6417181de31ec2b08170893b1a3424e8cd7005512261f285d507c502660db890d07ca0fac1e28a4b013212242ecccc3096517560d289ae8b9f122c25e45cd836211a42d140178b42005a286c91110c514261178a228a0f214c474892714fa364c1aa423d8a0e0e04284850d0479141e3bd87770e5e20b428386c28a4f173429383e88b9b06e41f445bd84fa21e22ddcaed10a916e62ac84cc8b6f13fc25945b590a616ce17e843e86e3108c1c1425186e20dd41288c4a8b6306dc233812a823f10a408f8870876b2e441e941b58c220ed20d1c1b5034601ea2d7c769135912260da8489099916b625e84b9090613fa2d3c0d507ca0fac0aa85a582f626ba2d1c4630b3b120c259459b830615b22ccc4830b2f142c25e459385da2c3a0a0c1410725163e19b837706d6354c4a144d989061a02250c4a101ea1362121c301082a090c138458d89f221ea011c1550046055a2c5c22506b62f1c1bb4589866e17122c3c6190cd10d66348835909b1043e0db83e88103043c04081108afb18e42be4585818e06e428581a5090601ec1db82430b07108c1bb45819b0e04aa0a5c14b046115fe4b0828e8afb07dc136457b844a0f6200bc6111271005600b8015069515de49a83948ae701f4007457188460daa047c2bd056a023c4af42fb85f61a1a2b7c1a5037201ea2b5c547165515a62a387488acf01dc24a435d83620f9a182c22f06420c1447d835c8ac706c425884bc8a1f184c287405580aa09ca2adc2eb07c606e449a44098a8e10222abc337080e15344d289b508ad0d2606e83490256361450c455583622c02285c1b9034a142a2a9c0c51ac9153625184ad10f5152e28985170b92082400583330165) (q (ReplayFast.packedGroup 6 0xfdc1c38a9280bf0a4c1a580bd005d00fe255803f0ebe017c05a8549035612c40e384bd091610fc11b88630d6e034c09e828e846f08d415d41c78962028e28e815480bf1ee439b886e807f21bc051843f007e212c02f82350bc630ca0ddc85301870c44321405f910a20cc3b386f703ce21e41f98503179a126439b84e5018500fe3bb889b07e6140c0f38879007e000c0608aef09e221ac2da8861063206c411b845d0962218c1cf88b1165e0e042f8837f0e061d940968131038e055c39386e500be06ec01b86ea8c930edc341464788fe235a321c1b707d5143e3af87770bdd106e188850e867b03042738499083628ba069c33d0676034c005438780722ca460d40d38006190c069886b07ca0e1c49a46458d4a007c52a44118d4a170c2088062870f0e1c64c4643835210fa31fc93507251606196858107a512de34685ab096d16760f48d40838b34840e244fd88c60a742ce417f82722e944bf839b01660a1c0bf84fc85cf0b9c244463d8662357a14fc40709f203744a3829e8b0301dc2c046358376328a311c23107ad18860c588f68c3f212c0d988628acf159c34240b98c7231ca015c7f3111a27ac05c802a8553081c154415f82be27a204dc09b149518761d6890483bb11e40ee461b935e0d72308c3b3132117de09887250e09176618c88608b4f1f3c3e387691146011a1ccc315035a0e641f3458b919627a2148c22d161d030e0618290811f0fac04783e2807f18e41f980c103ee00fc65b86910d1a359c64d403f83ee18e43e187bf0ed2224401f8c9a82d303040b442e7926a06e4173457f846217b42e18b8b00522422179c48b0bb2133213bc2f304ed15ce4d688628abf183c06245018fa6133c10bc50106a6085c69045578d5e155a064c5210191051e0a3885480cf019c42a406580ca215211bc23710a90a6614c8c7685f70bec42a455b8ab6215210dc21b10a9023e0478854836706cc42a40d981b221522a1c2990a85155e325885487eb0fd442a43ef87de21521ffc3ff10a90bae175885483e70a640f945218532226223ac29908e9142e14c8cfc8a03256442a44f789ee2152055c0ab10a9025e04b8854840b081442a44fd94b2215227dc81310a90f7e1ef885489c72bf442a44d3989a2152257c7cd10a9128653c885483a30a640e8448d8f5a2152238c2990e6911ae60c885486270a6418944659772215222ecb8710a910e649d885485b70a6416d406980d22152157c2af10a90aae1558854851b0a3442a42b18562215220cc64910a9102614c866080db01b442a428985122152181c30310a9088614c8220843f0a6410f4071853201c214ac29905290f66456885485730ae442a406f80de215215ac2b510a90af615e88548723191442a438d8cae21521bcc65b10a9085e10b8854860f0c1c42a430b80762ca205cc0b914650bd61cf857312690a1e1438854857706dc159cb8310a90ab6241860d0d150aa61548854853f03741b68a1880e701cc17a429d89060e2428542198432215214bca4310a908c6328885483471244029844a8297120c0d14141878205020a3c2bb029606b461b8231028e0a1c09c81490566048c3e984cf0d3e15da12fcc070f29096e241890d0a1608560ca8511099907be1ea856b144210220b6c3150d09039667c8862815320ec36d406b893215742718ac8805b096c2fa822f000621ac01688750bfa21bc0358855061602a442d80e5109605b443c81ef090606dc4868195182e13320f7c855000621ac04e81ef10c505b61858a970caa0a743f240e590b6000c435830b18420c64502876d0ede220c42089ad1302156c43140a9805a21d403588550bfa21bc12f85f5045e089412a80e50152245c425800510c60ecc190800310d60c2c1ab8107140a1dbc420816d06ee198c36d85590aba120c28584cd07ce12f4231839917aa0164222416d940a1dbc420800310d60c2c20e814310e203442528419087226043458477095a1dfa054c22f0bea097c01688750bfa21bc03580e510aa000c435830b044a081405486a50d360cc44708373076e01b414b4143893203cc50284e71509044e0c183ce81cb2154001886b044a06cc197884b022608140a1816d01ca21c408588fe82db002c2af8a3c82870fd4185814282272154001886b07ea0c2c089814389061a2c32b823708ad044e42a800310d606cc425830b02860f9c0c3855d09d603cc089871911361f1447283791659050e42a800310d60cbc1fa830b126a12440b6868b08ae1adc0a1839b055a26145154067861601bc4ef806718a6033457440678616277c03782bb0016048c0148ba900ce0542032c2bb19720a7c032800a813b26b404f85290c3101ae01688750bfa21bc12f85f5045e089412a8215013a01aa15bc3b304dd0656241850080d7216c582800310d60adc35d829900d6065215bc1a90b4d065635d829910ea000c435884b01e60adc0ca8863076626541378773036217342d687a1157a21c20cac32f051e0e6c18a8491035a1a2c0ab81f30c56065215bc00310d604b41c881fb86420ecc4ca880b070101ae001886b0d3a1a8434a82b706de0dcc1ec884b083a0edc0798c3703f605541a9815b0a42226401286b908ae002c035838c83f702d407185f710e1027610a885b005a097412d809d10f207ec3f2409d813a0ecc05143798aba) (ReplayFast.packedGroup 6 0x23943b48afb16da198c430816d0769002627c8009031a216c0fe80dd176610ec082418d8c721afc416883911ca1da457d8b6d0cc60f344304159894613e419b83c707fe0a7c30489b3043e14540e986a8815709544d880ab10ea0cdc1e383ff053e0dbc0e7821e815721e405580530b5205641db8d8700f614fc06b8163826e05520acc8790156014c251825506d60ddc35283a907a6047c1c78159176607cc2208684815726c427c8255088e1124203849110ea02ac1b583770d3a1a941d4800b07a6232443082d7049e056428b82dd056e0e7443140ab8922128c27c83b71b0e01ec055853f01ae04dc4158522815706044ba408382c6140c2fa8101000621ac033827d10f2212c041887504121574055885b1332051c319863719e214fc42381ef00c9058e0c6884b04fa21e4033800310d604042fa82090bc6071c3ed87dd11ca228c2f18afb0cc61a1424384570c2e1574041887502c6127c67886371ac5071e275855d038e115c1d683f5082e1a14431843d086e11ec555857510c214941e58cb909a1071e20081c682c7178c0b184eb0aba020c43a842709ae10843cb8ca282c713ac2ae87c511b21f6c42086d719d62bec331868508f6121c2bc857502c6115c0c885290a62185c47b420984fa21e42fa810100ce020c43a8427041218e4275855d0561063613e88790bea0404033884b010621d42138631031a15742758cd305160ac642d80450452169c348831d0d7e0a8441c876900290a2e43c887519a608264b282b710d221820c6c6310bea0404001886b00ce09f443c808303e6051c055c0ab10c6212c43485de828f216c4cc853f04120192041c407066e0f1c1c583ff0c62171c0c684a310b6110c2b04067800621ac08085f50516312c430802d0106173403385bc821b10b45b6406790ea312c43086950d321a6c0868067056e218c1618cdf072e04d40a383ad19ce05b403d414788ae022c2a88d071751019e086855d1896218434d825502b20ac44258aab10c60fd40a3806708ad0ac6430810704df264c30f41598a7e27fc032410d8d76312c34d810d03e614fc03284d31186364c10282b102b10196430885b13320274032814710c50436669863110ea1aec62588610d2a1a6434d81ed021a102440880e30699043615b88630c5609bc1cf83948107312c1e3838b03b618c4041810d0a9a19641a6887881070e2c1e384071896218434c8697059221e422d83790cb2153c4e2858d016a212c555808310c6340414c885a85930e2c31883c7080e312c1648219031a171a164c63103b60d32145c697000621ac08085f50bf221d44c6864d0b8e21e434b8939131a18c40ed831f10d2216c104c6bf107207be38787690ae505be20c821a82030e0c00185f504aa21ac46e833702de16241ee81db03de216c08082090cc60eb46b084a305160b240b3886315f60b362d7884685930a2c1c185f511ba05bc12a8589066e0e1a032c09d00ca218a145c3830bea23740b78255000621ac0f782090cc6040442d858903b6312c4308afb108e1da4506420982020f7420685890412312c211821d06ed082619b85708203162419b80b308460a2a059c3dd0826162419b83b7075a15bc6b084a3095a05ac245867900f611fc25c84c7084608246258b9101f2040428f80b28413101434a86470a4d07be1c185f511ba05bc1ee84130b120cdc001886b04aa08241b68d211b260b340f784ad099605ac24d842309160a2c1db807b027e148c164869502021012145c68306ee0dac625828a859b0e0c2fa88dd02de0f7420682cd06fe3582166c38311ba17d40b785890412364c1ee84131a4223841b6833706ce17d41c188dd066e17cc0b785890532218c1b68861005a0ecc1908c7d108e1dd43be8c63070203a41664387884610121b3cc4b075e147c28a82c9099603f426f41ef87ba0cdc6b0860b075a07bc2118416843b0a2c2b38d5283df1a5462582d70c5d0636251833704120a646c98863099e149428a86c5075e20b429a886082df0e0c2e384a3046218c446e833703de17d40c6869b18962184016816f03b617041a6821d04120a646c98863099e0ecc256854b01d231a21a6c86110b6269c506416f90c208c40b7885b03d228344428833057505be430886f06ce0d3442584ed008205bc4318889150d0d9e2ae89930a1906361c188dd000621ac0f785f50846171c2518631066e09541b5836f0cee06340ed85c1080a073c0b38863070e0d9c1f1438789461aa428a84cf016a364c4d4885a831b0cdc1b58675076e198c1b785c7094618c42e48413031a2e44354852d0a2a165c0ebc8e315f50636251825510c2093c0eb86a90d6e218c0c68847101d0e0e43785fd10e907be2fa88dd10f2079c1ea864d03de10341bfc3ad092a0c321a6c0dd08ce2ec215dc8cf07ad08de2f18d2709f6292a0b6c49102d9089e241830d066e269412d845683fb13e42c041c78aa206ae0378ba882cf0cd40fe40db81b60f6c09583d30042285a069c477138d00e60f8839f087e0d341d680d3126a218c4d680a70ebe09ec01c889b0c5e17c434a857a81a7122c18a8686814f143c4d64039871221bc2fa83ad069a07c418c861704f618bc34a86b510c626b43af87670eca226c3bb875d0dea17c43e88831070208941138167014e0e0c01c841d04d60b8c343847b085e)))) (q (q (ReplayFast.packedGroup 6 0x25e09c809682d30f240c24159831605c20a5c4f90a35050e00181688267286c1324127921a052a08fc6a71245043635b88a0820b0c9418641018b3e05ba072c1f70de2283206fc8e50eee0c6c0df88b081b3243424181b70429034e22981ca8177153423184070c1a26d422b81cb0d46034a055c20b0bee0e0204ac85b111e2182026c1ed0b2a09fc1938b23039a0974151404989962ed410b401b852e368c06c897c801b0edc16e837680030124000884b000621ac0d4800d10ea05e41cc8861005a0acc00d83eb0b4a0f9200dc8630352043442d80d505a6054400d847480930004425800310d6003443a837d0c3e33ec42d81790bb201140114001800621ac00688750092008c00085f9009a0254438886102160b9a04ac85b10d610ac125837d15460392026c00110e2254402640838a5e008a026c863001a21d42fc800110e2000c4358383084e12642aa8861005a0c841d98143198a0134210859504bd01362738499020e14dc662876d111a12da024c107001a21d42fc800110e2000c43583830a9207c4041829d03ce21e424c804d10c2025443180490b5602ea04ac3bd08ba18e41a5876506ba186c3aa82e311da117a041c00110e23094011c54110f10036011886100020034001886b11ba17d404a808310b50256438886f012a05e44254095866e13c4060846b1602061c1084093811a0482041c861124a2a8c4c14023801a000c43588dd000217d40168023066e11aa011c9cb10f20cdc438802310b6020c43183b3064222943b6877911460e0409682ef0362024c06f80cd06da261a049c15508de12c42e3806281070cdc1978c97024e0db414c80cd0272171c1ee8063186a2252011c871139621e418c802310c6167429782e68047229441189d2801b000c4358023000217d400688710126089a006c427004616a42ff88070f161084404800d10c200b400088710006212c27380f3148a15a43e788790df61dd4085836106c60c8c1dd83b9180e0202035c9a71161003604a85f50046312c001886b066e109c2d480010bfe2024403878f0f161e4c210800d06d6100c07c8675001636544ec400d866e26944388083001a144c28c806b0c9a21e4214829d090612f2035c58907ba048c21b83cd02d6198c03540838b8e115c2c483dd075a0dc4091400d989621c419b816710c602ac0f3825b10f200343508100801b21c442584e70932312c19b84270b521aa41d78b910106216c00682310a9206240f4853307fa02ea055cc4b066e041435480830c9a346a04ac5f50046312c0008871000621ac19b84270b520ce404a841d0bfe201c3c980ab094e1aa4082810081570cdc4d28c4b0b8e115c1d680ab02da3182082cc2311b221043e388a30a8e21e4035852f13020b2c2c386bc82030cdc4d28483061a115c29685150b2d02ee438884b0a920ba448e40ab989609341d58372812b0ce40118c4b000221c4001886b0bea0cdc1b58663084e16a44d284170bfe115c40384a70a5a1e2c35484210a2a01ac2cc404d863200b406080f309ce2adc130876a804701342fa800310d6000404a802310e2024e2b48d1a804706c424180930c9e08c42e384b10ac611fc28e8197033e008c285863d1545024e08c82ad0126001406689af0bc604cc23a4095800621ac04a8555063d029636189b70eb502562b4809510f1024e2488d88809b17d4254804d0d36000c43585f504aa024c04a8483036e24340ca84cd0a22171c5268943135e0c040c1818104a20c7a04ac001023901360008871000621ac2fa84a9012610a424181b7121a065426685590a22171c6ad8a4d05aa1a044d783010cc618b40c181810fd20cac4318449009a02542f58860812b2e441ba409390b60004438800310d617d442585490656126427380950126218c18d8aff009228bc3af85d10a4a1f1426b81b10ab216b204ac4e70a5e15745078bc10f72174c5e9409384aa120c04989af062a178c0d281e913921d9c37b88af123a14941f68135088a008c02c409389060ab4344864106520bdc03c861a81071a945678b90800317d408080010bf221d420389b50106024c43c854f0ad5024e2038105012a024c05582cf19960292055c2310176171a049c095080e0954049811f00b213e4055857e823f101c00f80ab0bd9041619584448157101c4da80bb1a11025620389b504aa0a7c5dd8d93065602540d08c93099d020e00085f910ea17d40808407136a11ec241848708ae128c041856910f22eec6c98cbd099e1384292855d0bcd020e20389b5090e115c0418879017617b40ed80aa8177216c0f480ab90b6128c203853f099e02d465c834b0b4222145f5898c810714f42b5400182020004004c0030b9a21aa000c1010002014c004887480a7171c1c5400980120404001886b04fa21e4041805310b6252441c876916da019e0bc886080a70a7c0fe80dd10ea218415b80e4801315740418107000621ac080823700a5000612a8101000621ac033808302b217d413e80ab00120004003855d020e13ec1da805390c200b413740018bea0404041827d10f2047c001886b00ce02ac12a81590012157425184f90176002c082800100a604aa082c00310d60ed4430802d1326218c4b086b702fd002643a84a310f207cc0048105017714fc05d410590ea18e412a800b0192216c35f882d1072) (q (ReplayFast.packedGroup 6 0xc44241829d0466106c12283e904960edc08984bc803f094400cc02310ea18e400f884b002a0064019887101c6260c43086bf10ea20b441987c50fea00b456b868d09d60b1a016c02d09d6157409081148067008c43a8639003e2dc44254019802a000c435802310ea18e400f884b10a6141c438808309de17a44168839106620dc3bb88e50f7a1fd43f18425155a00641008ca88033141c43885db10ea18e42c889ed10de00640198a7d019a33e2019c32f0c26060c1aa8c3d18be2a8c0ea8576803321d431c886306420ecc15f823d021202ac37181f907f202fc01980610031007e00a800310d60e8400f40458c2221d200ac04d10b6008c0c388750c7207dc4a488390ed21d5c0be884b068e017c02282290afa08d43a5831d002a17f41fd844d08c20a9c15282e5050905f643a894910721da45248861000605e4435404d90b6008c0c38197000621ac1348861085206c443a863903ee06343af87670eca221437b8755112220cc3618525009a218c1de835d01920b8c0be404d8f8a000c43584ab10ea0c6c0268169084e06544258549042a16b448e84990ab20fe41504197800621ac42d8187004609a44308429036221d452787fb0ed2063611a886710c504d61f38397026a26ba0c3c85b0a8221e413485da814714fc051414986aa23a4102412181e60d6206ac149072500961818c32803f06a406a834f19f20d541988221003e0094090815b02a2145c4ee41838d42249c29d417d91da0e4a0bdc3210762003a0bbc98f04ed058e0cd81628287218c42d8861028621c2060c85b10c2030443840af80d20684057815a82e308fc6c9416f88ee15120b4c87510de0e0c1f9818c82cb006c425414b86c61a3c0168ad6828b03cc284413389060e240cf803f02ed04ae0d6819d126a10e41f140b1816a055202cc46908ce035c0b88059025604940aa8441016205142644127826a065a02cc46908ce035c02c40ff827a06840ab8935055e0e4a072c1ad051d0306060858b115d034625e803f0d0d032609a861a8093038c02484690a02118c0b240a58aa201bc0ad409b851e04d403d406781fe05a202cc16502e101260718469009100fe0f38879007e171c43a8cd30c62149421f800d10de026c42d81f701ca28542fe85da807f10fc0068059013621d401f885a801b079c43c86310a4a003442d80670b8e02ec06c8871067a212a033c1e710f2003442d86310a4a019c25681f301b215242f188b30ab6218a033c87503ce21e4006885b0c621494033884b067a11a443840678a4a079c43c800d10b6334c0728066807f12b401f8870801b15542928631049608cc42982e7001a079c43c80a510c102e61258233001a14940f384ad0176214c43c8cd304ea21d204dc09b0186017204dc00d0a4a079c04d8871095a141c43c85c710ea21bc669859103d5026e02c800d0136069c43a409b80f218c429281e710f221d4672886e80f334e4425400d801a049a02cc4b10b8d015e1888236801b092c006833301a2015c02c8311046604cc247868880b30974006833301a20e44320852106a1015e12e8629001a0ccc04d862b072219041c4841501920162006c09b04ba18ac1c886290c8201e434d869900ae00341c48059036e119c1a440598372016202bc20100ae002a006c0790d36026c12e83910c82092c00683770846120c14e84630d1213344d7814b030605f4667805990c2079c43c886306420ecc425887502de2ac2006c09b04960e9402c838f049e1a24006849307cd01661d2869b0136097431586290c82001c0e782490ade016405c84c506a102e634c869b191a0d2405a81b910c208444294059895a120c2318d5b099a01642244079813609743138629095a092c239807901720dcc2118483053a08cc23184cd030e356c00381cb097e05ec02cc14b00b1061e1c781ee817301e41c4842280f3026c12e8627072218a4320841707e219f433d8389082a01e41278d5303a501e611282dd021e14940f3886100f21aa418b832f0a6e1db443c80b910e901e625680790ada12ec266818703ce21e4425885310ea21bc07984ed02de01040d7409b84ba189c314824b065a312c1d784c1097e129425d837106a2002c00f802502f616c421188f5082e093433e867b0ade026c293425d88e612b422b40a5814a218a128c1e710f1092e23986250962115a11bc1b107d508ce30984831205085e34482790916016a02ec1b709120fac180805d135d05ee24183890895049e244855505ce01dc43884730c6214940f381b107d60acc1888301135e05ec02e8127042a02d45298878824f0d540a8802500e101760c1812701aa01741aa421589ce212a03bc07700ea0f3c1a241b98aee0e6c03a848b0372145c2b684cd08d213fa108c86f10c6212c2768a888413218c635884a83df07bc28981cb041107be0f78209985a093a0f7c6890a820ea419881cf06d607bc241842283fb21d44378853093a212a0f7c8c309e9074e19881cb09820d4209fc457027e22f20e6c3010c91050622a8079052a05020e5c3a914c5071e1888c32837f115409e8471051e0e6c0d6829515f205520d0c06902ad067e1c484d8832f055c1558392831b07c44cd8c3e8313107c2768430830b12b4490418184662c3a0bfc53f124105c606b846909a105be29280b882d713c40208b5913c5) (ReplayFast.packedGroup 6 0x420c1c58f002105f62a98010820b04140084171836a0042025c04b002105be4da801082d30b3c008416784b200420b2c337002105761e3801082ab25c4008414f864a00420a6c2a90021052e1ef801082930f5c00841478b8e004207cc0f9002104ce401801082570794008412789ee0042090c1ff0021018e031801082330464008411b82ba004208bc36d0021045648d80108227261c00841079366004207ec4e30021037e428801081bb128400840d5891a0042068c46b002103264d28010802b005438340c793820042062c5c9002102fe10180108177183400840b988160042058c40d002102be20980108157170c00840a58b8a004204fc5cb0021022e2d080108113167c00840838be60042040c2310021016630780108077084c0084039880e0042019c01118960cdc19280d307fe08c4211821b01f22e4420b80cb01fa241c28f84568057128c0b3401b90b6006c42580dd0022245c301402580220c94062401b887e006c42d801101c6218401284690362055409680f303f6218c197813912450096071886104aa00945558862804b0044192833701a60fbc197835306da11c4305805308ae171c1d6821c803f004405d83250462178c059868280370044083833710b6214c06389c1042623841e3835102e2314200ac5a9002310fc00f88790072005443a805900660204008885b03e21804431808b0065004643a8059002a00e4040885b03e2006c2fc826d002a00e4040885b002214c4294887500b2006c2fc80250c6218cc01588630bc60ef402283e0805721d43d580830eca1bd43b387e30ebe23943bb81f100222bd418d820b11ee00ec2ae826b09d6022200dc01b10e200ac02c887500720054040885b03e21804431808b802a0204008808b0c62051c669408b802a015e1de8161008a015c2f18cb905120e4c0a682b8805700cc43a8059002a00e4040885b03e20094015826d0022157404f402b802214c4294852500720164012801b002a21d4438808110b607c4015809f0116185c1fa8cf1059a218a04fc0110a6214a443a86330f5633c441d80828117006c4388383002200540a38cd308ae022c0d5408383e2070c45a40598b6a00e643c8861002221d400a8025006600e4283885b00b201b608d8cb9025601962f1805d00ae0e4414682b900d2053c31f405990c60ecc04e809f0a52186406f8293105a18d202bc05d014a324201cc8790066005401c885b01c60522022c19d035a10e449a807b050e035415c403990ea07c4008801510c20274431812b05d5009601280150b75009600f884b006600540b2887910c200e401288528073004442d80150352035c05282551332019404e853f0bc6218c22b8cd3051a046c15a84af00da088a019c8710037006c019402b8aba004200dc4290023006c008887080370054001886b005606cc00a800310d6006c2dd886080370054001886b0056006c43180591332216c18d81b710ea0ecc0f38879135a029c022875f110a09ec44d8777106626545e685e307ce020c3618631168200e415c850300ad020e43a8863002a00ac00d885b03ce21e402c8999135a22144198bcd0ebe226c4ca877707660c6c001886b0a4a14ac0ca8b4102d101660158003037621aa026c127087100ae01580ab10c100ae001886b03620054175884b000621ac0d8886307660c8402c803f0056120c0c984bc8057016401f804d01060044001886b036201e42db847b00550166431804d000621ac00a88750bc602bc24180590d1620141c487750eb502be001886b036200542f1804d04aa020c03c802b08f61a1c34580af074611bc2588282815f00442db402b909621bc020887507e60e0c12a81fd086a14cc3d2879d0df600aa055c0030aaa21aa041c01510f2155c16086b080b3120c343868b0cc617741c44011887e005400881b708d2035c02e8058809324d422e40118b9a0044024885a8103260c14b8d92802300542dd801080bf292c24580af09790046026884b10de010443a81f1070616f4430805f10c626b41d983050ebe1d9444288e50dea20cc00881e080bf00541154049802a06c4024405d8236056c0aa806d05b1015e0378456809b214c21f801500870c1c11b4033803e21e2016c07b050e0e4a00fc015008500665548364802b005400f8871005a006421f80330aaa06c423480e310c2056c0aa893d025a03cc3e984cf03f61a7c2518863026a24d41e0804c803f21d400c801f006610fc016886f020e12ac03c83f30c7215540d8805710c2214c0f68383008216fc3f887f90f8a1d7421a847b150213fc2dc402d803210fc02e887108c600b414e84fd026605bc2568282805b007c00c843f00ba21c400a802d10a6118c2418033020e21d431c86bb04ea14942d184b5034a15bc4d7856d03e606143438d9315a6198c170889f022e218202ec019090610fc0198107003e21d42aa81b110c2015c429805d07120854079805f0b2e156454087cf0f8e1bec3ba87f3132a218c040814b06bd02060d883d1073e0ee41dd80c90162020202fc019007e11bc2588283033d017643a81ed0032120c21f801f0c721aec44f89ef0cc60b8c34383e701a207cc2cd404d8ada173a019c019087e0054425805d0032030a006c195001a106a016c01903ce0054241841b0172118c0f985a3096a06942b6402385ce))) (q (ReplayFast.packedGroup 6 0x27c00d809703b6008e3008862800f051c0b4400190f2000c003884b10b621844298001045e008c0de801f149207a411d875f0eca0b94176889b0dea142413380351415007e04580390336053404f84a30a7e18c400f84cf10c602d40354023800600e465c80f30a121db44418a49002e154429f8cd308ae022404f81db0089005e26786a3094634840cf8101071a115a003c613007205bc00b8cb9192600e40b884cf094a0632001c003000e00865668983019a045a001c541087e216c43c8023005200b40018021000e292c0db8c4b02ca053c18a848b0d1600fc0a3859708461474201836f1afa0da40498152804300b442d8879004600a4001800708460084087400387a2001c2da81e910de000c438884b0a9213c40208aeb13921d7c3b387650eee1c7c37b86f50eaa05ac088817501d2053c015804d04c60e7c1de803310c618ec18d8b40809b001c2da80030056098c112837b00662e4431881d480670a8c15382c500fe2c3a015c2e50b2500a621f85bb000d00963918198802b06c4387816119a6115c237806f02ae013400a805c804710fc01288790056008a013c3bd0269009643c885b000e16d4001884b071221c40b2802703d227244428833004a2e4405c88cf0155009643c8025087e0e240038c4b02ca120c064810508ae12c42968596804f009421f838900c9009642d884b000630944384021829e312c0b2836f06d60b7c18a867718c203e200dc3390356027a00ac2bd005204e40734007802a069421f80270066014c013801502ca1144001814f00c600fc041843f0042006c0d885b700ee19fc33a83e70b06114416e824f000e0092013c09d07122184010886307660c84425843f000621c4029848316ea15642588596804310fc01080270067014c0018165029e051c03180ab039a11e4236856f0b6d009e04e8021887e005435b8455065e00cc09e81d11221006e00a843f00a6008200ac85b0036005403a8863004e21841d98147029e10fc029800302ca028c053846f00c5029e21f8053029e051c0e6885310c2108c0c18663075a115c23c81b30b2e178c2ac80a91491028e0298483032a04142378456813b014c0b28483020a01ce0648456802b216c03a886310a6009c0a78053087e096c43088630766140c0018871093201cc52481e90ebe029c498889b05a209fc1408995002a03dc07a872880e7053c0394075887e014c173401b887e006c20a8053062206cc22b81470c39006e21f801b10c6216c02980c3004f21841d9800310e22abc425401b90b6014c04e8075082a0c440d9800302ca1adc06180270d36018c01f801a804f000c02980c31096009c29280c0804f216c04e8053030a10540018165021a06340628027027502761888053082a2184001887109060684006803f1096165c2ac815e8047053c0e940218076059420a80c50006008c1888113004204aa03ac41500e7000c0b280d080cb120c2f180810d15014e2a0802c8067261407e402d90f200ae001811c804b01c403d813702ad007e09e80ff035a067449a802c803706fc09e83be8007150421f8025000621e400d833f0056007c23381b701b60ed403a82f2803f0bf46258165029e00cc211836b003e198c31881d68067053c001803909f2014c0d184a317920ed2015c0250066000a00fc1490a8603e2001c54100ca006c43c800306ae176c6258165003e18c435f88390ed2274c431802b028d007e0c383570bb6095419f81490a86108c07c400380ca006c425843f003e02041ab85db030e21bc02084f3000210fc0018165029e06e405581db07da015c431831b135a1d7c3b387650eee23943ae86f515ea082c650807304d5023605780e10bc101962a08025887e21e4046801b067e2184012814f02ca119c0db800900ca007c0618423080a1a64083821f039e064c1bb84ad016619d4259401f8296007a032c00908ce053c0b2814902fa00fc08d84b30972122c33a847f084601ec1248376804b006c18c802503b6035c0d48065141a35043af88850a6214a4472883318520902032c09d00ca218a012c1b903c220e43b48a4910a60c440b2814f018e034c012817d018a09c413c8243094608fc0288d87001601ec06580fb027e049435084c31576113a046c08d10f10246251813d01462082046c0cf003602340ed8861141a2214419814f0ebe239418c84ab1a821afc61486310c7602440d881030a0614140e681930dae354c1cf844e81232214419875f11ca2fec120408d8036033c43081490c6202342078852811b05940a780c5015e05f429f84a302ba0c440f2823f04e6016c048808d0276048a0f2c165029e0314057817d0a7e128c00584710247218c0a7816503c220b43bb88e505f21a542ea4045813a218c02282ea819f006c43c81b90336053c0b280810156048c0a5801f03b6218404e8863019e0114032401b803621a442d401197fa00420f0c2bb0021034e06980108203040400841dd8c8a0042059c0b300210756208801080a7014c00841d3844e00420e5c3090021070e2af801083770d0400841b98c4600420dac923002106ce0ee8010835f083c00841ab88ca00420d3c21900210696302801083430ab4008419f843600420cdc2070021065e30380108327182c008418d989e004208fc11f0021005e00b8010830f0e2c00841858b0a) (q (ReplayFast.packedGroup 6 0xc10b8005003a07740da40038012000a005c00b001a004c430800719f6218c001822f0aba0e9c63e40138006002c00685fb10c208bc3e5884a801f000c11788630eb60ecc3b68771060a1de437a85ef0536095a006c01110a6218400381bb01be0894104400b800221ba003c00702f2002c42d8007001a003c008c1c710a5003e00188610002237411d8a4905c61d7c44d8a5b073e0d72006c00310c20c640db80430102178c0068853073e296c3b688830ef20d0c0ed82bd056a01a413d8049117d001e00380031096000443785b50082216c46e800b07a2003c438854900f200440f48a0113921d9c3b2871f0dea05ac015826a8023002c04085e3001a00541e183c51496122c03482fb057218b41ec400f8006000443785b5008223741e8841f09da003c0f4801114020d2c3b387650e3e1d7437a8111010e099c07882908023000c0f484ed083e11a40d88041016a004443189d30ebe1d9c3b281730eba1bd4645818908660c2c3db84590909004619a8133004d003e23481b1001a01b402f4007801609440018861109600044378007172e214a003c00b03620954188885b10c20c64425800110de002c1e88043001e21c42a4807913d21d7c3b3876511361ddc37b875502ea004443183b3132a001c5978381021203ac09880250dc61cb4030808503ea04a41534011800627a43b3871f0ebe226c18c83d106ba0e7c49a82f5177e17c403e8c5d01de0602007c00300860004437841f01e613b40078863076607ec4ca882501421db43b980bd0ef21e8408484db09ba127c2b286e2801f11a4188835d073e24d4412848b016a072c0488146801b178c1ae40078006216c2ed83191096001c0ec8a250ebe03ac01e8037113605ec00786e506b6078c55a400b8a82346c29c88710006003400583570002004442d801310f221bc2ed8a9d09d2005c00f8862802f000c3ff86650cce107c5fa831b03d2274c300875f0ece14c43bb88e50eba1e8c11c85e48027216c04085e3035201b41f08863073e292c18d898100d2211c15c877d13e1004642d8011000600340058357000221e4425886f0bb613cc0208a9d002602d405b80bd09be107c2ae87ff17ea199c33280170a4a179c475847d0902188200bc003083e132c2f08017092e0fb40de891f08fa221a009c00303d20d2c5008765110a06440c586f51066099c097822d0e150046001800d0016216c000886f153a000c1ab85db10960004437804109e621e404085e300ae218c26f841f0aba070400880170a4a1b040e486010bce23ac41c801303be12040c5876917dd005e04681c48023000c045819b01aa037404f845707da05fc0c480b505fe1e92006c5b3001714e4001800b000221e442d886f10e22184429822f001a000c0f48246801b0c64036801110c5002e438800b10b601642ec800d10f100461d9802913020064423883f0efa228c36086150d7d00360018311009606a406b844f073e05dc028893510c60034008818d094a005c29285510d8201c441686fd02a1005e0ad84cf016201c2008c00302ee014406b827105ba004403d817d0a7e058a006c003010206bc15a838504e1002e02c885b04aa1764005887910c2005c00d8023001a218a011c84b076600a430c8023000d00a64c0896917f5008e05b80bd07661864023802f105a20e4393877702b22cf200dc5250aa214fc6a0845703b6070a00bc255016a32e4003808b017e22145f580a4801b000404685e112c202c40068457038633a40c68c3714750036099813d01ca0242005c003062200040408127035e0af405782b500d20e1402d82728003059c000400985be0ca2003c5b50129000600381a50002001c42d8003121a006c004819501b2120c05d8a4d05c60cac22480310132000c0f48861045e063c5244009801a214a003c001000e212c001802110c2006c1738863064202ec658800910e206c403b875b07661db43b987790f420e04096800b08de00fc08c8005019a008a005c483157a12f2004c46308d2038c0aa4007800221e400d885b1096001c0f481b10012120c438854913921d7c3b3876511361bdc37a80290016218c18d8cc900061f1425984bd09c215640ba8bd11342126407688c5163628442e885d71565002e05d870f066a002c013801708ad00a6001885b1096051443040078b6a214c004841b028e001c0a14015877a005200dc0bb00c9000600088790852006c438402380e2054200dc0bb0035007e0d483bd0e1e13541f08067135d006e01c84f901ae04540b781968003000400d88791096008408588608037000443c885b184a212a00bc69d0191002e1de8335041a1ad46748a7105e2026c16d816c800f11c40c68003027a11c422a8613000e05040058a47009e09cc129831319ed001e09e86b708aa184c04580ad0676026c187805506260e6a000c871000600e4000886901c6001c26785250aa214fc69b8457109632c4430822f01e6005c431832118b20d8200bc00301c6001c434832f063e0482003c4a5023d0006000887910b616d4003808b003e07a400d801710c5006e4d6888510661afc3188168802f001c045870f003601ca003c5b5002e07a400385250aa214fc22b80230037022419a83bd14e205a2003ccb90072133c35184a3000d005e65c8039002e14942a8853f19a6115c04481010016) (ReplayFast.packedGroup 1 0x10fc0038021000e0694001800b000221bc430884b000a0b9c0074005800e02040d385e3011d000e008800b000e0004429803b00b2070c06f83110256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h28 h30 h43 h56 h58 h60 h61 h63 h64 h92 h94 h120 h122 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u78 := (R (R (R Z3977 u14 14) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,Z892,Z1749,(R u120 Z2674 120)⟩,⟨(R u7 Z339 7),Z1032,Z2029,(R (R u120 Z2906 120) u128 128)⟩,⟨Z531,(R u120 Z1217 120),(R (R Z2274 u107 107) u124 124),Z3375⟩,⟨(R u71 Z749 71),(R (R Z1470 u30 30) u61 61),Z2479,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2716 37)⟩,⟨(R u1 Z392 1),(R Z1097 u30 30),(R u57 (R u43 Z2080 43) 57),(R u121 Z2941 121)⟩,⟨(R Z593 u92 92),(R u57 Z1248 57),(R u101 Z2322 101),Z3439⟩,⟨Z790,Z1555,(R u121 Z2523 121),Z3656⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,Z948,Z1857,(R u120 Z2780 120)⟩,⟨Z456,(R u7 Z1135 7),Z2150,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨Z641,Z1296,(R u78 Z2365 78),Z3509⟩,⟨(R u1 Z817 1),Z1582,Z2586,Z3713⟩⟩,⟨⟨⟨Z259,(R (R Z4047 u60 60) u124 124),Z259,Z259⟩,Z986,(R u37 Z1912 37),Z2804⟩,⟨(R u78 Z484 78),(R u71 Z1175 71),Z2223,Z3319⟩,⟨(R u7 Z710 7),(R (R Z1365 u28 28) u59 59),(R u63 Z2392 63),Z3564⟩,⟨Z868,(R (R Z1653 u92 92) u94 94),(R Z2619 u59 59),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,Z1753,(R u120 Z2680 120)⟩,⟨(R u7 Z344 7),Z1054,(R u120 Z2051 120),(R (R u120 Z2910 120) u128 128)⟩,⟨Z547,Z1222,(R u37 Z2285 37),Z3388⟩,⟨Z764,Z1487,(R Z2485 u128 128),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1819,(R u101 Z2734 101)⟩,⟨(R u1 Z401 1),Z1103,(R (R Z2112 u97 97) u107 107),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z597 u92 92),(R u57 Z1254 57),Z2332,Z3446⟩,⟨(R u78 Z796 78),(R u63 Z1560 63),Z2541,Z3663⟩⟩,⟨⟨⟨Z180,Z3944,Z180,Z180⟩,Z956,Z1869,Z2786⟩,⟨Z469,(R u7 Z1148 7),(R Z2164 u122 122),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u78 Z680 78),(R (R Z1313 u30 30) u58 58),Z2369,Z3519⟩,⟨(R u1 Z825 1),Z1591,(R Z2591 u122 122),Z3719⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4074,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z995 u28 28),(R u101 Z1932 101),(R (R Z2829 u39 39) u56 56)⟩,⟨Z493,Z1187,(R u43 Z2228 43),Z3324⟩,⟨(R u7 Z719 7),Z1384,(R (R (R Z2429 u103 103) u107 107) u127 127),Z3570⟩,⟨Z875,(R (R Z1657 u92 92) u128 128),Z2641,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,Z904,Z1757,Z2689⟩,⟨(R u71 Z365 71),Z1064,(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨(R Z570 u28 28),(R u120 Z1226 120),(R u101 Z2304 101),Z3424⟩,⟨Z776,Z1493,(R u57 Z2490 57),Z3635⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z932,Z1842,Z2753⟩,⟨(R u65 Z424 65),Z1121,Z2135,(R u121 Z3137 121)⟩,⟨(R (R Z621 u5 5) u14 14),(R u121 Z1270 121),Z2343,Z3469⟩,⟨(R u78 Z800 78),Z1565,Z2548,Z3670⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R Z966 u67 67),(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨Z476,(R u71 Z1161 71),(R Z2169 u122 122),(R u63 Z3231 63)⟩,⟨(R (R u78 Z699 78) u94 94),(R (R Z1338 u92 92) u122 122),(R u78 Z2373 78),Z3527⟩,⟨(R u65 Z843 65),Z1606,Z2597,Z3733⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4137 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1018 u92 92),(R u101 Z1938 101),Z2845⟩,⟨(R u43 Z500 43),Z1199,Z2238,Z3333⟩,⟨Z728,(R Z1388 u92 92),Z2437,Z3577⟩,⟨Z879,Z1724,Z2645,Z3775⟩⟩⟩,⟨⟨⟨⟨Z61,Z3825,Z61,Z61⟩,Z908,(R Z1761 u97 97),(R u37 Z2703 37)⟩,⟨(R u71 Z370 71),Z1076,(R u57 (R u43 Z2067 43) 57),(R u121 Z2937 121)⟩,⟨Z576,(R u57 Z1239 57),(R u101 Z2313 101),Z3432⟩,⟨(R Z782 u14 14),(R Z1497 u94 94),(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨Z157,Z3879,Z157,Z157⟩,(R Z943 u3 3),Z1846,Z2771⟩,⟨Z444,(R Z1126 u94 94),(R Z2142 u58 58),(R Z3155 u127 127)⟩,⟨(R u78 Z631 78),(R u121 Z1277 121),Z2358,Z3503⟩,⟨Z804,(R u63 Z1571 63),(R Z2563 u58 58),Z3707⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4025,(R Z188 u67 67),(R Z188 u67 67)⟩,Z973,(R u37 Z1906 37),Z2796⟩,⟨Z480,(R u71 Z1169 71),(R (R u43 Z2193 43) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R (R u78 Z703 78) u94 94),Z1353,Z2382,Z3536⟩,⟨Z859,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2613,Z3756⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4165 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u92 92),Z1957,(R u120 Z2895 120)⟩,⟨(R Z514 u3 3),Z1210,Z2264,Z3338⟩,⟨(R u71 Z742 71),(R Z1392 u92 92),(R Z2460 u64 64),Z3591⟩,⟨Z883,Z1732,Z2651,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3791,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z894,Z1750,Z2676⟩,⟨(R u7 Z341 7),(R Z1046 u5 5),(R (R Z2034 u39 39) u56 56),(R (R u120 Z2907 120) u128 128)⟩,⟨(R (R Z541 u67 67) u107 107),Z1219,Z2276,Z3382⟩,⟨(R u71 Z751 71),(R (R Z1471 u30 30) u61 61),(R Z2482 u128 128),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R u65 Z66 65),(R u65 Z66 65)⟩,Z914,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u37 Z2719 37)⟩,⟨(R u1 Z395 1),(R Z1098 u30 30),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨Z594,(R u57 Z1250 57),Z2325,Z3441⟩,⟨Z791,Z1556,(R u121 Z2525 121),Z3658⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3884,(R Z162 u3 3),(R Z162 u3 3)⟩,Z950,Z1865,(R u120 Z2781 120)⟩,⟨Z460,(R u7 Z1139 7),Z2154,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨Z644,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2366,Z3510⟩,⟨(R u1 Z819 1),Z1584,(R Z2588 u122 122),Z3715⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z4062 u60 60) u124 124),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z991 u28 28),(R u37 Z1913 37),Z2806⟩,⟨(R u78 Z485 78),Z1182,(R u43 Z2224 43),Z3321⟩,⟨(R u7 Z713 7),(R (R Z1366 u28 28) u59 59),(R u63 (R u43 Z2394 43) 63),Z3566⟩,⟨Z869,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2620 u59 59),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3795,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z901,Z1754,Z2683⟩,⟨Z360,Z1056,(R u120 Z2053 120),(R (R u120 Z2911 120) u128 128)⟩,⟨Z551,(R u120 Z1223 120),(R u37 Z2291 37),Z3390⟩,⟨Z765,Z1488,(R Z2486 u128 128),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1839,(R u101 Z2736 101)⟩,⟨(R u1 Z404 1),Z1105,Z2117,(R u121 Z3040 121)⟩,⟨(R Z598 u92 92),Z1256,Z2335,Z3447⟩,⟨(R u78 Z797 78),(R u63 Z1562 63),Z2544,Z3665⟩⟩,⟨⟨⟨Z181,(R (R Z3957 u60 60) u124 124),Z181,Z181⟩,Z958,Z1870,Z2788⟩,⟨Z470,(R u7 Z1149 7),(R Z2166 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u78 Z682 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u78 Z2370 78),Z3521⟩,⟨(R u1 Z827 1),(R Z1603 u127 127),(R Z2592 u122 122),Z3721⟩⟩,⟨⟨⟨(R u78 Z288 78),(R (R Z4076 u60 60) u124 124),(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z996 u28 28),(R u101 Z1933 101),(R u120 Z2833 120)⟩,⟨Z496,Z1193,(R u43 Z2230 43),Z3325⟩,⟨(R u7 Z720 7),Z1385,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3572⟩,⟨Z876,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2642,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z905,Z1758,(R u120 Z2692 120)⟩,⟨(R u71 Z366 71),Z1067,(R u120 Z2057 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z571 u28 28),(R u120 Z1227 120),(R u101 Z2307 101),Z3425⟩,⟨Z777,(R Z1494 u94 94),(R u57 Z2493 57),Z3642⟩⟩,⟨⟨⟨Z152,Z3876,Z152,Z152⟩,Z935,Z1843,Z2758⟩,⟨Z436,(R Z1123 u94 94),(R Z2138 u58 58),(R u121 Z3138 121)⟩,⟨(R u78 Z626 78),(R u121 Z1271 121),Z2346,Z3477⟩,⟨Z801,(R u63 Z1566 63),Z2553,Z3689⟩⟩,⟨⟨⟨Z185,(R (R Z3996 u60 60) u124 124),Z185,Z185⟩,(R Z969 u67 67),(R u101 Z1892 101),(R u120 Z2793 120)⟩,⟨(R u78 Z477 78),(R u71 Z1163 71),(R u43 Z2183 43),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u78 Z700 78),(R (R Z1339 u94 94) u122 122),(R u78 Z2374 78),Z3528⟩,⟨(R u65 Z845 65),Z1614,Z2600,Z3735⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4150 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1019,(R u101 Z1939 101),(R (R Z2858 u103 103) u127 127)⟩,⟨(R u43 Z503 43),(R Z1205 u56 56),Z2241,Z3334⟩,⟨(R u71 Z736 71),(R Z1389 u92 92),Z2439,Z3578⟩,⟨Z880,Z1726,Z2646,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,(R Z1763 u97 97),(R u37 Z2706 37)⟩,⟨Z386,Z1077,(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨Z577,(R u57 Z1242 57),(R u101 Z2316 101),Z3433⟩,⟨(R u78 Z785 78),(R Z1498 u94 94),(R Z2511 u33 33),Z3652⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,Z944,Z1848,Z2773⟩,⟨Z450,(R Z1127 u94 94),Z2144,Z3158⟩,⟨(R u78 Z632 78),(R u121 Z1279 121),(R u78 Z2359 78),Z3505⟩,⟨Z809,(R u63 Z1572 63),(R Z2565 u58 58),Z3708⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4031 u60 60) u124 124),(R Z189 u67 67),(R Z189 u67 67)⟩,Z974,(R u37 Z1907 37),Z2797⟩,⟨Z481,(R u71 Z1171 71),(R (R u43 Z2194 43) u59 59),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R (R u78 Z704 78) u94 94),Z1358,(R u43 Z2383 43),Z3550⟩,⟨Z864,(R (R Z1630 u30 30) u64 64),(R Z2615 u59 59),Z3758⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1023,Z2011,(R u120 Z2897 120)⟩,⟨Z520,(R u120 Z1212 120),Z2267,Z3339⟩,⟨(R u71 Z745 71),Z1393,Z2466,Z3593⟩,⟨Z884,(R Z1734 u33 33),Z2657,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,Z1751,Z2677⟩,⟨(R u7 Z342 7),(R Z1049 u5 5),(R (R Z2035 u39 39) u56 56),(R u120 Z2908 120)⟩,⟨(R (R Z545 u67 67) u107 107),Z1220,(R u37 Z2278 37),Z3384⟩,⟨Z754,(R Z1473 u61 61),Z2483,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u101 Z2729 101)⟩,⟨(R u1 Z396 1),(R Z1101 u30 30),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨(R Z595 u92 92),(R u57 Z1251 57),Z2329,Z3443⟩,⟨Z794,(R u63 Z1557 63),(R u121 Z2529 121),Z3660⟩⟩,⟨⟨⟨Z178,Z3885,Z178,Z178⟩,Z952,Z1867,(R u120 Z2783 120)⟩,⟨(R Z462 u14 14),(R u7 Z1141 7),Z2156,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R Z651 u69 69),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2367,Z3512⟩,⟨(R u1 Z821 1),Z1585,(R Z2589 u122 122),Z3716⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4070,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z992 u28 28),(R u37 Z1914 37),(R u63 Z2817 63)⟩,⟨Z486,Z1183,(R u43 Z2225 43),Z3322⟩,⟨(R u7 Z714 7),(R Z1367 u59 59),(R u63 (R u43 Z2401 43) 63),Z3568⟩,⟨Z871,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2639,Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,Z902,Z1755,(R u120 Z2685 120)⟩,⟨(R u71 Z361 71),Z1058,(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨Z553,(R u120 Z1224 120),(R u37 Z2294 37),Z3395⟩,⟨Z768,Z1489,(R Z2487 u128 128),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,Z1840,(R u101 Z2742 101)⟩,⟨(R u65 Z415 65),Z1109,Z2124,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨Z599,(R u121 Z1265 121),Z2340,Z3449⟩,⟨(R u78 Z798 78),(R u63 Z1563 63),Z2545,Z3666⟩⟩,⟨⟨⟨Z182,Z3981,Z182,Z182⟩,Z961,(R u37 Z1876 37),(R u120 Z2790 120)⟩,⟨(R u78 Z472 78),Z1151,(R Z2167 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u78 Z683 78),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u78 Z2371 78),Z3524⟩,⟨Z833,(R Z1604 u127 127),(R Z2593 u122 122),Z3722⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4105,(R u78 Z290 78),(R u78 Z290 78)⟩,Z999,(R u101 Z1936 101),(R u120 Z2836 120)⟩,⟨(R u43 Z497 43),Z1194,(R u43 Z2232 43),Z3327⟩,⟨(R u7 Z722 7),Z1386,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3574⟩,⟨Z877,Z1712,Z2643,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,(R Z1759 u97 97),(R Z2697 u124 124)⟩,⟨(R u71 Z367 71),(R Z1072 u69 69),(R Z2059 u103 103),(R u121 Z2935 121)⟩,⟨(R Z572 u28 28),(R u120 Z1228 120),(R u101 Z2310 101),Z3427⟩,⟨Z778,(R Z1495 u94 94),(R u57 Z2497 57),Z3644⟩⟩,⟨⟨⟨Z155,Z3877,Z155,Z155⟩,(R Z938 u3 3),Z1844,Z2762⟩,⟨Z440,(R Z1124 u94 94),(R Z2140 u58 58),(R u121 Z3149 121)⟩,⟨(R u78 Z628 78),(R u121 Z1274 121),(R Z2351 u14 14),Z3488⟩,⟨Z802,(R u63 Z1568 63),Z2560,Z3690⟩⟩,⟨⟨⟨Z186,(R (R Z4014 u60 60) u124 124),Z186,Z186⟩,Z970,(R u101 Z1901 101),(R u120 Z2794 120)⟩,⟨(R u78 Z478 78),(R u71 Z1165 71),(R u43 Z2188 43),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R u78 Z701 78) u94 94),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u78 Z2375 78),Z3531⟩,⟨(R u65 Z849 65),(R (R Z1627 u28 28) u30 30),Z2607,Z3745⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4155 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1020 u92 92),(R u101 Z1940 101),(R u120 Z2888 120)⟩,⟨(R u43 Z509 43),(R Z1206 u56 56),Z2260,Z3335⟩,⟨(R u71 Z739 71),(R Z1390 u92 92),(R Z2456 u64 64),Z3579⟩,⟨Z881,Z1727,Z2647,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,Z1765,(R u37 Z2710 37)⟩,⟨Z387,Z1080,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z579,(R u57 Z1244 57),(R u101 Z2317 101),Z3434⟩,⟨(R u78 Z787 78),Z1499,(R u121 Z2516 121),Z3653⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,Z945,Z1849,(R Z2776 u56 56)⟩,⟨Z454,(R Z1128 u94 94),Z2145,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u78 Z635 78),(R u121 Z1280 121),Z2361,Z3506⟩,⟨Z811,Z1580,(R Z2566 u58 58),Z3710⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4035,(R Z190 u67 67),(R Z190 u67 67)⟩,Z977,(R u37 Z1910 37),Z2798⟩,⟨Z482,(R u71 Z1172 71),(R (R u43 Z2195 43) u59 59),Z3317⟩,⟨Z705,(R (R Z1363 u28 28) u59 59),(R u63 (R u43 Z2388 43) 63),Z3555⟩,⟨Z865,(R (R Z1631 u28 28) u64 64),(R Z2616 u59 59),Z3759⟩⟩,⟨⟨Z334,Z1025,Z2022,(R u120 Z2898 120)⟩,⟨Z522,Z1213,(R (R Z2270 u107 107) u124 124),Z3341⟩,⟨(R u71 Z746 71),Z1447,Z2472,Z3596⟩,⟨Z887,(R Z1735 u33 33),Z2663,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1752,(R u120 Z2679 120)⟩,⟨(R u7 Z343 7),Z1051,(R u120 Z2049 120),(R (R u120 Z2909 120) u128 128)⟩,⟨Z546,(R u120 Z1221 120),(R u37 Z2281 37),Z3385⟩,⟨Z758,Z1485,(R Z2484 u128 128),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,Z1818,(R u101 Z2732 101)⟩,⟨(R u1 Z398 1),(R Z1102 u30 30),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨(R Z596 u92 92),(R u57 Z1253 57),Z2330,Z3445⟩,⟨(R u78 Z795 78),Z1559,(R u121 Z2532 121),Z3661⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,Z954,Z1868,Z2784⟩,⟨(R u78 Z467 78),(R u7 Z1145 7),Z2158,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u78 Z679 78),(R (R Z1312 u28 28) u58 58),(R u78 Z2368 78),Z3515⟩,⟨(R u1 Z823 1),Z1590,Z2590,Z3718⟩⟩,⟨⟨⟨Z285,Z4073,Z285,Z285⟩,(R Z994 u28 28),(R u37 Z1915 37),(R u63 Z2824 63)⟩,⟨Z490,Z1184,(R u43 Z2227 43),Z3323⟩,⟨(R u7 Z716 7),Z1378,Z2412,Z3569⟩,⟨Z873,(R (R Z1656 u94 94) u128 128),Z2640,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,Z903,Z1756,(R u120 Z2686 120)⟩,⟨(R u71 Z362 71),Z1060,Z2055,(R u57 Z2927 57)⟩,⟨(R Z569 u28 28),Z1225,(R Z2299 u61 61),Z3412⟩,⟨Z775,Z1490,Z2488,Z3633⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,Z926,Z1841,Z2748⟩,⟨(R u65 Z418 65),Z1112,Z2130,(R u121 Z3136 121)⟩,⟨(R (R Z620 u5 5) u14 14),(R u121 Z1268 121),Z2341,Z3467⟩,⟨(R u78 Z799 78),Z1564,Z2547,Z3668⟩⟩,⟨⟨⟨Z183,Z3982,Z183,Z183⟩,(R Z964 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2791 120)⟩,⟨(R u78 Z473 78),(R u71 Z1158 71),(R Z2168 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u78 Z687 78),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2372,Z3525⟩,⟨(R u65 Z840 65),(R Z1605 u127 127),Z2594,Z3724⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z4111 u60 60) u124 124),(R u78 Z293 78),(R u78 Z293 78)⟩,(R Z1017 u92 92),(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨Z499,Z1196,Z2236,Z3328⟩,⟨(R u7 Z723 7),Z1387,Z2435,Z3575⟩,⟨Z878,Z1723,Z2644,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,(R Z1760 u97 97),Z2700⟩,⟨(R u71 Z368 71),(R Z1075 u69 69),Z2064,(R u121 Z2936 121)⟩,⟨Z574,Z1235,(R u101 Z2311 101),Z3430⟩,⟨(R Z780 u14 14),(R Z1496 u94 94),(R u57 Z2499 57),Z3645⟩⟩,⟨⟨⟨Z156,Z3878,Z156,Z156⟩,(R Z940 u3 3),Z1845,Z2770⟩,⟨Z443,Z1125,(R Z2141 u58 58),(R u121 Z3150 121)⟩,⟨(R u78 Z629 78),(R u121 Z1276 121),Z2356,Z3501⟩,⟨Z803,(R u63 Z1569 63),(R Z2562 u58 58),Z3696⟩⟩,⟨⟨⟨Z187,Z4019,Z187,Z187⟩,Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2795 120)⟩,⟨(R u78 Z479 78),(R u71 Z1167 71),(R (R u43 Z2191 43) u59 59),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R u78 Z702 78) u94 94),Z1341,Z2376,Z3534⟩,⟨(R u65 Z851 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2610,Z3746⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4159 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1021 u92 92),(R u101 Z1941 101),(R u120 Z2889 120)⟩,⟨(R u43 Z512 43),Z1209,Z2262,Z3337⟩,⟨(R u71 Z740 71),(R Z1391 u92 92),(R Z2458 u64 64),Z3589⟩,⟨Z882,Z1728,Z2650,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,(R u43 Z1773 43),(R u37 Z2712 37)⟩,⟨(R u1 Z389 1),Z1089,(R u57 (R u43 Z2076 43) 57),(R u121 Z2940 121)⟩,⟨Z581,(R u57 Z1245 57),(R u101 Z2320 101),Z3437⟩,⟨(R u78 Z788 78),Z1553,(R u121 Z2519 121),Z3654⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,Z947,Z1853,(R Z2777 u56 56)⟩,⟨Z455,(R u7 Z1132 7),Z2148,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨Z638,Z1288,(R u78 Z2362 78),Z3508⟩,⟨(R u1 Z814 1),Z1581,(R Z2567 u58 58),Z3712⟩⟩,⟨⟨⟨Z247,Z4041,Z247,Z247⟩,Z980,(R u37 Z1911 37),Z2799⟩,⟨(R u78 Z483 78),(R u71 Z1174 71),(R (R u43 Z2196 43) u59 59),Z3318⟩,⟨(R u7 Z707 7),(R (R Z1364 u28 28) u59 59),(R u43 Z2389 43),Z3563⟩,⟨Z866,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2618 u59 59),Z3760⟩⟩,⟨⟨(R u7 Z336 7),Z1028,Z2024,(R u120 Z2901 120)⟩,⟨Z525,(R u120 Z1215 120),(R (R Z2273 u107 107) u124 124),Z3351⟩,⟨(R u71 Z748 71),(R (R Z1469 u30 30) u61 61),Z2476,Z3613⟩,⟨Z891,(R Z1737 u33 33),(R (R Z2668 u56 56) u60 60),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
