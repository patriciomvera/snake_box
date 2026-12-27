import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100066832859176) (lf 155653) (lf 155653)) (lf 55528894341157) (lf 116561924366468) (lf 1007667)) (node (lf 5436219409) (lf 10994736881380318601250) (lf 122060287819926) (lf 141304224555201)) (node (lf 12282224791) (lf 864788446912512144) (lf 15101321375) (lf 3309867)) (node (lf 10671579287) (lf 139100906021037) (lf 15638257893) (lf 3457381))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 6241755205) (lf 2097384)) (node (lf 29138736029715) (lf 130303739076749) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 972861642219094152) (lf 12282388643) (lf 9445746397716005126304) (lf 3473719)) (node (lf 53328528777233) (lf 35738356211759) (lf 8389501035) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 125356540198966) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 1513262256791060496) (lf 16980598971)) (node (lf 99516339626131) (lf 12819243183) (lf 53332555767837) (lf 3358995)) (node (lf 981886983952621714) (lf 1499191) (lf 13134568226422340206628) (lf 3178821)) (node (lf 123708011454617) (lf 105015911309471) (lf 130307900350637) (lf 3383707))) (node (node (node (lf 918820095555379332) (lf 1867876) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331913224) (lf 12544200349672429731860) (lf 1153060609606910172)) (node (lf 7822230218758660702340) (lf 4362477613) (lf 139103322218701) (lf 3391773)) (node (lf 1302559) (lf 105015911276715) (lf 108203214782563847118798886) (lf 3539285)) (node (lf 11476967587) (lf 869299194305052832) (lf 7449976937) (lf 126454038577176)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 2670663) (lf 13651140118577370775602)) (node (lf 11879587985) (lf 1053937981860438178) (lf 15101272277) (lf 3195139)) (node (lf 18143619751945) (lf 3557187619) (lf 53332690018385) (lf 3457325)) (node (lf 14966579351) (lf 139101174472885) (lf 1925227) (lf 3424615))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (lf 30239321546787) (lf 15906513101) (lf 2056315)) (node (lf 29139004497941) (lf 8707709974640019669132) (lf 16846151899) (lf 3326217)) (node (lf 32437673631771) (lf 1482805) (lf 6778806307) (lf 3391803)) (node (lf 53330676293657) (lf 4228341815) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 83572548509828) (lf 1523770) (lf 83572548509828) (lf 83572548509828)) (lf 127005875364007) (lf 5704933395) (lf 1711436586065690716)) (node (lf 99516339658901) (lf 12819226791) (lf 68725718556749) (lf 3277079)) (node (lf 10478164982626875768844) (lf 11437512780695877238806) (lf 128108474425541) (lf 3260743)) (node (lf 8265006124671624773784) (lf 864796144030826654) (lf 130307497500845) (lf 3539327))) (node (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (lf 1044931881915957412) (lf 117112149942421) (lf 1153060608667254972)) (node (lf 17044108140563) (lf 3288670225) (lf 121510330736797) (lf 3178785)) (node (lf 6375612447) (lf 9224227824150620029098) (lf 128108608643239) (lf 3277151)) (node (lf 1351717) (lf 1153027620096835744) (lf 7315529777) (lf 98966515908636)))) (node (node (node (node (lf 2483101701) (lf 98967589650476) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 1794253) (lf 1859763)) (node (lf 1812127763) (lf 26941055082509) (lf 15101272217) (lf 3293443)) (node (lf 10330573015638421454868) (lf 3691405331) (lf 12986944728738600517664) (lf 3391797)) (node (lf 35736342749213) (lf 103915996946589) (lf 109412288176133265261609002) (lf 3391851))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 15906611405) (lf 8389615675)) (node (lf 46732801155093) (lf 4228259887) (lf 53332555817045) (lf 3162383)) (node (lf 50029859659795) (lf 1387137825643986964) (lf 15369789603) (lf 3350935)) (node (lf 106113677910169) (lf 4228309023) (lf 8389501005) (lf 3375485))) (node (node (node (lf 24740957888517) (lf 1572928) (lf 24740957888517) (lf 24740957888517)) (lf 1384489) (lf 1794259) (lf 1711436586065690716)) (node (lf 117110136316053) (lf 1450033) (lf 105180088500219139439820828) (lf 3473689)) (node (lf 103914654638229) (lf 100617260679318) (lf 1062977070778040516) (lf 3260747)) (node (lf 1335331) (lf 175926223028272) (lf 7449960551) (lf 98966247473176))) (node (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 972894631594852500) (lf 1720442135784570974)) (node (lf 1252017190694215698) (lf 106114751783085) (lf 8265136760400524181660) (lf 3260711)) (node (lf 4228112407) (lf 106115557187765) (lf 1044962122311188646) (lf 3408225)) (node (lf 55528357404707) (lf 55531042021381) (lf 1657385142991847472) (lf 1277980)))) (node (node (node (node (lf 4630683653) (lf 1409068) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1679437) (lf 974903)) (node (lf 14161191059) (lf 97318390292645) (lf 15101272217) (lf 3449251)) (node (lf 119307280507029) (lf 12550840499) (lf 141302345490593) (lf 3522869)) (node (lf 18143888220177) (lf 1564735) (lf 15772442795) (lf 3441009))) (node (node (node (lf 22541666164741) (lf 105565330604086) (lf 22541666164741) (lf 22541666164741)) (lf 10847144907794660253730) (lf 1712209) (lf 8255266875)) (node (lf 46732801122309) (lf 7449468967) (lf 51133398294557) (lf 3293455)) (node (lf 102814874558611) (lf 103366241173652) (lf 1876069) (lf 3473729)) (node (lf 123705863938201) (lf 106115691405471) (lf 68726792429613) (lf 3473789))) (node (node (node (lf 9887797121271134789636) (lf 126456722931776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920688686960707141640) (lf 51133264076869) (lf 141304224768189)) (node (lf 117110136283269) (lf 4362477615) (lf 139103053766813) (lf 3195163)) (node (lf 8117414157133615939732) (lf 11585104751532957909034) (lf 1892455) (lf 3342673)) (node (lf 6644097059) (lf 175926222913568) (lf 909359) (lf 1245208))) (node (node (node (lf 3288473609) (lf 138553901154406) (lf 3288473609) (lf 3288473609)) (lf 58826892337187) (lf 14564253847) (lf 1720439936224313406)) (node (lf 100615985504407) (lf 106114751766673) (lf 6510338139) (lf 3522857)) (node (lf 10805829787) (lf 103916399665325) (lf 7047274597) (lf 3539297)) (node (lf 55528357437477) (lf 117111747289221) (lf 974931) (lf 126454307012636))))) (node (node (node (node (node (lf 286725) (lf 105564391079976) (lf 286725) (lf 286725)) (lf 55528357404677) (lf 125358017388676) (lf 811091)) (node (lf 82209907429036952849055752) (lf 102816082665643) (lf 122059885166742) (lf 17248821441)) (node (lf 819742003801809042) (lf 1466419) (lf 123160269373598) (lf 3326251)) (node (lf 12819095707) (lf 139100906021021) (lf 15638257833) (lf 3506533))) (node (node (node (lf 11074084997) (lf 138550008840236) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 5167947789) (lf 2097368)) (node (lf 46730922074131) (lf 6936768500368374268044) (lf 14967087323) (lf 3383707)) (node (lf 972865490711134344) (lf 12282388627) (lf 9445746396616225063072) (lf 3506487)) (node (lf 53330676293661) (lf 4362592311) (lf 7315742765) (lf 3359091))) (node (node (node (lf 92918464454789) (lf 126456051843126) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 15034097808) (lf 16846250171)) (node (lf 117108525670547) (lf 16040468655) (lf 68725987057741) (lf 3490067)) (node (lf 1286173) (lf 34638307581975) (lf 13134550210374361710628) (lf 3195205)) (node (lf 123708011454609) (lf 864796144299327662) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 253969) (lf 1884262) (lf 253969) (lf 253969)) (lf 128104447402149) (lf 12544182333624451366932) (lf 1153060609606910140)) (node (lf 7822230220957683957892) (lf 3288702993) (lf 123709890863261) (lf 3490077)) (node (lf 2214846491) (lf 105015911211163) (lf 108203214755541699262988326) (lf 3359067)) (node (lf 15235063971) (lf 1153027620231151792) (lf 7449976913) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 99517413499043) (lf 1884359) (lf 2056419)) (node (lf 1204243) (lf 1053944579064422562) (lf 1777877) (lf 3227907)) (node (lf 48930482233365) (lf 3557187603) (lf 53332689952801) (lf 3522861)) (node (lf 14966841503) (lf 106115557073053) (lf 7449976939) (lf 3457383))) (node (node (node (lf 13221601413) (lf 1474612) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 14832738501) (lf 1024123)) (node (lf 46731190542357) (lf 8707709976289488437388) (lf 14967070875) (lf 3178765)) (node (lf 32437539397651) (lf 1387137825643986964) (lf 7181492323) (lf 3440955)) (node (lf 53330676293649) (lf 4228341807) (lf 8389501029) (lf 3449251))) (node (node (node (lf 92368641532036) (lf 116560715481146) (lf 92368641532036) (lf 92368641532036)) (lf 1035923583082487970) (lf 1745107) (lf 208915598884972)) (node (lf 117108525703317) (lf 16040452263) (lf 51132995575837) (lf 3326231)) (node (lf 88521223397517) (lf 11437512784544503480342) (lf 130307766132933) (lf 3342663)) (node (lf 8265006124671624773776) (lf 860289795624386718) (lf 139104127393965) (lf 85772107743256))) (node (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 1044928033423917192) (lf 121510330671253) (lf 8255299679)) (node (lf 30238247673875) (lf 4362477585) (lf 139103053717661) (lf 3391779)) (node (lf 2080595991) (lf 9224227824150620029082) (lf 128108608413863) (lf 3318163)) (node (lf 24741763391523) (lf 1613893) (lf 1657385143260479568) (lf 100066027552796)))) (node (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 1925325) (lf 1728691)) (node (lf 82814444134824463330082835) (lf 11068532859376786292772) (lf 1777817) (lf 3326211)) (node (lf 10330573015638421454856) (lf 3959840803) (lf 12986944728738600452128) (lf 3424565)) (node (lf 53328528793629) (lf 139100905971885) (lf 16040960235) (lf 3285391))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 14832738445) (lf 1007723)) (node (lf 29139004465157) (lf 3154468903) (lf 68725987057755) (lf 3211535)) (node (lf 10404368998033204142098) (lf 1387137825643986964) (lf 15772475619) (lf 3375425)) (node (lf 123708011454623) (lf 96111964126363120197550110) (lf 8389500973) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 116561118134336) (lf 42334217805837) (lf 42334217805837)) (lf 26940786663461) (lf 1728659) (lf 208915598770268)) (node (lf 99516339626117) (lf 3288719405) (lf 139103322218715) (lf 3490073)) (node (lf 121506840682645) (lf 104465886920854) (lf 1062977070778040484) (lf 3293515)) (node (lf 2617548835) (lf 175926223028256) (lf 909419) (lf 100065759117336))) (node (node (node (lf 1140957193) (lf 138553498501216) (lf 1140957193) (lf 1140957193)) (lf 32438747504683) (lf 990909030104334484) (lf 1720442135784570942)) (node (lf 1252030385236402194) (lf 106114751783081) (lf 9298167940976811344028) (lf 3408169)) (node (lf 6375596055) (lf 106115557187757) (lf 1071984270166769830) (lf 3440993)) (node (lf 55528894275619) (lf 1459212463857246212) (lf 1657384043480219696) (lf 116558702215196)))) (node (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 5436448837) (lf 7986798647)) (node (lf 10403111059) (lf 130303739125925) (lf 6376104027) (lf 3482023)) (node (lf 720660063086346376) (lf 12148170915) (lf 141302345474209) (lf 3359031)) (node (lf 35736342732825) (lf 35738356244535) (lf 9224444023324234498218) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 1490998) (lf 22541666230281) (lf 22541666230281)) (lf 10847144912193109418018) (lf 6510223437) (lf 8255135803)) (node (lf 86321931657363) (lf 7449600047) (lf 68725718605853) (lf 3326223)) (node (lf 120409073885339) (lf 99517749035156) (lf 57731139018789) (lf 3506497)) (node (lf 106113677893777) (lf 106115691372719) (lf 59930162339885) (lf 3506557))) (node (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929636) (lf 48933972254741) (lf 139105067180253)) (node (lf 6641530511650192507012) (lf 35737416605737) (lf 123709890928845) (lf 3244315)) (node (lf 8117414157133615939724) (lf 11585104751532957909018) (lf 61029808365607) (lf 3391829)) (node (lf 6644129827) (lf 141300197744817) (lf 16040935654) (lf 116558433779736))) (node (node (lf 5435957257) (lf 58827831877675) (lf 122060287918278) (lf 14093861976347205419070)) (node (lf 10671562903) (lf 106114751733905) (lf 6510338079) (lf 3195179)) (node (lf 10805829783) (lf 103916399665309) (lf 57731273498665) (lf 3375461)) (node (lf 29139809902597) (lf 125907840311429) (lf 974899) (lf 138548935098396))))) (node (node (node (node (node (lf 141839281831940) (lf 1376296) (lf 141839281831940) (lf 141839281831940)) (lf 55528894275589) (lf 125358554259588) (lf 811059)) (node (lf 10805715085) (lf 102815948431523) (lf 1777753) (lf 141304157438144)) (node (lf 1253401) (lf 3691421747) (lf 1843297) (lf 3391789)) (node (lf 14966579355) (lf 106115557138605) (lf 15638241449) (lf 3539301))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 7315628109) (lf 1900760)) (node (lf 29139004465171) (lf 8707709976289488486564) (lf 14832853203) (lf 3178761)) (node (lf 972865490711117960) (lf 12550824099) (lf 6913040483) (lf 3522871)) (node (lf 35736342700049) (lf 4362592303) (lf 68726792478821) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 138550679928886) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427555) (lf 1728595) (lf 16846119099)) (node (lf 117110136283283) (lf 11745452199) (lf 53332555702301) (lf 3211543)) (node (lf 18143888236557) (lf 11437512784544503578662) (lf 13134568224772871192612) (lf 3211591)) (node (lf 7084274890716363292816) (lf 864796144299327646) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 385041) (lf 2064508) (lf 385041) (lf 385041)) (lf 128104447402121) (lf 12544200348022960848916) (lf 1153060609606779068)) (node (lf 7822230220957885309060) (lf 35737416572945) (lf 139103322218653) (lf 3522845)) (node (lf 2214846487) (lf 138001528610971) (lf 108203214782563847118569510) (lf 3277149)) (node (lf 11476983971) (lf 1153027620231151776) (lf 7449944145) (lf 92369446043676)))) (node (node (node (node (lf 10872832132) (lf 126455112319016) (lf 10872832132) (lf 10872832132)) (lf 125905692565667) (lf 745549) (lf 2056403)) (node (lf 1543675923) (lf 1417261) (lf 14564368537) (lf 3252619)) (node (lf 48930482233353) (lf 3959873587) (lf 53332287299617) (lf 3178801)) (node (lf 1318945) (lf 139101174472877) (lf 7315742763) (lf 3539303))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 15906480325) (lf 8389615723)) (node (lf 29138736029701) (lf 1433647) (lf 9224371956933029675162) (lf 3195149)) (node (lf 50029725442067) (lf 169328347856932) (lf 15504023779) (lf 3522875)) (node (lf 87046200935750735069642768) (lf 4228341791) (lf 7315693645) (lf 3187075))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (lf 1035927981531660455) (lf 14698586323) (lf 208915598884956)) (node (lf 99516071190661) (lf 16040583343) (lf 68725718556701) (lf 3408153)) (node (lf 121506840682651) (lf 104465887019174) (lf 130307766132901) (lf 3195211)) (node (lf 8265006124671624741008) (lf 1581121) (lf 1067481769849749676) (lf 92369177608216))) (node (node (node (lf 1433759) (lf 138552693194836) (lf 1433759) (lf 1433759)) (lf 1044931881915957384) (lf 990910679573217476) (lf 7986733119)) (node (lf 30238650343447) (lf 91880723694654925561987088) (lf 139103053652125) (lf 3211559)) (node (lf 4228112411) (lf 9224227824150619963546) (lf 1071984270166999238) (lf 3342687)) (node (lf 29139809902627) (lf 55531042086981) (lf 1657385143260479536) (lf 102265050841116)))) (node (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (lf 99517145063557) (lf 1925339) (lf 137454121795762)) (node (lf 10134659219) (lf 90673421184014633310388236) (lf 15101272277) (lf 3350935)) (node (lf 10330573015638421438472) (lf 3959840787) (lf 12986944727638820388896) (lf 3473717)) (node (lf 35736342749209) (lf 139100905971869) (lf 15906726059) (lf 3375473))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 15906480269) (lf 1007707)) (node (lf 46731190509573) (lf 7449468971) (lf 53332555816989) (lf 3244303)) (node (lf 10404369013426501148690) (lf 169328347742228) (lf 15504007331) (lf 3408193)) (node (lf 88521223381137) (lf 106115691405495) (lf 7315497005) (lf 3416479))) (node (node (node (lf 9887797112474236461060) (lf 123158187999296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727112241189) (lf 1744981) (lf 141304224768237)) (node (lf 117108525670533) (lf 35737416622121) (lf 123709890977949) (lf 3522841)) (node (lf 121506840682637) (lf 855784546461073558) (lf 1044961022799544484) (lf 3342667)) (node (lf 2885984291) (lf 1441187619047604256) (lf 909415) (lf 102264782405656))) (node (node (node (lf 5435957261) (lf 126459138850916) (lf 5435957261) (lf 5435957261)) (lf 58827026571307) (lf 990910679573102740) (lf 1720442135784439870)) (node (lf 100615582834835) (lf 106114751766697) (lf 9298167940976408625308) (lf 3424553)) (node (lf 6375858207) (lf 106115557187741) (lf 1071983720075411622) (lf 3490145)) (node (lf 29140078370853) (lf 1459221259950268420) (lf 1007735) (lf 123155772080156)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123156845821996) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229502117) (lf 6241787981) (lf 17248887001)) (node (lf 7748434236364146507923) (lf 97318390243469) (lf 6376087579) (lf 3490053)) (node (lf 7969714099905612644488) (lf 12148170899) (lf 9445746397716005191888) (lf 3408183)) (node (lf 53328528777241) (lf 35738356244511) (lf 1941613) (lf 3482023))) (node (node (node (lf 1188963496839159812) (lf 116560447045686) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 100616656707747) (lf 5436448785) (lf 16980599019)) (node (lf 99516071190675) (lf 11879702699) (lf 53332555767885) (lf 3457297)) (node (lf 120409073868947) (lf 846776247694688404) (lf 59930162274341) (lf 3522881)) (node (lf 123708011454621) (lf 106115691372703) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 95118293049477) (lf 1736788) (lf 95118293049477) (lf 95118293049477)) (lf 10920940888539839889416) (lf 51132995510293) (lf 139105067180221)) (node (lf 7822122132367603810436) (lf 26941055115281) (lf 139103322218709) (lf 3277083)) (node (lf 8117414155484147122316) (lf 11585104751532957843482) (lf 65428391780391) (lf 3424597)) (node (lf 87650737709102135901454371) (lf 141300197744801) (lf 16040935598) (lf 123155503644696))) (node (node (lf 3288604689) (lf 10994520702001000833058) (lf 122060287918230) (lf 17249050849)) (node (lf 12282175639) (lf 797232803100295312) (lf 1576312652513886238) (lf 3244331)) (node (lf 12819112095) (lf 139100906021045) (lf 7047274537) (lf 3391845)) (node (lf 55528894308389) (lf 125908377182341) (lf 1007715) (lf 94569274638376))))) (node (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 1630279) (lf 679987)) (node (lf 10805715081) (lf 129205167038635) (lf 53332287332377) (lf 3162371)) (node (lf 13745439023113) (lf 3959857203) (lf 53332690051153) (lf 3440941)) (node (lf 12819095703) (lf 106115557138589) (lf 128108541542568) (lf 3359079))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 14027432133) (lf 17181769944)) (node (lf 46732801122323) (lf 8707709976289488486540) (lf 14832853147) (lf 3227913)) (node (lf 1269787) (lf 12550824083) (lf 7181475939) (lf 3359035)) (node (lf 53328528744465) (lf 4362592287) (lf 59930565189677) (lf 3539315))) (node (node (node (lf 92919001391241) (lf 105565599039546) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 6107603027) (lf 2072701)) (node (lf 86321931657349) (lf 12819226795) (lf 68725987057693) (lf 3227927)) (node (lf 10478164982626875818004) (lf 11437512784544503578646) (lf 13134568226422339960868) (lf 3227975)) (node (lf 8264866511433774596240) (lf 864796144299262110) (lf 139104127590573) (lf 3473791))) (node (node (node (lf 148437157003280) (lf 123159530176596) (lf 148437157003280) (lf 148437157003280)) (lf 792726454291169416) (lf 12544200349672429617172) (lf 1139548160517701820)) (node (lf 1237015) (lf 4362477609) (lf 139103053717709) (lf 3440927)) (node (lf 4228128799) (lf 7010609527555859234970) (lf 128108608643271) (lf 3211615)) (node (lf 8338730055520019054755) (lf 1153027620231053472) (lf 7449747505) (lf 94568469331996)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 181426532859980) (lf 2056371)) (node (lf 3422724115) (lf 26941055131685) (lf 1843417) (lf 3285391)) (node (lf 10330320810210796666888) (lf 3691405347) (lf 12986944728738600517712) (lf 3375413)) (node (lf 18144022470681) (lf 139101174472861) (lf 7449960491) (lf 3359083))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 13758931085) (lf 8389615707)) (node (lf 46730922074117) (lf 3288719399) (lf 1810525) (lf 3244301)) (node (lf 50031738724379) (lf 169328347856916) (lf 15772459235) (lf 3277119)) (node (lf 106113677910173) (lf 4228309039) (lf 7315693613) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 138550948364346) (lf 24740957921293) (lf 24740957921293)) (lf 1035927981531652258) (lf 14295916691) (lf 1711436586065690716)) (node (lf 117108257235077) (lf 8781505959783715651750) (lf 68725718491165) (lf 3424537)) (node (lf 121506572230805) (lf 104465887019158) (lf 128108474179749) (lf 3244363)) (node (lf 8265006124671490523280) (lf 1441187619047604256) (lf 1957999) (lf 94568200896536))) (node (node (node (lf 11678236816) (lf 125359358771296) (lf 11678236816) (lf 11678236816)) (lf 1044931881915941000) (lf 990910679573217428) (lf 7449862207)) (node (lf 30238650327059) (lf 97318524526761) (lf 9298167940976811344076) (lf 3227943)) (node (lf 6375596059) (lf 9224218816401005428890) (lf 1071984270166999206) (lf 3375457)) (node (lf 55528088969251) (lf 55530505150469) (lf 1657385143260282928) (lf 105563585773596)))) (node (node (node (node (lf 2483200005) (lf 105564659515436) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 15705260236) (lf 974951)) (node (lf 10403094675) (lf 11068532859376786243596) (lf 14564368537) (lf 3424517)) (node (lf 88520954929301) (lf 12282405043) (lf 141302345490653) (lf 3506485)) (node (lf 53330676293663) (lf 139100905906333) (lf 16040943843) (lf 3408241))) (node (node (node (lf 13745036271621) (lf 102266795671606) (lf 13745036271621) (lf 13745036271621)) (lf 10846928735012546469922) (lf 8707854109071898083468) (lf 1007675)) (node (lf 46732801187861) (lf 4228243495) (lf 68725718605909) (lf 3260687)) (node (lf 102815008792731) (lf 103366241173668) (lf 15772442787) (lf 3440961)) (node (lf 106113677893785) (lf 106115691405487) (lf 68726792429645) (lf 3441021))) (node (node (node (lf 9887797121270329483268) (lf 125357211287616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786647049) (lf 51132995624981) (lf 141304224768221)) (node (lf 117110136348821) (lf 3288719401) (lf 139103053766869) (lf 3162395)) (node (lf 6936696433977169445004) (lf 1531963) (lf 1062975421309026468) (lf 3178833)) (node (lf 2886000675) (lf 1441187619047604256) (lf 7449927727) (lf 105563317338136))) (node (node (node (lf 2214731785) (lf 138553766936676) (lf 2214731785) (lf 2214731785)) (lf 32438613270563) (lf 14564352199) (lf 1720442135247568958)) (node (lf 10268893331) (lf 97318390276241) (lf 1826911) (lf 3457321)) (node (lf 86441664369572614550798358) (lf 139101174472891) (lf 1908841) (lf 3514795)) (node (lf 24741763391493) (lf 125908377247941) (lf 974947) (lf 125354795368476)))) (node (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 5436448781) (lf 17181769944)) (node (lf 1220629) (lf 130304007577765) (lf 6107586587) (lf 3514795)) (node (lf 972865490711134356) (lf 12550856883) (lf 8302034753247350751392) (lf 3424567)) (node (lf 35736342732817) (lf 4362592315) (lf 7315742821) (lf 3506545))) (node (node (node (lf 1188972292932182020) (lf 123157516910646) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 127004935774371) (lf 6510223377) (lf 16980599003)) (node (lf 117108257235091) (lf 11879702695) (lf 68725987057749) (lf 3490065)) (node (lf 981871590655615122) (lf 103366241058964) (lf 13134568226422340206660) (lf 3547567)) (node (lf 106113677861009) (lf 105015911309487) (lf 139104127639781) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 1835104) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929608) (lf 12544200349672429731908) (lf 141304224522429)) (node (lf 7822230220957885309074) (lf 3288703017) (lf 123709890928797) (lf 3326235)) (node (lf 8117414157133615890572) (lf 94905178124557991190806554) (lf 108203214782563847118798918) (lf 3490133)) (node (lf 11208532131) (lf 141300197728417) (lf 16040902830) (lf 125354526933016))) (node (node (lf 5436088337) (lf 10994736874783114616866) (lf 118761350283414) (lf 17249050817)) (node (lf 12282159251) (lf 864788446912544912) (lf 15101321435) (lf 3260715)) (node (lf 14966595743) (lf 103916399599773) (lf 7047258153) (lf 3424613)) (node (lf 55528088969221) (lf 125358554316997) (lf 1007699) (lf 98967321215016))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23264648460942b18c4263864c8eab1d542074711890e02c43884a1386320de419e49d583fa15fc13049a78a4a15ec4d389d50a811c4608a8711065d28462ce866692570d441a782c91255283e501897d0c992836309833c94170cec309847094131dcc28a4a078c0218143288a058f021502501c4bf08c128062ff846093ff0c1419649fd81da03ac44949fb83fa256a4fcc331124f181c23046f7924e1bda4fbc97d08c127d634189f3891e188a4f8c64b11de17ca386c2f905e201ba176c2ed0e1a019a4f7c19d0a2924de3248781926e1e024f6c385066d1b562d5864a8d9f1eac36746a18d421b52359c6b300cd27ae292855e93d31834291842708d9279e39b871f135d279602f82a88d371a6c37b475780ce1d5c3d686b093c7090c1a649e18cfe188244cc60f0016025444c835105920d3a4e5c60313951bd63d586f493bf085c19b48f591ea14524eec60f0c42196419c49db81fe0d423a7c74f081d27660cd83d293af01ac1e349d58efa1bca4e9c63d0c160b2e2b682cb0ae1274607e847e939f089c12d4181890e06a4088409b813606024e6c4930c49272e2d785409393150c3018462938f0e641a649c58926188a4e1c4990c4527061c6867f0cd126fe07e834e85970b2c2ee49bd8162118a4ddc5c50aa508f611e834c93730fdc2ab476583ee09823a8c7650d1f103c3478750830306040a046d38eee1b4a4dbc111079f0f3c44bc8970d9d1a6638987150d321a6c3db8781136b19442fe854093670e0414382a8936303f41a849af8c3608c41a249598c620ea430c89590c9526b603582f907960f9a4d5c8a507a126a62a085fd0c95269e2bd823104b5242630085fb121126962e785d50ff216042b749a3835223dc32549a181620cd24cfc31f076a0daa4cec4310b2a105a4cdc097094e04fa4ccc37112191cbe35b87930e5d265e044806e932b0e24332421984320ff42aa44ff89fe114423d499387460f423dfc7bf0f821c3a4c8c3070659263e2928540931b1ebc344498b85d6262621f85f2930f18ac32549858f561eda0e7c619074617542be88808393072403481ce8cf301e403b83d68957061425585028cef19e42fa8676930718dc1ac49818bf6180433a497f8bfa18042a1888f911e0cb2161c2cb058609b24bec7b70ebb1eac3ae497b8c320ea41a34979888a11f24bbc6010c991b8e371806f026e0f041b546e385061b8a4bac447096e11924b9c5d50bd51d363a6840e8dc70efc1b4469f8d3e1b8a4b8c217067525be18b833892db0a141b7496b819625a62758967889611ba4b2c6cb081e1a5634a8754925f0edc497496382f225861b5836f129b05f44a6495f85de01ba4aec3830cc9256e182833292b319d44abc8e70f61255625f851492a70ed41a749519192118a4a7c8c906652536163806e929717542b049498726082c19e4947843a171c2a94945841624fa370c7b50dc1250e1ec851d92220cd20e2c51d0a4605fc0e24941885a10ac330493f87260cda3a4c7930e9124f631585b90c9524ee26689398c621932492c297124a192a49bc79d0f7124d611e832106a124ce33f86229263223c2a1492f877201ba496c2c1125705f4037492985e6090413649278d361c52372c6a10dc924963dc87098f3a1c22491c2f300dd24863cb877d8f6a1df248fc209066d247618d833692370e2419b49198d8a1b663d786d88e0b1ed4382491787120ce248ac31d017a0ce2454c8a90ef9244e2e386629223220c39a490f8d8a1bee3d786fa921b0c6419b477f8f561dfa37fc6dd0f261bfa485c8290cfe20d2378c7930de1242647483d0920f160430f489f8736227a482c8e70edd240e245862292030ea433a48ff8bae174438dc067081e1acc3d7874c8d471c6c351873307a523f626f846e91f7137423748f98b02188247bc8a507b123d639d87758eee1dd22a7c61d0a9e11c2479c4970c491ece28887b30f6a1dc2478c44b08fd23be451879691db239c3ca48eb863a031419c48e98ce6233646687be8f131eac3c447258d421c92473c7c10f7d23963c487ab0f89238e18b834e91c3190430a48df863a237618d800c91b717542f648d983360f6246bc7c50e3f1eac38f48d5862e090c1a685710ae614cc16685dc91a7122c31248d1889a1852467c1a907ad23363e087328e331a8438c48cb889611ea388c7110f6a1b32464c75f0e2d231e05f844f08dd230e2aa88c30aa52316266864c918710b420047a38f461822352c067007e1ac43d686a491831d2c35dc0670d2a1aea45fc05b00dd22f62638510917707d419648b984020cb2127c1e5049d22de04f8338916b07f419648b3860e194419788b1910e1eda3afc69f0ebd22be183832e915b0aac15381e10515229e0d488a6915722941e948a98f6a1cd2453c3d30c9a229639a88a38f6a1eca450c4970c451e1e3e08786913f186c16d8231079e0d1444ec73311371f0438d4899801a092c04a8350912f1eac39b48958292051c028812b0252224e00280670d121ebc359468d800a1a2e346868a91231504447c715111b1e743c0488b860a0cba39ec6a10e791d6e3da875a91130014207868b0f521d3a443c6990e252216318864a91071ed4388470d8d621eb4386488184621584302834490ff02f40064235846a175c2b044c58876131428a487d85c20f4243dc2090019) (ReplayFast.packedGroup 6 0x239c0fb867d14fd07de1cd8a730e66239c393889b061a050c33286690c52167453a897b14ee02440b581f714b1020e0418429872a20aa041c39b085219f453d87330e72226c39388e710320e6c3da830d0c3218dc4bd867501d603b404144298736199433486290c7a18fc30c8a8111361c7c39987c50cea13dc20b84290a4229ea540c61907360c344bd834501d603b4116881914e61ccc39c88e7010619d253fc7dd0c3218dc4bd867514ea05cc27c809114fb04cc48c80f0810718dc0a182db14ea049c24e815b0266013436e86d906da1d9c01d81a5010610fc27e4a7b94e6207453cc1a905ce0f5a53bc2db14ea0f44093873502b61c14026829694eb0b6c1e8835b0d861cd2539c2db07a129c6473867283bb0d040ee4a6987521864186897b14b60d12487c90f090a29a43f187d50fa21f6c3e5830d07360e4c398867d128a1f7400684c10346186431b82e71326022c18e87330e6a1cec19c889b0e4e1b843ad8775013e0d141ad814908ce14541168229025201d400a889294d312145348849090a1fc4537c39b061a066c4ec87330e6e226c3678a6494db0e4c3984a6b8e620e4c4154a69851a212c416886d0fe60c341cd83930336276439887330e7619f444d872711ce1dd443384c50c3218dc4c1834506b619cc15a858f04521a560978694921f21741468a690faa1f2c186839b0c3218dc17389930e66226c39388e712f60d141ad83590ce608b4114812b0252163c13f890f01e129a642487f10c462194533c39b13b21cdc367873b0eea1cd43ad867d12f129960558115022200e401d8a5b0f8125e60cd80ab10be121c26081810a22118407384f712f11cc633286690c7a18fc2e5841683bb201441d87310fb221740ee889e94b708b452d4a6387521864186889b0e4e239c3da835b0cea0db4097876909f9227e44f8a6194aa219244fc89f10c9297e2478872913f21444158389113d077624281dd0fe1296618686190c6e260c1ad867504ee12741e246db8db604ca398c73114b12976139889294b708a44fe4a5990ca188c52ac67f10a128263678a0893d30b7c2f9473190ba20ec52a87f1100a20643ec884905b6066c1ec87390d82121c398886510be218c33e85230c3e241c21c857713d2218252ac7f114aa201252bc277130529563ec81dd8156066c0ee839b1091225e44b811483bb0f4c39987350e6e226c39386cf0222045401c803b103221243da830d13fa08a40f58277068a17dc0ee4a538cfa148c30f8907087215dc3ef89e98b5e17ca4afc3890cfe227e1f283e905820f2c17ec06905f91f0630c83448f6b0c341168273068a17d41ac47af86fe016c15147ad8c1a11ba3d5c2d90b421c6a17bc2f712bd1ea61da837307c21c3407c8a508f4f0bd41f047a5850a1a2c20b479d91061c72256c645095914be29786148e870c9c3a1479b86120c2c34647478c8a1d1c1b543c1826e0f041b3479186e60bc417c878a8f1f16ac405478b925e01bc09b83668e9b129c322874d0eef0c941b7476b8c1a11c23b1c305068d1d4e18283448e9b19140068747064e0dba3a3c13d00191d0e192800c8e7f0a1c20b46e386fe1b8a398c30d113d1a4e39886928dbf1cc436f46cb8e621b2a354c7310d51103e3b5840e80cf1dac03340058ed60012377c7a90ddd1b1e3d486c68e531ea43a3470b8f5e1d32344c7af0d111be63d787428d5b1ebc356469d8f5a1a7236bc7ad0dad1bae39f86f88dcf1cfc385401d8f56007235ec7b50d791ae63da86b883bb1ed40ee46c38f6a1ca235ac7770d691ac63bb86b08d231ddc34840838f3a020a360c79d0f351afe3ce878a8b231f042c844a18f821282049c7c1012518263d386088d7b1e9430445918f1e164235cc7910b2112863b184a0881f1d4c20741dd8dd607720bbc6e702ed024e36080928d6b1b0c04940838d7a020a358c6bf0105019e35c80668d3b1ac403346978d6a019a00ec69700391a4634e801c800b1a4400246938d2600124d6c06913591b8e18f86e289b7136c4f44a51863e0d3a11ac61b046926ce2e189b292930c6c4a4497b861a25ea4a2c31b1289093e162824e9337053c4cd4a4f8baa14942b0436d86da019a4c6c0f10d8b00144c686c49457133451546b786160c240fd868c87671adc1d946898d120012526c09f02b1292e2e782ce8e5b1cfc39647278f821c9a496c0891259292630285408f471f043d14703850a0da2345c64306d10f1609980050d161b6a1e1c3c500da0f0a34ac27f081e1a543814a4782020d3a071c00901c52916493832e886710c421982a694871934520c8b1066927de4fb864c947f03f42404a3b863e0dfc51d4a3d863e28ee321828706d128e603386b10f5a1ba251bc06b00d20f2a515c0b714551e4e07d850109011cbe315864c8d6f1cbc033436d8f261ada1b3c36d0c1e0d9a51ac1fd103d28ce18289ae94630cc437b825a945f03dc23e4a2d81fa047a389c62b0e25129625284a308f50ef61de83bb00dd248e10081f5101513d618288ba85f70bec49144f389ea10442794a2b8e260cba4c2c0e708f91c4e38989850c9928a607384f708f9289e10382850545289614281e6944718ac33a46878f5a1a1c0024a21855e17b2353c7a90d4d267630686650cc612944ce4a1f88fe120450ec4510a05286e17a83e294331e1c3d84a17865e)) (q (ReplayFast.packedGroup 6 0x26c0ad495f904a20e4536895e92f325e44244a8b83520f624bcc7d912f220ea544c5ad0be5299e0fc8540939720643f88945150925e6533882b05ce0e4c1ca8623091e29ec1ec885f14b21cd43be875b0c4215dc43187f1103223e4541886112f2272a53dc1a903361fd2533c2e70cca183c1cf882b14ee188c310833903d2123c2bb809f005a299c39b86cf0dea096c113885f06a2039c0c04a6787ae276453d81a914ce1fd223bc849000611dc52a4921924217b2543c1df00190406080850308f52a16060800c9507121c05584c108c111de3ec847710752a06164824a94ff14b42c0855288ef11dc4d249dd8c6e26324d2c2e714b2218a32ac8cd07a111de23b865512f307a44158861062e07e449f88188cab11dc173867d0cfe19542bb861d1056217c18b81a9073e0f5c39a87370e761d6c36786f50eea096c4bc82270fe20d441ca80e70672027c0c0465585ce20ac42f8861062e06a41cf857f0c4a0f5c39b86f504b6089c1a8834d020211e41e382cd0ae511de17385810a5a19f4415885f062e26940d48487073e189423c847707ae0d4430a8735048e19544ee875b0aa2027c01783eb08ce00342608a7981821fc253bc317066d29961738a6494eb12c425e875494cb2644531c8830e6a0e7c1e84a598c6e0e7c529c3d1119a2632526c77d0f2e236a4e9c5d30e1526962c0852d062e274c2b8856d0c2a091c12485dd08a600342c982210aa5263630b85d50ce5000e432800310911f5e2ce8668832713e427d871a809b00ec0d381148007000c0c987d7075201323b3c03904b9024e22480eb0125013652a804d10a109fe16e804f052d013642e86370c320c34032884b0e1e239c33a889b0ea608a44bd80ed01d619cc38a87090d361c5c36987270c72174c026838f13060d6c24e898d09fa1d9c3b486d90df60db4099827f05ba00ec02781f504c2178414b498d8c6e186433a830d06b612744bd80ed01d629343f3813314b21b7401c836d034e1c42026c6370c320c34425870f11ce226c3a9822712f603b43398715111a1c2434d87170da61c9c33486650b3a182c40c81f505be0d6c4c68297024e01340ad89a5009e293453149a5934a1fda526c487033a29924c6c57f0a8e0fc4534803b05d20982487c84f0cc9227e22484608faf1f5c44f490b8c7a213a44fc341113d1f5e3eb882912160192427c63f082d1f5e52a8a6c8f6b172c37fc5c3082d18e630c822d0bb20d1446b867283270d043eb867f00ca257c1d487d10cfe01943e7830d0fb622ec38a86c10e1e1c9c44d89af0f6a1f8437f87cb016e064c31c84c1109d18e638b869f0e1e1c9c0a38149025204bc02780530d7622543aa82770c720d620c9c67f00ca1f3c18688bb0e1e226c38a89af0fc21b040c9884f8fba0b7c2478a5283271c3c44d87270cfe01943e787b50342064c1b686c9061a18dc4bd835b025603c237fc38f0cd21994314863d0c7e0d6c093815b086a105a032c38d0e61000e001806510da1f8c42780b1073629bc457461f891e187a032c06510910cae441873513250196182839b00ca243c37f884b103629cc0fa87330656226c39388e7015202b44c6490f8f9e163e5398735110622ea032c305051a29342c786ff10961fcc054832b03f60192425c0b1065d1bfe1cd8a6e8b1f2934146839b060a050c1cb87310cfa212c48786190c6e1ccc44d872711ce25ec3a9898306b619d433980eb01da08b4114858f093a04cc37f827e90970e6c18280b1065e220c39a884a949b0e6c18287db149a1f2c05b832f14df220c39a8a6b85ce0f42526c39b060a0e5c31b82e713261ccc39a872711060d6c19781271499000e0018864931b25ec0758a5900c629a20eec31b03ab082c19b40838a0a1a12001c08303ba21241cb80030fa2075402e80d302bd07561cb898c80070e6c1cb87310cfa000c007805d02be027c069882d105e06a424382e707ae1ccc39b889b0d9e29a401d8114800719f41cd80030c3a299c0d482e707ae1ccc44d8a6703520e6c17383d7061a26bc30c8637068a089c39988e70ce6173c1cb882b10c625142b7800d0c220752533c397105e26364a28927801a148618e81d581820ce2001c67d072e0a34290839b0e3a1c8444d871f0d861d6c34d87330f8a243c1cd86190c6e19cc33a8a790c6e0e6c17385d90ba60f5c0ca81a50d3a019c1b687410e021da427e830d081a126c24e835f04fe000c11481d504b2096c08681090afe0fd4233490f94f2219a290c39b0cfa186431b897b01ce1484425ca7910bd148639988e70cea13dc29086670c1a11f2290c5c30b961482413c43b0e35148623e8451082d077604181dd0fda212c3ea8827033602ac1c987310cfa2134260848707460b9c1eb87330e6a1cdc44d875b0d9e249c53241dd81060c341cd81dd121e003c30c863705ce264c399889b0e4e239c4bd834506b619d40b981f7812208a44c641dd8736020c14681dd0cfa07dc242861d121e003c0328a6f0fd21fd41c9821b03520b9c19f833707ae00bc308860f0e661ce42aa866711361b043fb859d14d215fc4c541f7851a243c007806514ce1fc2032c39b061a1fcc4ec86190c6e1ccc44d872711ce25ec5348345130619cc07580650452163c002c0050e0209fa0eeca6b010707744248143061a0e6c04187cf0fa229cc1ca87331136) (q (ReplayFast.packedGroup 6 0x32419c4b598a6618525abc0cf08e200940904b558c6a19c2413c43f104d1516301854488ef07f423b4401806210025a9c5830c412d460d180b707b22d3e488832e86570cac45a4b4d8b5e17b245ac3051169205631f84d70cc91cc6398881481cb1dfc3cc897281bf037c00380e496970e244b74b499222212a5a3c69b139d156e058855a93e719f44f949e785ce0e8c4f38992968b12543114b438cfa187a599c4d716652d060ce8110913b26bc44e83d6967f235c4c64b3d8b0a188259dc21510f52ce618b83390cbe188a59bc5c5082d2cc619d8a0b063a0c6c5984b358c2611ba599c4e7082d2cc61fe800c8c9f193c47785ee8e2306a43884b2f866e20b2596c6c10e712cae17085b307aa22943254b2987a624445534b278916232a44bc0ad12860f64008889696430b145904b25840a0cc2381c3250e052c8e193813906d52c860f28288963f0c141d18346963b084418c8379066d254e1088a7692a300b406e494b862e0d32356c31f12a5156e0fe855b0c0a180c4a8833082db1e1c4a54057828e05240b680570d5a1aca58dc227138d156e0fe855a918315842af822f1182102258cc17b02052b96236846f0f5b00bc201476b8ed610ac3d645a78b4e2b9258bc32106460032187c30f06221a2258ac6490c5a18bc3aa48f791ee194a3f6c3870fd92c4e4c388ef0bd92b762d581fd13421c5444188870d821cd43db8adc96231b3c3b94b0f960216e4586c88d0f72192a585c64b11de17aa584c5ab03fa2c1e32588b106592c1610e839114ed2c0e55388b112712c062dc8a668b1b0d6c048835906b6163409986df0ea92bfe081861d030e0f9257ec5b305be27c2476c8ed0be12bee10e8221041e249e49387e695cf1fe40698ae695f32af43f54af7957a1fc2574c487097e2ba43244af5862e0cea46cc2e711b12556243843f034e2552579c129031e051a47fc5f30bda10fc21d88fe95e312fc32487b70eba1dfc5784a85867200b41058a8495e30c5c53b833903d2027c2a0860314052bbe2438a02914f12fc4534aed861a0ea44d788d713b92bae0978ab495d31edc3ae846695cf2a143fc4add85ce2b742f64ae395b22b8a572c52714cd0e760b281730a21058e1ce83d302c60d6a294c74f0a521a32557c70b15922abc38d4ae395c21c6c0ca83a707a52b8616a83a507a12b7e3a7872908112b7656c864b0ca60f641e8862d0c5e13240ca82bb0e3527b610e89ec93931df43ad83f103fe272256dc3a90ce52b661728ad7834a0f623a8c5d30ce513463a884d086bf05ac1ad41db8f46076c1af4ad5899216c43244ad3862e25bc19b8221043a083c00680c10fcd07be29481ee8ba317442af4ad183d61a343b2c0390ec907ae0f5822904b5296e1a28a5b068d2b1601c81ff04c12ab6562856e95372a6c12f453d953e2ab42d6870a88c716b42cf853d0eaa1a4c22480a308c51d5e3ab8440959f06a41e9451f873e29aa21cc4390a3d0b7616e8260959b00ec0cc81149597039c1a74ac987620ebc3594ac78f361d3a0f7c1ef0a8106860d08514958b089c0f4825a93a717cc4e9843f0d652b0e0d183d29583096c008825e957f030455ec0d30019107625885108837107420d84668a1f10ec25e850e88431184210846295771a243764ab98da6045255bc5c70ccd1ac60d386b0956b111c25884f909411b1636280f29567059c0b486748d6300ec174843f0d612a3631b84fb1519274e2f985ed0876274a558c63707562abe2ec8672955b2a7c2a383ed0e15000e00188049557173c2b746f181a61b7610d833e873718dc30c839b061a0f4c399889b0e4e239c4bd834513060d6c55486750ce603ac07682b903ae127409982390de21b72554c39f13b9000e0018864954f0c1c4254aa58dde08ea551c4f71543175430b8670953f167c2938540953b111c2588460952f17c42858676951f174c2cf85ec951b0eb433a495f85ce257a40bc06d00d20c02384c5d513ba182647685ec8007000c42e455d92220cb221ac39f14e503a61cf89d88007000c07484348ab7150c3c287830e321d7c1988607137903a63ec8a8d152e03a416f881881d31f640588a8f151a2a5c2ad8a35066a1c54360888d0e121a6c38b8621109228d42bb8261007600e412d822710a215741c7875f0aee02c443088190fe216bc2a3854105260fb4301862301d2121425c84608abb15dc33486650b3a182c30785ed0b9e161c41d85750c4611e41a8455b951e2a5c31085810ab60b4416f8817102a2084183884b07ce1c3c1cc88e713b9156e2ad81f51031156e31085810aee21240588307109628c438787170e2a1c6411388e70d361c2436082611032214441d8863007200ec54e838f0fe2156c2ce86610c1e0d341cc89dc8ab70c1c14b82930bda014c074855b0aba18ec2238608953b19a42ce88da9537089c35ac0e706a903a6058830704ee09cc13d874f0eaa1a3435d8449025603a435a4a97951e2a5a54cc3e907ca0be41de4a978e620e344284a9581622a4e45788830e6a2a461cf83d2946b07d451a4a8f951a2952080c10108fd2a360588a6d85ce257c4244a6383ea250a4bcc3a5074e1a5a4afca63115d11de292857b0a8110d623b8003105625e44af8a6d086a0e2442844358c420c5c334866514ee0ce431e863f0a9a00b42e68225086a002c0ef80dd06a2) (ReplayFast.packedGroup 6 0xa1c1b746a38b86198a2f4c6a30ea5179e2f485e6943b16ac4bf4929831628723a3c3b706de0784144413d827a0c9c0058007082a1d1c60d836e91a30ed418f834c8f1313e456f46ab964e1aac25181008d57234c245844b164e040423684a90a920ff42b6cb1711a10f6e31e85bf0cc509a61ed8c4284831e243e289dc80cb019440d4049925209041798049004609a2072c5af01ca317a165c52d0ada0b2c20985930d550126035804912510efe18f8241077e0d32631c38f09da19a2630c34d0c2611ea62fc2010b5e304250dc38d1435317659381010822128c5724bd997b21f0a62dc95713b915be29a823f0add316622980ff090515ce2b9862498af0dfc09c815c98ab16945d34c5386a2061c1a64c518c5619c2627c7f701a630d2626c44f1676184c19d4c4b914612bc3294c4988e211bc2158402988f0c74060833a988b16ac5868c16988709a4011826c847b0c8411e4c41812a0d3a61fc24306a130f62d989869877185c2ea85ab0af22f5c2f683990f2a0d343c38227180923be2d584bf0bda23bc3244bd78c5616ac5eb4bd197a20cfa48fc31b123d30c60698c30987316ac5894c3786f60ce24fbc0ab099a27da61ac00d01821fda619c64106320df41b54c2f8fd60e542908c2f0636003457c8c31842a0cfa617c7eb0a420cdc19c820915f130b642982e1103530ae42c82e1104130a642b82e1103d309e2d58b93182d30961f082cf17c1308e429867f10d930861d489dc983f11bc062800c983b1edc49e4c1b858e0a2260cc3b507c5305e2d58c10982b186456486b3182713ec33a4c118a4a15e42a04c0b8b5618ac6054c0f8c2e293a606c5b31025302e3248c078c2e301a604c391067d301e2ea87b10f0e301250cc5d51432301629285790ac1179e41385e70b2123ee24488fa96ff1ee436087b111ce15e42ea89730a1219c2594c321048e0d424edc04b024521560658bda905f1464010c11f0042048a17fc56b08150b0e05b80a90fb5010e121804304d70c8c4ed40438b0618942b98b530486010c135826d0586090c5c0857108f20d441a98321063e0f6c0068b7f042601a417f45738486160c2b9856f08f218441a840438b0618942478493091630141218035180e11e41a883530c220c0c190831f073215bc00688490b9e008c0218269077a0b4441788550f961fbc3f987110fd1215631b8c08905f1f7442a8867105e29ec5944c0990a2068c1ea87330e6a239c441875b0ce617e43ec8a83105a02a41974c078486160c2b985710c2214d41a8834d001a061c166804300dd30162c1862504860c5c46ac35108f22352601c5830c493006225848909ba2b925ffc179132d2ff6322841697f70b1c16481e6923b083c48e4bf9902607d44004bf7940219225fac1fd0616028419844b5896a13e428845298a4e14a2246c0fd091a23c25f9ca05127918be25d862e97e31a1c3a083f297df04940bd8120926311bc236809f07d624c419a4bed85621454288808102ea1a5a5f5c6ef0d2d2fa60f982050f361a245f3c0a5065d2f960f9868c97c707f42a34be1837606bc0374bdf80f201ec2f94bdd83a60cb25edc44b091611ba5ecc8a3097e1cba5ebc57917652f5634181bd07d12f4e2d58986919312fc24388c897a30ce418e8b3a979f1ec44c347ab85d616c43d54bcd88162efa5e5c22d0452224a5e4c18902052f1e341861e973b0cbc5ce864c978b039c203847e978706a45e0c487097e1442482c675120a14425dfc44b09162c9c4788b6b031211bc5dec4a30a052eee06b88fc8c1318243394bb98f861df429f4bb7896e1c6a506c39101ae283447e4bb5861e0d225d9c98d0baa18224f3c30513cd2e96182873d0e321c945d283d09763228c3794baf91ce26325d6c95713192eae2c189cc97531614312462f8c5e19325d3c64d0c961094259874e974b0d14129832c9747167453f4ba18c5616ac173864b114a264a5cfc5810c4924261d189e70baa0b9c4844b9d813e12bc2374b9b866a0cb45ccc0ad0f352e5e35986970d122e563cd80a1065d2926524832c931f16ac0fe898e96db06ec0d783bd16d928265048114919302c446487bd0f6e1c643ae8a44919302c44bb864d109617fc4644add8afe2b725c9c77f0f6e261a4bfc1fd0a8e25fc5864b91874a2e3e1d3871a971b15f42eb85f08c5b16843164b8b85b21eac38d862d8c5a192a5c4c5d9170f174c38d46b7866a1adc1974a0f897e283a3d9c7b30c992e164738a2297071c641964b818a66177245ec19d117915ce2c1857296ff0b341e345a58b4a261a5bec48f0c492de64c685ab16f12dee2ea86170b5619c45bcc957130d286650c898693d715e430b85d513d5293e2bc8a4e96ef034410e8b3082171ec43de88e70e7a1c6456c8ae116f207ec0f6810b065e17ec3cd869712f22acc1e9410b8142042c3468b7696f30cd419680ad02161e6c5bbc97907a52dd6263872e96e7261c1d188aa96e317545894b6f870a29da5b6c70d07c52dae23f847b031202540814b69969e2b3a5b3c5e7104e18cc3394a47819a003250fc48108fe287c309818b148d2d96108893e8d5729fc200c4010aa1015634e86ab00a92cb61eb8b2d0bdd2d8e23c857091db0e942ec82d911da19da5aec63316b92d86225846c96bf17544c686770c66064a5aec6350e351956173865496b7)))) (q (q (ReplayFast.packedGroup 6 0x12dc1878b1517622b02474c16502e62e141eb44ef85720dfc0048743050a28942e0832503aa20c215cc2cf03ca14d43da837f00121d0c1428a250b820c9415c88e903d207f41548857108216741828c7309dd23a615c82cf06fe00243a18285144a17044748c7710820c1419688870e6e31cc5354c7786fe0a140048743144a17040a787b5059e0ae45f0859d0afe25fe648897f135222d419a845d107926a638a8887111a1edc4d44be1944a0a141bf8cb705512f563d482a291d3079442847a983ca32ea15cc1e5047e0b3c1bf80090e860a1451285c10f6a200c400823f03a21e3c15c44ef8546079c168822707a21ccc39a889b114632141a242b9860a18ac1d1861916e6261c3d887bd1136239c39e8719163e0d143398ab307a2222c196808d05720bac00b8892859f0dfc14282cf064a14d412381e7053e00243a18a250b8208fc4028cb710c10ede31588e914d50b3e142837f0f6a00243a18a250b8208fc1bf8285064a14d412381e703d2082c1538805197a21820f2c28506fe1e445ea81e480330c142bf809f02be12bc15181e9054e16743248ca50f6e1c743e1877f048a327c00c85f719560d1c046867502e62f2a0f2c7b50c5607940a7800900160a141bf8a250f220a8c10587430f6a191c167815f01c21ea411f82a70b3a170404f880510be2184415885d107612fc63b89fa859f10cc27741e586fe00243a182850f2208fc51282a3041617040a781e50f6a06f40db8be1076e0b3c38187a50b9e18a420c885f054607a4153859d18fe201c3ff89f90f9931fe15181e9054e167465f87df0fb615fc25f88ef0c921ec43db88e70efe2a7c64f8c7f0bee19c265fc82b10ba27e605884bf090e19243de87b70e321d744fc4cbb944a1ed40f4820b196e0a7c2ce837f197532f62ce837f11a232ee4158851197315fc1428c8d07321c0c314864b16121edc302877f193d32de1bf8285144a082c3da82a70f2220ac0f4857f0b56214464683990e0618a43258b09196b1edc302877f0a8132ce1428a2506fe0a9c00487430ed61e92658c76b06d132be2bf8a4d08ed329e34289c48f6b00243a18ca70f6a2192656c43102b532ae30285f70689329e65388649953226c4738b1f145328a433a4ca7850a28941bf82a70f2221441bf86410cce0dfc1428a25054e1e4432082a9040e0c941b482c106de060c1cc82d10416078c0ef80090e8617040e884e509da105c2c4859b0b9e0f244d88861100a20ac42f87d90afe233c39987350e6e1ce447388830dea1b0433b8bf5158a17b427c85ad11112a5e39b8799152e0f5a552caa512f1329644188a313f6192404f84af02bd32362bf8a6b0e6a1df445189a8944b00243a1837f00be32343d2423f847e2892651c5d51871328617b8a26993f0a9c151859d03d2150264ec62b131a2ecc3e182e70efa305c42b4c9b90ea20cc4fd88429933202c5eb880c8b8308342e082a8992f29ac3998c9591ce324e315898c9923194c3de8719065a0c145038840991f0b9c3ff49b98b0e18922e4c20d0b9226e2645c2e71011053e225814e8b831704645414f8916053a646c28500121d0c1bf832500be016c20b892f0a6e1ddc32181830dc60f245fd82cd0542166a645c5c9082d279e405880f184e20324f2c831108221d44f388568ed70b043b548bf917e15fc2be8874917f202c2bc880c8f170a141bf832517f60a8c3b5c7910791053e14280090e860dfc192876b029e08342988bfb0f160fdc20b85c10eee0aa40c188be8f1714c4106846d0aae13a42e08416829f1dac14280090e860dfc624878b08da13a40a78777082d1e2e142837f064a0024201842d085610bc4f282a703c624b40ad83650c291dae14280090e860dfc38187a50c821dac27480d708da0fac21683f713ca081c43288050f161ebe2bf88608f1720ac50e8860848b16ac2a341e583be079412287af0f153226054819b1285321e33184310cc932162fa864a8f830ea43e049779106228c4bb832e99070c6419c496d81661e6a3a1c37f027619143a1896c990302c423049c9815e272244fc0a3113d31fe17482d7032508ee376823a98fb0cfc19b831b15f12c0e25f8b02983b221c60e49258b7207e44924bf78eb6228c5fb4c7b8eb627e23bbc6430eed31e6193800c98ef22c43284c7585060a8a345c5950d1528be2298a2e86db0db4364c6c901e531ce1d1884098ab2b3c5c2cb850e652e66342862282171f7c43b880b021619322dbc1fd0b6e2e6439a83a5074e2b6434b85a50f7a1c645cd45b783fa180419688870e6e0b9c54545a58c5616944c3864d0b6e12cc38d4b999106228c19a832d17323152638cc53069a079c16383c6986f032461b4c6f83f607b43464a39947206b2636cc31001931ae1058c6984360032512c3250a6a081c51241038896232c5b581891892001c0814b1f8c322c7a555c227155512b609d84ac955f18645574b7f8c2e2dfa2b9c5830ae5024e051809291f7112c47d4b8b85d62e2a5b6c38b16d9220630d8880931f15f44c74b8d84a2000a3c5c3750f151e9619287a495d70b5c5c6463b8c762baa049c311012522660038898827b191409e4ab58c6a2ad24b1c06912c52ff63218bfc8ba3111c22486930ba1319e0f2824a8ba31d2c3aa84090ba131962be82e704b51bde37b832c9887033410a833a9837) (q (ReplayFast.packedGroup 6 0x198a538c67d0c45236e1ca88da949b1bbc4bc4a2585d62b5a4f2c1ab05d60f620d0c43f03411d0e10a8742934f124c5d4497f8af2328a4bec5b305c22dc22efc2e10bbd25b60e9889292a30e4446d492d8b66192a3a3c74706d524862ce829491d325b419a48db819225ba414cc6f0f36029c197481798de1d3a2a7c0d1092e23cc598854f041e08843e0c44f00191ea61738a588f171f1454b4743819a0cfa314c5d50afa0b7c2efc5b31625176e4be86488b830e545ad44ef8c561e543cb88e7114619c424d864c8477176411d443383ea0cd2209c4e5070619a21e0c319186d0d261be8338862301dc0cb803d0d4e1a5a180c21d14250ae618687c085530e2453b895112dd09760fe825c853f264c126c8a5130d08fe18880eb0691081e27684d9082d079e1d88b5e83cb0c1462f8201111d07562d78c5f0af224820b8cc5f0efe1e642bc85af05c2236a0b6c68516a504661e888a512790226192837f001208fc15c808903aa1ffa044c00905720b3c0f2808917c205b44128119105105b61bf832503a904661d1829e811313bc004c37f02da0934004401982e20442004c7b506fe0a140b68a2500320f0420985db03ce177c10383990e0618a41b380090e8617046508419029e0c94044878b086210cc1544089850a0dfc0048743144a17040b683c1194200642ef814f0826176c0f3820707321c0c3058325001607a41548301086202240af80e114a204644dc478b917e191c4f382d10f161ea41cc881702be027c4a1833502ce1c54443869b0f6e098412d864b0c9a18b403b82b70b561c6c25b88688f531ea4418481797fe0afc1a647a9906616ac3d2ca4d18211e4643480b10fbd1e2e42b88590f4a20a22efc37f050a28940b6820707320c94151843383be0d32103c37f144a0a140b683c11942006420987b500121d0c2e085db03ce081c126c20b14ed081e323837f049a279c103859d054e0b442ef885717ae2162126c37f03d20a8c58a8b8518ed081e45f864713ce23a45fd41e7876a081a0b6c01908261ed40a7837f00121d0c1428a250b8205b43c88a27054e0a8c219859d03d2082c2ed8207073224bc0dd815f013e079c5d7884083cf079c126883110ea0c141988c950e1d093612688330baa304430d862b14e21dea126c9fb0e1e226c5198862840f0a141bf8a250f220a8c0ef8c2483cf202c403880d10021ffc31586170a4a3044182877b0f0a1dfc3d187190f6e192422b895a82db00643da837f00121d0c1428a250b8205b40f3824d125a1e2c1038ca1055204dc656478b83ce0dfc51280090e860a142e087b502da0dfc5d847779222222a126ca271761079e0b687b50c8e0dfc0048743050a28942e08367026e3284401880107462c545ea82a282db09441bf8285144a0c940b6820b0546205c12681e70c1632c2126c2bf049905b63da837f00121d0c1428a250b8205b463b8b2f05ce27940fe882507462f5a0b6c37f00121d0c1428a250b821ed43bb82a70b3a05b4173878b1972210443a8231060a1bdc632416d84a222fc42b88591072304429282310c3605b43bd477786fe00243a18285144a17043da82d10f161ddc42b88590f4b16ac65747778f6a0dfc51280090e860a142e0814f05a21e2c12888bf0bbe31cc2d5897e8bbf094445f8c9711d216ac43a401986fe00243a18285144a105c3d285370c860064153859b05821ddc2ef478b906220cc41285ab134d1dde00c828506fe00243a184170eee04dc1678cb280330dfc512828500121d0c20b8777026e32843d283990f6a17043d480191016200c3c881e5054620340f48b3e80332894142837f0032082c1518791064a0a140048743082e14dc00c820b03ce0dfc3d28a2505460b443bb81370f5217043da885718fe1e2a642c601068931fe19282471876216200cc37f144a0a140048743082e1ddc09b8ca10f5231fc2e08c77003131fe1bf80090e860a1451285c1117e15fc0f2885698ef0dfc0f482a30f22215c0fe882880331ea42ce837f00121d0c3d283990f6a0a1451285c1003220a415c8bfb993a216200cc0090e8616741bf8a25050a1e941cc87b50b821e440f283b5003224ba5d7c843167f305c3158baf0ef5006600c8831108221d4519862b167d00660dd80710032304443140198ef6239c00c8c93106500663c287190ef632544218c9b0c5600623d4c0090e86105c1bf8a25050a1ddc09b8ca10f4a14dc2e087b50f522ec416782b90ffe082c3c54bb18c8e2ec45eac1e913cd2ec61cc828505462c561688c988f531ed40048743082e16741bf8a25050a1ddc09b8ca10f4a0e6429b85c1064a1ea445f8b1503ce2fec1268a7711d22e1664b8b2f90ea07f441948e9879a23a258ac37f144a0a140048743082e1ddc09b8ca10b821ea445f87b5079a16743d2839903d223a664e8c8d10e91ea6004874306fe1e941cc829e869715fc0ff83f104890a7e27781e5047e14d4512828506fe0c9414f87a906030a8c0f382bf06010a7e004837f0e860a14512814f0f6a13bc15c82cf03ca0c94035806907921c0c3d2862908322f5403885350016050c14f81e7044e0d2c63e8824869716ac173857f06961c74390889b0e3e228c36087330f8a19242f683d7151e18642ec86751566126c38d434b965e18642d5857f068a0d2c17386090bb223a45c486b30d76) (ReplayFast.packedGroup 6 0x107c40085ab126e187a42ac0fd0d591eb630f85ab172503ee24987d8808f047c09280fb008e01ba1d0c3a105b20f42388c3810cc5072e03581ca803f007c02b45198c2e1864421441f895e12fc263883d10aa1faa00fc01f083e1c44091c499180603f431286230816274424086130a3226c413281228e23107c02488fb0a03160c5be441f9282124c07e8a1f059f1894165c5830815007e00f87ad083e12642fa82cb1006216c30b8859173e215c3d785ab161a187a165c01f0f5a107c24c85f50bf6185c07e82cf10f220343128577081612344e8848110d6184c2808a2b059626c41a787f903ea0b24125882101120f1a167c8050f5a21945c2801f0f5a107c24c8b9f0f5e03f4432855d0bea17ec4348a2b05961fdc0f487110372047c01080bb001a0c8429a8247059e31c22aec0fd13ea234a20fc0490f9a23ec3f1848f173e2e143ef42cb85ce17ec165832d0aba107c25b84c9110e01dc39b87b714d62b843168b8e8f5b27cc00f456b8ad6287a00fc01f02bb257c311401f8d0a0124498801f11f6124c4dc401f9262250424980fd0c4a287c2b589b106a62c543098b17109211f4255818b078e140c03584a30042072c42885fb018e047c090818d003e2a440ae8735072e220c3d649f5889612345ab856b162e26c2498c0491262275e5cf895f8926250602487d8926323ec491c493123303f42058a1e91f7185c3f0469388961a4a448c0a718dd05ae0b5810a909b0e0c1b547f588a61852244c48916c20fde1fb84168c3f17dc30f44e98a6218521fcc4e907f11f5e4d4832c8b6f12fc2db47b396da2a623d6c71106591e46432891310311dce1708a8a84d31374134471391462e72081c44b020611fa388c923146a1ff22a5c54b0cc11bde5e4847a8d270e5c275866707fa11b42e584028cdb2244196414182ae057c25381408c3f07f42d5854087f303541fc84748bb728f420b4589816206021fec46d005e11ba134c46d08de25043d640498092015e30c883a8093185c4318589091e015c2c185db0b1204145a98573048609ac3428049170215c41fe847906420d4c134800c80af176c2c4848500ae17e42fa8809101e122c40380b1141d176e2c485db0b06122c4f0885d0c3e212442880b10bf60e7c5b4885e8c3f090c2b98583063e0efc5c083fc8bb7015c40245b78bb62bba2c4c61710c6015c21386248a47218c46984278b062012165c5fb0e260cb202bc42700ae17d42fd8b0910c1015e02b82cb080b2144202886489b70f741a744278596185c431858111a5101633f89028597185c43182cb10b90d564c381e917450b2e1aa8581084e101430c82cb0c4219fc41d886516062e7c42484790d59109e1aa8581080a2f1c42f435586aa1014209c9f510bd0d5605885fb065e121c28280b1080a17e438b87150ebe22345778a83190212bc3d783550cfe17dc43087f103fa15041c787d686ab0d5443b440580ae21421fecb6306a10d560fe85f90bf602c4198886510be1c5c3af8aee838b17dc0e243298afe15020e2c5af0afe299a085c09102662464079405780ae217c08585fb07fa1fc40e2885d09be2f6c04f80c301aa0cbc00688870e6e1edc28f8987109216cc0a78818838b042c2fa85fb1096221c39b87b70e5e18b456a84b715c5042e432810b0c2e218c02b885f038a015c1918b610cfa187c483857710c219f42fb85fb03fa217405883fd06621fc438a8887111a1cdc2a0851f0b3a104c4244323891e217a0e2c0570bf217ec1f581c5090a123c2458867137a1d8438c884a838b015c30c81c513e620fa0e2c057038a217c22a867d120e0ffc21389410a4619040c68a951091071602b810506520714191867d120e217447d8c01005e10b44a084db01b60544334432390ce112c5ed809f005e003419085350c2a19044af884c838b015c1e68105038a219c5ed83fd01861fd20e2c45301fe11fc23e8323000e19f4280861f120e15ac2b3840508060d5430a88fb084e190406189d7038915b658d8a6a8217042c43284e507fa1fc220fc5fb0dee09821fec5fb01522d3c46c410b90be015e1fe848710ba042c2b684af00ae1fc4275886480af06a42fd80a916d219b45ea832f074a07d40fd8717110e1a7c3ba87370292144c56c841f00ad15b630b861907fa121408581a90bee112c237809f1076218c4328a9310920c7c32086150a5a21843d781fd1261042e1fe81050ada042c2578589110e1cdc56785b710c116262fd832d065e07f4388410b8c8e09442fa85fb0c9a042c3de81fd170515b630b886307fa12145cf43fd8352185c08285f50bf62f540f481fd0b121a4c17383fd13460f642ce873511060cbc04f871114fe1dca1fec61710c61a4c5ea81fd0c3221840fa81e904a216042968a7f0aaa10b443285c70b7e206c5fc841707fa18fc2b6477397b621aa388c09f17b61e42349cbd50bf61a4c12b87108d2717ec5a48a8a8b132f540d485f9095e16240588c810ec21d7439e86a10ee604542888257175d16265ea81ed03f60b9c0d484af17621ecc2fd83d9065e1cec05087750a2a1444349843b09f2219442e87550b122cca3d9c5f50f66193433688aa97ab06a4173855c97631c5c44387750e6e14445d7c66d07ad15762fd855d07b12e162fa85fb16112cfe5ed886c962b0c7c1a848f38b0623ca56bc67f06ee))) (q (ReplayFast.packedGroup 6 0x145421f8827155e08b4642432d87460532129c85d04a613041d181a3020a0b9c1eb87330e6a1cdc39d88e70eb61bd43ba86770cea144c2e985e50bfe18dc31a843f08762124415831906fa0d2419b809f03d2119413080130eaa1aa401e42538746068c1828b51065a094c2f444378c820c641be8b9d066e078c0f0861506d20dbc228813f830604fa20fc0cd0db905360a6841f0c0226ba020c7f10082329a20fc5d50afa26340a688e51101073e43c8875035718ac58440b9920e218a020c85d1762124c05c8041039e212418683a30c6e18e417384fb09f213dc517841f086e1c8444d871f0d821ccc3e2843507ae19cc22d818d0356142c2e9844310621c6c2bf8a88888703245ad833f024a0c6c011800c886f13dc1d1857b0b8220aa20fc84909ee107c44d8733086a116c41580c915f60cfa20fc84912f6039c2408311973e102a0e7c041039d053638f87c50e421afc118857d0cd62632020c0b917620e8c0208005909218dc5d287c90ce618dc1d183050b1e147c53286390ba61ccc0f681fb11361c9c4bd835b06b20244002404187460c142c7849310f62adc17383a3060a163c27d84f90f5e218440c81fd062221ec044800d00ba13dc58f814d01ce008c012804108fa26cc2218451082e13b42e5843686231c74390889b0e3e1df434d87330f8a2a5c29e89d50bb219e4359414d818e003c1738641070613ec27c84f70746041458f87530af6039c116841f023a0c444b087a1029a28444e9428785ce0e8c51985d50afa1c7c3c540b9976202e4143884888b70e541cb8810850f0e8c31b86550ce902e65d880b9039f2b0441541978746175433b87c90f8e1c9435f81ce8173124c1a980b8826f0c9c09c8c1b082d02e61d188bb10f62f2405c881907462604173808910f60414430800d0f5e218c0fe800f018e04dc286818d0f920f5c22d8734817321ec5e48bc705ce022443d83a310c200343d781fd018e11dc0cb88630a1e04dc0c68511083a0f5c39a88830efa02e209bc05d0c820e0c0af815709da13642558137082e170c1438533054e166c3b585cf06d219dc46b857a956f2adc40c4bc9978e2ade0448543001926064c08a328a8719041c18543156d2f1e1d188bb103126062ea871f0f8a19da414c62b097e19343de873d15c21c6434b8829011d23b641385f08a1b15fc173873d06220f5c28688ec88b71df44418675130217f422d833086230b9c39e86eb07ae0c444ea476f8c820e0c143829b040e199a0cbc76f0ef21dc4473873d0efa19d433b83d70c6a17640d5853d032e1aca5d8c3531075285e2248a169747228c3974543840e087c02e89b2817307f44fd80a701721174294854296af08c415c4777816e1ddc1e94ac181922e0a4c2c1ff16ad15ee1818613130a0d1a2b1c25f158200f222dc45b0a8511de1d182310af628cc292871d0e421c7c3be86bf0f8a11dc2a185630ac22e8c2c583ed0f112ebe03d851490f702ec43d4ba38baa19da5cec319148e0d225c9c1e100192e3e05b888a915722ac3974b85843a0cda201c02b080521ee193887a97070c641a4487b81ee21ea5c0c62b15aa2e222a6c54d0cc52db618c88e08b8f171c3884b5787e2150a498c221041e003248cc3a3073e20da43dc45312610826624803108e1048618b8209024221ea104c04501a20cec1048217123121ee068833b188621ea59cc78711ce15842fe8aa0824302f407a812095c7133453187bd0e5d19b630085fd0cd92a0610d820b12331f0462448db81ce2d5c62441cb91b60c5c0688b3906920cec23a846f0062113c00681df18a60d341e381cb00d6012c092435386a62142196c3d30e661cd4473888313020cb22b5c2e71875038e00580e286a7124c48c8625092603f42b58b6d15c60bfc010835306a22c541cc8613109211f431b84f70cea1f2439e8a8096db03f450f4b63811200325acc317169f03f45a4cb031652291a58dc1f50a3a29ca571c0fd16520032531c7190e7a298a4e8c45513a22b8c2374a6394c628f651e830b17cd298e570819f07a6298c1ec4b0d86fa0cda581c0fd0242047c043892a95c72ccc3f9441d89f21072540c18d07320f4a488c9111521072e0be81cb078d1bb634486ed046d19ae2fe866b0ac1299e18f8b1515020d3a388c6410e212916441875b148922ee16d88ba858b0c7c1b4834d058a319a32ac39f0ca905060a0818302ad291e05e8a4694c70b944bc419f8322067c34b4a3d98de23a251ac891115d23a6474832c941f19043314911922226421b2c137063e1b8c037836504920d3245dc3d10e661cd44738883130222ea4fac0bb018e00322c6c2db14c5023e31584bf0c9a1ef438c87b111ce0cb419a808f061202e4344868d0d6625e427d8a2286bf0d7c2c649d78676085462449d18c7a2d624afc0d712d115ae07f856b04d52506062893781b20032498c13901390aae2e582aa9247208c1c587fa91f700bc2aa4859871a244a20fc0c7008206d408e415d8b6a014c14b401f803e057207dc0fb0c45012630c8844803f007c0248683083e23ec49185188f5b185c43c441f809203ec00f89d70cfe1a0c31285770b0621943d68859083e186441f441f883e1eb242cc68301fa287c17f89b106a62c5c1ee80208f5b01243ef87ad0f99107e30c841e90af0494238861f804a312220fc5f51082) (q (ReplayFast.packedGroup 6 0x250c44381a50f6e1cbc56a862d176d0d56009820707320e8c1d383a5011e02c434288c9090e211418f8381101e2cf45a98877069e0d341aa8878870306a41738a8b1286225c39a873703da220c367804d172d0d5607382270baa162460286bf0da1023e34280330fba1f8c3e984bf063e1cbc3de873d07021f344f28355011d0e0659e8b530fbe0d343f0822718150d560fd8828840f004c01981cd0a2600cc0e6868510e6081c404862b167a2d4c4378b7910e1081e5358add076e1cd443785d51106228c4388355134107363ee87e30c5612fc39787b10f7a226c473873d0e3219cc33a898d14d6173c27d87e10f9a15cc3e9888b002e27fa009c85d0026217a09dc6bb0eda13f2009c45303522a54424851f00260e041c183a707460e6424380b102761cd436689e50ee606044bc87e70d8e081a09dc4870162220c522884b09820c0c3f587e70ee61cdc36781cc8027147c1d383a30732114c0d48a951092121c058801302761cd436689e5030225e407386c707fe081e26083968277190424380b111061d6c522884b13422a7425784bd0606180430286070cce0da44de859d04e2006c3cd84630e9d004e28f83a5074e0e8c1cc845303522a544248641090e02c459180130e6a1b3454589e50ee6060408a82e701ce081c044800d001e1a92009c4530352121c05888830eb6291409d884b134212f43b982010e6e1b3c009811487ff29443f5420794a2204a0e6cacb030104ee22981a9152a212428f83990c822c8c0198487074602c42148071087e111404483ff001a003c02e854303d226cc1038417027621340ad8613039a05fc25645438eb62a74441864107860cc425784bd06061804302879b0cce0da43a7859d04e2118e2e986b8888b1d6c32080b110260c7c1b484630352121c2308515088a1de430a86a10b32060459086b488c712bc333868b16420d32214c1a9152a21241cc86411646121c058875b153a0e941d38819011215ec2c7800d001e150c63981f30eb60e941d3848712f21acc37d846304fa1a3421484bd113d163e32083ff063e213409d85da8af71d6c54e88830c820f0c19884af097a0c0c30086050cce2e241b4859d04e21ae438d451f88a6144e0d4848701620f4c5b487330e6a1cdc3008607060a0c2418588e711061d6c3678675137a26840c084fb00361b12287c3ed08cd135e25e843b0a2903c65c4825309ae03c2286c5d516be19dc26bc2d90a0e2cb2255c4fb1711117e26081470dc21cd417083d888a700cc3ec442996ba1c6c5c485270d710ffe27685cb0ccd0f0e4418c7a872f03cc155c30b0555023653a86cb01e5004e3038309061626f400986870e820fd203ec0c91811005e00b8763011a0f441e9875300fa0abc4b640f7832203da019c03310bd058e31b8aa914b21f2417582d90e7a1c6439683d3065e058c05b8a3884cb307445c40338066099416742ef8e321c4a167c6851205085e19d821713ad09960198005092e0796167844b164e23c45d481890a06104426b8ae481ef1acc34b8be911d100ce0198ca681231dfc3ae854508bd011e48a800c80672174428803317620014023849318060e8c0d18777105618945d4837d072615dc424863710c6206443082e10b5e2eca023c005176200cc2498c0306a6011c21487f0808f2ea4312804707060e043fc87f703ca1f9a023c305074604140234033800a07545d883a30066068c3bb882a8067124c4158bb1060a0e8c0028353020a189401980478786212431b80910e1e1ccc4578a9107a2027c0c682d1024a047c13280e7008e1d8c38e871f0d861f141ac867304e2292a019c00517621fc431282cb07460bbc073876311361ccc019887d103100ce07b86470f6a0034109803285df190423f84810c2612ac494884c812318dc18283a311361c9c4738b1f06b62a3433a8091093a29f2155c0a7142d075648f89150e8600320dac5d503a903de22980f70c4a0b2c23f4033872e2ea402280c700ba2fbc0928033036a01bc17782ab07fd14261778c7489d31fac1ca852118f913165378a3c829b0e8c0a64005800a217a0cbcc69067d05360a68196889f16ac2bf86490f022f8a216cbdb08162c9c23f818917790016002885087f3226c4738a290ec50a1e309844f12620cea0a7c7b10c9900160028ca6827f16cc329404b829e0dfc309860d089a113c006836907f21cfa020c559081500161a9800510020104249896b017e1f9402587fe823b0da409f836e819f10b42e640058082124c00280bf889603443118bdb08e2197c19f88eb067200c446e4005800a20aa015c3a3195100161a98493008220ec18283a30b1e0a1c025802b0009012e1d1844b03460f4c39987351136220c58f888b01ce027c23e8bdb08e2128c281806902fe0474012804a805725ac22587e70ff211dc01580bf019e0032015c44b08ee2f6c23889d116660c9c006802b006226ca23bc5350885116e274800c88870c9447044378baa2ce2020c04110a10cb656188cd13b9094e5c48b5d0ce503c633b86750c6a2e22020c805092601045d88b9910ba094c1d181a30eee0cb441584c103460e8c17383d70e761dd439c86c10e66239c393889b0c4a15dc27d84f909ee050c0828a2f10c62e7c4308a8f086e110c4248509061a18dc4bd835b0be604ac2d6896501e1110e27d84f9098a) (ReplayFast.packedGroup 6 0x12fc3158013105606a424381110a2a00fc040810a807f121c25f81a9074e0e8c31580ed0c9a1ef43db873d0d421d74545889f05b625e435386c701e6060408980af007d03b61cf884907460e64076881906320de458e833706722004016820b069e03fc00640ed90320b9c1cf884906320de419c8337005a087410580ed024f0e646398c410019044625f8ba30ee1042e32688a51515028e1e6803301461f62031c2e505aa018a078c0af039903b625f862b0b5615fc32488ef0f7619bc3ba8bc2814718ac453403590be144c229803506fa2124046c07900b31304055839f00b101e61ca87f080e7130405580598352121c039403588a606a42898059006a0e641d1839f109230cc09380790156117a03cc3190c820da46198b83012e01e457c81e1066d00d60d48487006a02ac26080739586170403d40358352121c01a88490c6e0f4c39987350e6e1cec39388e70eb61b3c3ba8a8d083a01cc1a0896f013e0444085835b06ba181c18a827b011a1182039c1a9090e0f4c39d8775083a18dc39988e70ce62a3455884d70ba601cc5c381d9073630bc4004073890e06a41e9873b0eea135c17087350e0a1ccc05780a30b32145402a85e3052d00d65c1809f03b60d0418c86410352121c17083d70e6a1cdc39c87050d9e1b0408a803501da16640ec8073095e1624333859d13160a542bb827106de060c1e482c9058209b440240ed8352121c04f87370d9e0444076873b0eea135c20e873311ce190403d84af0cce167407841db9706027c18c8641051a06a424382e107ae1cd439b87050d9e045408880e704b2166421f81d900e612bc333859d165a0a542ea827106de025c0ed891f15ce2be41218b1483b7076c40042598352121c04f87370d9e0444073873b0eea135c39988e70632190403d84af0cce167412c891f185e14341a8824315cd096632084af0cce039c41d81db863229dc1a8802d03be089400685bf0b8a04f420b407b8e761dd40d4859a80c7296c187860118290166289803300b20e641d1839f1092190418c8c3306d2018c0a18b83012e01e406e881304360cda031c3190c820da46198063012e01e4409870315f101e653b802d1725018e18c896f0b1e0cf202cc4530a2601e403d806300b107660d4804d05ca0f3a031c63700c613040d4848705d60f5c399873711ce1b3c33985d303b2028e39384b1097a130405780a308ae29d43a7868d0dbe0c4c09981da80b3212426081a9090e0bac1eb87370e761b3c37a805903b301342a1880480b312bc3208667063212f4260809f015e028c4b78bd1067a0a842d2803b0d62096402c82290d1a1aba03dc4530a2601e425884bd03b201ec31b8acf0e66239c546867315622e1a03dc4af10921904333859d098206a4243851f00f60f5c399873711ce1b3c08885db096212f426081a90bd2204c32987ea8bb706a403d83d70e66239c44d85e480f7212418c84c10bb60b9c32a891f163a01ec19b46558fca1ff4329c089157d147e18c896f14ee147c0168afb0ca60b9c1eb87370d9e1bd408880e706a2089c0ef825b0afe30d2329c7e50ffa03045b141d988a6144c03c84b1097a06a404f81d907ae1ccc44d88e70bca18dc04745e592de12c425e84c1095e06a442486410632199c19e859d054217941a385e981da03c22f2c601011d0a8640987eb12920a820ecc09f17a225bc22b80af096212f42ed863705b20b9c400830d011e1f243e187250d7a25ec1a281d913f9176e5e884c1095e212432083190cce0cf417385a58fca1ff404482a18542086c62b800c80f3169403c45c18e6e1cec3678775175e04522d2c48703521666175843f11ea0f5a2a1cbd10fe230c44e5451f97a2247c53b854300f700b44934079835201e44248acf090e1ccc39d88e70eea18dc48284f909ae023a03cc1a9090e01ec2cc851f010201e4504451f8a3e16640d48acf0b37121c28a841d0e661cd4473875b0b3501ee18c81a9090e0f5c39987350e6e1cec473875b0d9e1dd428a85a500f622dc08a45a5890e145420e8319116e166e2438a010836023a2ccc319116d163e409876f0fd50c3e1878a5a8b13190418c83690cce09c4490457b8cca19043984543862e2d9228fc7790e7a2b3a289c013105512b61c983d105b61f3a255c84906930c5c471834d06fa0d2419b809503be118e016800c888b0adc2b04013802621421aac64112b9023e33984ab0ce9004e047801300661f6c433886d06aa0e8c41e839f10920c7c1cc862b0d0a11142318807167a0d344348b53044e16ac50c886a88c70b9c0fd8a8b13461cd42d0888311462e9c5ca8c6e888b0e941d3862b088a0b9c175880712f22cf45cd8869110e1edc2d244459516268c39a85a11106228c5cd8ba686ab18ac5678c550e661cd427c88e71106228c33989870e5e162c212874f173607a42ce862b131a16ac4358a7f10d1081e26688aa839b00e408a408f802600cc04788490c6e0e7c0e68a95154e144c0d281950e1e221c43988e70f6e24e45588ad5096e094a047c013040e0e641d183a7074a0d54047868510e620fc18f8445167a2d4c437834d10e216ac1138a18888b20246458429870207b40fd83ff130e1ef439e871915b22e5a1ffc0b10b6216841cb873515b22e5c38d8887096e1edc3974397910625dc19784b7158d0e0631580b11342))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc448874e80ef0b9c0a6857d0baa20941db8b13074a0e9c079814d15c61fac2ea857d05ce18ac00787d3093206e403b87330e6a1ce447388a30d822a84046864c80ef0b9c58985b10b422b8c007850507b2031c03f80770be21e843cb84ef0dd61d3c13081fb18de029c07a407d8c560b9c08c884300fa1f8405d8ba110ea04d441081638b660a7a09ac7f9043a0e4419f891d15cd01f6173862b1742264c14f88750e6a16cc4518821118a087403e87f882330b9c0a6857d0baa177c409897f10821ea442480a38632028a047c805011e218a07ac8a30c5a0e5a070c7f905ce03841bd8391109220841cf8a73114a30f2070c31714ee25bc573820f0416077c43a8821069a0e6408c40bd8336081a047c08f05ce296442480bd10c901e62be8078817b0c7c2ea857d05ce18ac61d80bb0bbe02f409a80f50afa17542ef881106fe0024315831f05ce2c4c0cf859d073203841a641358c5602ec17387e901eb0edc58983a5074e03ce1c081fb03da0ffa05ec31f017a028c3f3837b15a502f63fb881f06f60024627896e8177236445288c4811f003c282808f01761f343ff880f101a12642ea86250aee102c2ef87fd01c6212405e87e5001203f453340bd816e02f2071c307073e058a05ec62b099a25dc3e18aa3026902ee047800f01761f8c43c849905ce15f452c8849063e02f458140c785ce2b8453583d9074e28e205ec31f106a027c05e89f5011203cc41140bd88aa03f40718a668177023c00780bd0fc220cc24c8ae30c4a1fe42bb81b9145a027c06380bb001a0c840798821011229b2079c2db163607d41cc8335069a2d1c38a40bd811e003c173857d0baa296442480bd01e6126418f8b0281e70c7c17387d115c60edc3e58b13073216742d9834d0f9e02241bf80e19476092c1628283057e191415380df80be105a05ec2e714b2212405e808f063e17542be82e70c5611540cf8b13073216742d9834f01fa0c7c1a780950f9e037c070837f005e00b40798556817b023c1a080bd0ffe203c406880b13ce18ac3c7897f03e6261c17582d90f621e1c4738a4f131a03365268236817b023c00780bd0fc620d443c8877093207f45328849063e2c0c18f809f03fa0cd438788870f0e1cdc2b68a4e817b22fc04780bd106621d45978a1d039e16ac50389a908ba0cd205ec2e714b2212418f8259192e0e644df408f900a02f457a80cd0442083c18b808f030621e400687a901ea299c424418384da060c006839901ea238a136c62b033e03c61cc8058819b09b400740bd862e02f44318865100a0b9c2be85d514b2212458980a30b66206205ec317068203c43e6880f101a202c06480cd017a18ac61d87e5001a231417582d9099a07443d88c0b046e239c3778979131903c645f831704b2032406680bd01e226c20cfc2e714a503c60cf887910ee0034173807903be296441180f114ed067e113862b04e221d43fc82e70b5630e426688c513e223dc2ec87bd00fe067c37586a70ac509c61388a8714ed09c617385d512fe1ea458988490b660de440f408f8fc61f84173857d0f5217543ea808f162509b618b89b909321f3412cc7e30fc215ac3ef4257891e2e7a12ac2e1169907de24c8c0283c312645cf41db893229c443241d98cfa270a0e6c427093218920e4c31709222d3a0d1c4991751060e3158317001e12645cf840b160628fc06484f70ff2288c4ab88c4830316bc3844151862e124407e8b03126a291a085c8610fe224f40858818826b124451f41138fee207c085c21100f903c61bc884881db2db40888b830132118a047c0a30b661f3a046c5f109ee12bc21c407b8b662dc203cc1f90b5e1e92039c49f089204d2031cb3b18d61ff202cc0fd11c500fe44d88e705722aac3394035861a0d7c4bd400f90be003c1e684550a25003e1e68033007e01cc424800f0fb2016401a81e910ca018c53b84e903520e6a031c03f00e621241e680330fb2023443240538ff6311c19f891f011d003e0398849021600fc01a80530352121c02c807b001e2b3c39b873b0d9e1dd4078841d00f22b3c39988e7151a1cdc37a8727113618dc3fd884500c60e44186897b0572208c1ad80eb04aa2b4436d400f80e6014c03d884900b2042c01a81e9066e0cfc18e831b18fa2af40d48487013e076401f8035079a00cc22a81c901ba2e3400784af14d203b455c8722811f2af43fd407b890e042c01f803503d20f34019845514ee2bd404f8acf03b201ec2578b8d02a20722029c0731092042c01f803503d20f3401984550fc6014c3e9830d011e0e4c1ca87cf0f96072416d81f903462e3444e87df0cbe23e43f0408f861a18dc19b833f063a0c6c55f800d0f96003c561873311361c9c473834512f60d6c54681f680a70f34019803f0fc601cc4248637021600d40f4831714ee2bd449f8395095a027c3e787cb0e661cd40d184c111ce18ec3708149009e014c0474073821600fc01a81e9079a00cc18c8111066e1f8c1bd80730ff5042e1e68033006a00fc085411186322c32085c3a3073e0e64424831903d20cec19b809f06fa0de41bd87e3108a208c53d87fb11c6130407381810d9a1b3c370873702920a441ec40f38c1614b416240ed890e076412b807b119d00d61e68455006a00fc43240af87222a1419b40a386f22e1201fc3cd00661f641e684550146) (q (ReplayFast.packedGroup 6 0x16145be800e80ef160c4314001800227cc0074071874601dc4454053978a27aa008c5ab130e1ef442183a3001303dc047400180a600d40078001109218dc1cf800910ee20c41838011152a2a9c0ca81a50e1e221c39388e70f6e0d6c3398a23093a2e02008c5050fbe038c08c4009801201c44324009806a003c28280090fc620d424c80e3180621e2004c39f0c6e00d4128800f0a0a16ac03f864b0f621ef439388e70e7a1c6451183d107a605a417580f5115e0c1c05380b706b606b424e81330dae1ba2000c053006a003c1ab800910ee20c403e8001017a02c431585d5131a1f243e1873d114625dc1e8801107a5000628283a3000202f203ec62b006a003c28287df0932300c43a807d131a1f243e1873d0e4a228c1e883d3118a0bac16c8a3902ca2c7c091884080fb00d4007812318e50026432800900e301f42d5862b006a003c4c387b10f7a239c39e871901e619cc51183d30bb205a403840f3874a0e9c038c50100e220ca03ec0cd0069002601a800f01e61f8c41a8499180621e40b888230216002408787fa801300244fa81b906fe0494022807d0019043e05b80f70ec21f244c686010bfe18cc31a832f110e1cdc1e883d305d60b640c8871b07da132c23240f78e7a1c641e883d305d60b6407b410b806a003c1d18123108903ce01a80cd01e503d63e881f7106503ce01a810f001d0336128807f8baa16ac3158987184e25fc3d882eb05b21e1c4738a4f0ce6074c1d180cc80a703d401a800f02162124029887700fe02f6280887480ff0e7c05e83cd155229643e487c318521cf4451807f01e62102029c035001e1414029812710920e7c31b8035001e02f436a87b10f7a239c39e867307a2173c09a821110c61fc42c1856f0722311c6364135879a14046154053909218dc2ea8aa90af21f243e187c70e7a228c36080e904aa1b5441187fb04220e44029410b8216043a093c87914be300a087c50110c5042e58e810e81eb00d400780f50216212208cc1f710e9042e0858035001e1f6424c81139806218a085c03515521f0c451810b10ee1f7c61e893b0225042e55487c3114618dc01a811910ca24ec08541198daa1f8a07acb1d01ea1f6460183cd021e21e443a8c2b0b560544084410f90ca218440c82e112fd042643c829f108503d624c87d881bf2424419408d8dfe2062045c4e506a900d600789f3006901de1fc870e806b219401a880480e3212c4d0830906160814512889280b31ff432a8a12806b01643158035016202341db8a6b0ba61cd444188a312ee212c4d08ad5096e0c2c40b403580b201dc0388034807329dc4b7802d0fe220642908b62806b18ac05d82e707a21ccc39a873711361c9c47388a30dea19cc61e8ad50c5a261c32685cf0bc216742d584b701f220c440f874f00fe210401a87f70112313c50981e90436096c130800d045200e4045868c80ff1fdc1c88a7712de086c1058c3480e3016403b80c7001e14142ac8071073e212431580bb04ae01fa038c5ab00e101fe18f839910621fdc1bd834d0672091c069812680e30b9c315864b0f7a1cf41ec8ad90f6e1dfc3ae86eb074e0e941d1857f03de27c40388aa504bd01c60868109083601fa02cc07700b201c43e6408f8c561ec43de88e70e7a19cc51183d107a617640b482eb147101c60e6800e80b301dc02c8071021d01f609c807d02b101c6173862b001e0f4439987350e6e226c39388e71106228c37a8673187a231456a89870c9a18b42e785d90b3a16ac2f084af096e03e43fb881f0eaa1d3c07a808f109201c4420888b112227fa038c00f093201c2047ca3514c901c600781b9063e0dfc04780710dc60d94322864301be056a047c62b0d762acc047809f160503d608c884101ea00d208cc1e110621fdc4a8881e821f0b9c31583d10e661cd439b88e711461bd433989870b9e16742d585e10fbe03e62c0852d155a29fa07ac83107821fda02cc3a300b220ea063c3a31075016603b800f00b20e7c424831f074e0e941cc82e70a0a0d3c1a682490fb203e4037807115c6031c51c84c90b6223da063cae30c56031c39a88a30c9a18b425b8b9080b30e7c424831f07320d3c02c80fd0fa1016602c87d88037069456c803b0e6e1b3c37a8a9b021d004656a84b705b2065400d40018c560e941d3800105d625e435d876d00221eac4c387b111ce13f4550401b8f560bac35986fb05c22e2c38587b10f7a14ac2c8871904fa0c244254011816212dc00d8a4280030e9c1d280b10baa18ac000840d099216c44bb864f0f8610f409d8aa080030e9c1d28381016204640d283d90e6a1cdc45180f512ee1b3c3168001002212dc34786c9021d04661d383a50702175431589790d761d6400d8b910b4218b43dc86c1088217ba00dc0b1096e19343de87b70e321d74425897500361e6a079c62b15aa0e8c4c983a107a6193431682eb032a2eda047c3d912861cd40fd8396811b0b9c1d283a7085101fe01d875680fb135427181370c86105a01ac035109101de0478077101e21e40a6884480ef023c3158077100220341d1898d0f921f0c39e87190e4a228c61e88c50fca01f43ff89ff0ec60f4c445801782ca005a03ec7fd072214840318337067e0c6c55e4077811e01f431582e700ee210c41983a3060a2e9453583b7053e1ef439a85d30b62193444184b713fe) (ReplayFast.packedGroup 6 0x23cc5388879023e211400f83cd0066004422a80cb09be2cfa008c5d507461fec07b878d0f9227ac33b840709ee2c9a007c0050fb202fc06d8009003e0f34019800f0022005c0ec880e802f0b9c195883a8023007c1e68033114219f4087400f806a1f62004c0050fb202fc06d801f0c56002412888f3002221d408f88410092003c4c687c90e7a1c6439283d313fe005c0934011800a1f6405f80db003e0f34019800911e6141406680110fb2047e00f83cd024600ca066c01f0199002600287d9017e036c2498009006a21d409b802b108100d624985591371002600287d9017e00d406d801f079a00cc282811f0f1e20344c387bd026e0124004411f815e036a01ac0050fb200d405f40f58056200201ac55901b6007c45f803481b720c41e680f10066036c41a83cd01e202ec01940f18c2e186441981371049036e06d825100fe03d206dc7ff01b62e8441240db991e25fc09b8832817f02fc00f800110b902be0fe80ae817f0014038c039105900ae315844b00e200ac257814e80e318ac00f844b17b6027c03840af8c5615fc58485ab0c0a28144c340458896232c27f80ff0a2e2f6c24483fd1476036a012c57f03f216bc53988a90a8d00163ec80af079a03c40028025008a00cc30c851911e62002022c49701a207644078c4d17520112012c497079a191c5cc80d10c56191c24b83cd004a065405f8ba9101a2eb4068828716ee11bc3fe84af027d02fe48c83a3063225c440040258092009424b80d1189a01162378045024a146c4e14045808a3122012c0d1092e228405f80250ff902fe3158121165501261d18c73100201fc4798842800b1f640788497015e0f34128811f03b6001405f8048804b00940b8411f8fb203c40688647092e02bc1e6811f02da065442183a316622ddc1738221041e20841e8800d0b661cd462588c6804b184c23784711892146c012416d81a2031c24b82e702da18645d089930e66226c03e881f02e20c0c30988db068d05c60b8833a82db18ac24b88410b56192c3de873d07aa0486225818d10ad00960128124823f1f640788497015e047c090862b12120b9c2be8bb316ee3032090c0af12120b9c5eb8840823f034448c83a306320ce419d82e70afa17541bc897f102621042d989310bda231c625879681e300e43ec80af079a20f41d1861900661264078880703aa068c601886910d615e403f886d06fa0e4c424881b185a0602078c3cd107a186401980f103b221b2078c83d079a186401980f110d607845d0886881e3242441e40af823e03c401c83cd015e05b424b8121101e02ec0e5416d900e21b45d581d910d6185c1a9411f81e200e43ed87cd023e1f8c0b5c0bb0275047e3e6848b17521f7c03f8c030fc101fe30b807e81e31f64057825100720f34078811f03b205ac24b81ca82d721ac2498b58823f00e405787d901e221b4087c13710f103c612883cd0ab2185c01989c309320764436854f137103b60f189408177125453840af8fb2191c1e68ca70fb200e418b849910ba034458140578afa25f201cc039015e000201cc03900ad010e46689d880730c5c05d80390002185c0218143072a25bc07688050b06090c46a8c0281db203448f8ae68087218c021880481c30e641cf84aa812f0e6448c8c33063219041be811117060da40168097172502ee05d805780ae0002069c8fb118502ee1a080f105ce00e400085fb0bea17e430b80bb10920e7c4f9885f0352121c46787330e6a1cec393875b0eea2a0c20e87f1072a25bc1ad809f02d626da05dc31705ce09441be8111170607a404f80bb13e60d241cc80d30a5a247407640d385ce1ebc42f81a9090e233c4db873701ce1bd44e783508177190416289f3073221c40d48487136e039c53381df06a100e60008039015f007c41540398002186441d83cd007202bc0b68804815f000430b88628073000418b85f501e200e4424839f01761fc443280af00fa206201cc0e100720dec290896f01a62194006807d0112206201cc0f1000217d407080bb0ff601f43f3837900710386070831707320d3c1a680ff048e043c1bd8abd12dd043e07880010bea1fc405dc0bb10c9038607880010c2e17d43d680bb01c103c6000801f1056000430c883b0fb206943ec80010c32185c00f85f5079a03c441a88251066064407e849305ce2ca40878613162e2e64311882f08f9043e4df8b03073227d43f489ab118903c6000861910761f640008617079a047c3ec80010c2e0b9c0788183021d06960ec80fd0926287c5ac840a8323007c3ff8bab1065047e08f81c9194d047e4068123194d043e1e6810f062e047c0c880c909262c0a0cac8f903c21a12087c317137e26c424982c90c460f1c342840b021d060e18c83c1030606463fc80fd09262d220c1c2e710c6047e2fa811f07aa1cd445188c510c9047e0c680fd09262ca408f802110fd05b6280816c82e30874540407985be01e20b4c5f90ba100ae00f802a82cb0c84638415b8af21e920a8c3af0c71053630b84368277122c0f240e58af2039209bc4930ab904d629885c8824f007c3b14119803e1d4a087c4910f25042e1c4891e81e7190456b40e3885e100a05ec60308c9029e185832e811f26342928bb880fb0b844d58c3c80b3087402c40358baa30e4173807e801f0e8c315898d0f7e222a000c0350002))) (q (ReplayFast.packedGroup 6 0x4c5b68bbf0a5a102a012c805000a0004007807100722124012882b10c2217c0fe804a804b0044245844b12be217c3f8832d1586218c3998025107618640784025891621842258317006a189448185670c2a195c5b080bf07d625140128818807301f4008848b00ae00e203ec1050022122c2258b6d00fa03b4104407d88960c641be8a77067a2efc4a08477081501c64f9800e8093183431e863f0091018e0fe8990809706a44884039905621843f881fd01ed00060078005020a0e7c424803900021614025807d1686112c0098bbf081614b423b821918f22382000c005001e0e7c4248039020a012c000848b002627cc00dcb9f1799004e225848b0c820c7c470852d0816006c26e80c48003000400f8070800300041e68807105a004c33e808b0b8e1fcc40d819b0152163201cc6410072012c03e848b0896018c09d407d879a01c400f89f3002500e602588051056218400f81fd00022174245803900af112c32084eb0d26015a031c67d04d1015e1c180630cce2d842218537019d012e070809680731fc41738c88802f16f42d48754801f21940078017007101161cf883f1012207401f87330869010e22586aa80730f345cc401b88960c7c205842d11e22c9c0808095094619141fe845a802f122c008400f8072004424a8ba9002e004424a8039000a006c4248b9f001d00ae0cd80a91525003e183839f003e18ac0078143005620345358a650e661cd40f681fb0e4e239c441835b144622bc0b7849d01420f12015c3070c562aa43e487c308960bba00dc011092a00e400b801b173e010c022802b10850116315819f01e9010e00884950072001400b801b173e01f42058505074620044218057008a012c409401b892a2e7c205831f000a125400d80c7001f010c406800f0ff1010e315819f131a010c3f2401b80fa102c18f84950a0a001400d80c789be0334062c44b09fe14bc244407d90c601662be880480370e642058341008a20343fc82e70152236400d873512f2220c51e4045874a007c22a862b0baa011439987350f0e239c44188a31542261c397862d0b62126c3a784d10dde02a419786050612158451e8236808b0e9c31580450fca066c05483d9164e13dc55087c3114625dc31784cf171501162ea862b05ce2b6458985b10b4203e45c887bd0f921cbc24d8aa0802f004424a80391752004424a8039000a01144248059002e1ffc5cf87a91065005e1cf84950c56005c400807d101a1604296803f0e66264c07482e10fca03143fe407d873e263452c87c905c21cf43fe80e9043a28343f24017802e01f2062c21d141900fe30c803e802f0b9c00b883a80fb125420587a910860b9c4c98733113625ec07388f080b301140088495105621241cf862b007200143128b9f0aee0164406811f131a2c143e487e50e7a03a202cc039173e26944244045802200e40028045092a01643ff8825173e037a02cc49500b2160429680c500fa1ff440082e102c501f624a85810a5a0314173807d1026005e30c8016818b0c6410e83010aaa11a423580cd0c2901f6063807c80b318ac28c80c5101a20042ea83a30ce61f2439e899307a60b840cd80590ff90316315805710c624240cf881307320de418080d9018a0034381813517f9015e17385b300ae0422022c0110072001409087ff092a0c7c3158105168a2e7c2058833033e015c1cc8811008a0d3a090c4950c4a2e7c0518577023e028c43180571031047e406897d0ff9043e00f801281f31cf438c8ad912f22e6c63780a10d6d01fe1138c0e807300e4432406380c611ba025c399073e012c424403990c2004401c80af09162014601807f10c502ee4c38cb50fad012e02580ba81ef066c054851d07a500e601c886481e3239c44d8637145225ea01cc03910c102ee04480ba817f0ff460f40bb89be23f4031c3fd0186003201cc011000a0f3405d806309162e6408280390816122c2258c030ffe20043c78bbb01ee2dca031c0bb002200141e6807f059e112c245862b079a02fc28087ff01e20e640318bbb165603de0cd87e480c70c5c24587fd02e20364062800d00c614d41238a7706f20592078c9030916189418b844b11c60d3407f824705fe0034593851707f902fe225848b101a102c419862511e22c9c18b89030aee03fc27b82170a2e16ac06c8b61130e00341f587b10f6e08f4473877f073214fc2fb8a22817720ac0088005079a122c22582cf17761fc42d5824d11b100e62458102806b122c2258c5c806316e45f9401180722172007c62b003e298c3de87c9130e19343178673084a162c262874e801300c400640058fb2124c0048ba9001202fc00287d9006a003c1e68011003e00cc05d80110926007c1e6803301e2078443c40f1803e0f34019802b03c2210a007c011003e0f3401981e1001d00d600287d9017e0024008801f079a00cc05d87d9017e03c4407803512122112078c0050fb202fc0048011092603c401a80f481e31f6405f8035121220ea06dc46d0a921852066c60d0c861914024c3f708d900d62ac800e80230f3407880330022078441940178c560e8c4c987330e6e239c37a86730b9e0a7c2ce85e101f100463ff855912122094007c40b0919002605f83cd000a1f6424980db003e00cc004800f14e221da007c009000a1f6405f80db003e0f340198493001e) (q (ReplayFast.packedGroup 6 0xc740fb407584d2198202ac8e70e4e18ac2d781f905be15fc57e8b0f124a07142d381ef023e151c58986050c0601d4558801501d22e2402a8121025612ec33784a082770c641f183e505f6258c0bc864306ce266448f813a825704ac09788888317173420a8284808f0e1420f8046830b06cc0e1806e82f70e2c3d941258c6222ca088c00110a503fe1b9816f07c6070c49740e182f61ab2068c0d10412049430f8a0a813b0e1c290408f862e1852036c7490ed100ce1c4833e80371be41f94007800e00262c2824e800f00044288033000e083c10e8221022218fc31e860d0c1e19fc48b8389033219a40208417071200341308095090609f40c5806d02fe08ba003c08f10ba0934402800702222704047860b00121544215801a801320ac0038111138200cc10f820d03d206fc004800b8cfe03ea004c0410c822124183863f0c7a183430780b106621c3c44d8b57001a20ec20b8269039e03fc62c809d030a09f2003c82b0c7a18fc0198417000e044430581d10012154412681bf0aee023c07086411092044401981e90c1e318c40280fb060e02c4198870f0e2e1c5444d87270da61a6c40c87f10202089c115800a83a320140e8881881730c8c05c41d18066077c0e8808f01c2190442483070c7a18fc20b811103d2183c1268c630fe202dc199870f0e2e1c5444d87270da61a6c4e287d900170664311862116ae12142bb883b05be2b341a6876507320482003c0070016088a130c2550511074e0e183bc806718fc31e8b37011e00cc07081d30c7e18f430585570cd210ac20b40e18cfe03820e9c08f10ba182c32e85530aee074c32c82a10c82212401983070002183c4288805071e0e343f88819016e27140fa82df0fb20ccc387871514621c9c34d8227046209843b2883b0076271c01242a18c7e18f430582a0806718fc31e860b00660a8620b8585137500ce019882b0c1e246c3208849000218fc31e8417100620e42e28aed03a500ce4158a77006619640cc429f871229da019c617011e18fc31e860b14ee2bd432e8389072a073c2ab8033082e0fec06e406d80da0bf2047c63f0c7a0fdc599808e853315fc578429588962b92148c3230c450a261348668850f19fc0cc404b8b56012a06fc63701bd03a631b80e88487185c121410f8afa043a081c6190205059630c8164838f14140e342858a0a13c213ec5050a0509c628284f28387070c42f41b38366217a136c4d310bd07060e0885e84d3138442f426589ca217a12fc49910bd096e341885e84b3125442f41bd837a217a12bc67d10bd0956340885e849f2784126c00110a1006600c8c12823b0dcc08e4249940e0922125cad104be00ec34b42498d320cca123c91501a2125c19c833f0c260c6c0048470848718ac2be85b305be1754304423d8926075203dc2df00f508e633f89c482d719041bb816b076a267c1f282f317fd00960128120845f0f8432f83e682330ebc2ec8a21023103ae15c897b047203ac55d4219925e0daa080c2df020105ee1da8c1902470f9415f817b132d04760b7812303621c32044c00b050a022408e419b833606fc2aa4013906e004c3f5421789f62acc288420781522d02062c37d018907de37b847e835306a42cb85dc808b156402241f3987e218a0f6c9e310c507965948862826f04dc43141e3884e218a0f0c8f310c5076e2b9886283b32d4c43141d5973e218a0e9ca7f10c5073e2ac8898839b091c43141cb8486218a0e4c5590b0d06fe2c088628373156412741ad8aea218a0d4c57110c506962b38862834715a4431419f8a66218a0cdc52d10c5066647c8862832b02b459241918c6224b20c1c43f05d217ca025c7bb0f06012a0c0c75f140105ce1c686a282e31a5c38d8057153d05be1f483e505f224ba0b6c64106ee19fc332416b86ee30620b3c5b313d1059631b89008223171448540938256024a069c33f066e1844069400586322e0c08883b9133600143a34163833205220a7c937067d050618c89de827f13044f7413b85320af414441358efa228c4da40a78142029a093c4c7027d048e1f483e3037e24ba090c63706b6260c094812b14b9008601089da822f045c04a8b18823f16ec14b84230a8d043e2eb822f0ac90426174825e820718dc56d410183ea096a07cc4cd0c921eec055875f08cd03de182826481eb05f40a040f186f61fba076c2e905ae1c6a074c3ad06b605bc33a40e786ee283a070c67d021d037e1d58359056a19ca067c57711a503363188b08818f0ccc3bf8605065100ce0ec8032818b1904332409787d6023e2458b60811b1e1c4738c0f13d626345508227080e0e6427b8c6081170c14515407d82e6049a038c48b11a62ea4165810280af08145f2404b8c9217f419440499032172c04640458816120a021c4bd0a1d00fe1828307106d00e62238460806b13040a3401982ce0062015c54508c900961898a56800b190c002401b8802154a009c089102500465ba80a91481003e2bc808e8003003c000816b002100162ca836e80030094000800f000a0414008848b006a00e400d8013109220ac42f830700562da43f8809f12d1006e245801a8073122c33e8b4309ba2d84024854a806b00940078011000a000408289f3006a212431b8039177e102c2c0852d128e01145678733007e20ea01cc48b0622010a01ac9f30896) (ReplayFast.packedGroup 6 0x121c04f831d012a026418881c9100a0214034816102fe05f4495848307c620ec0d282d10c320c341d481b9120a054431f84f9050a106404785d30b3e1822047c4870e36209c0268b11027d0216023853900060934310809d063a0c440e4814f01320a4405f82dd03ba00bc0c58105066605cc18181c707c601ac0428a3705e609ac32d81a3011d02761488003049a18842bb8047017e217424382dd029e027c43281970c5616ac2db8bf715d22bc42fc84470ee21e5c3e183ed1076085c4aa8aaf151e0b6c168828c808f21841488105017e000c12686230c42217416e814f043a0c2c0a980a303320c54309831d10ca212408b8631008a13dc5ec8aa0805f027455e40038002214405f885d005e20ec33f80bf05ba077407a80c1008e053c1488317062a0cac185821b01ba003404a86ad09b6000a06ec48710c216ac402862b053103063ec8047849a0b740ee8046805f093401782dd03ba011c3ec402f8182037410d82eb109200bc148820b090e053c04f819b097e18c42d5811f15d22fdc2fc844707da1dc43e183a912aa085c558825283370004530411f8c6216ac2db402f8682030406e88610002086c17f814f005e086c0cd81050c22155430e8041023d082e05f885c818302fc42e800110a2030418e830b10c1030600080c114c105a633f8864818314e414884870002053c060831d013e12fc2d58bf710a21fc43b887c305c206744aa8bc109ae07a410884fb09f218ac4028aaf0c921ebc3c08a9e81bb04140a780bf01ba0b940ee8abe829f093416e8339067e086c46f40d987e205a205fc0bf05aa0afc0a780d904360cfa05fc33504160b0412680f5017d0bae18c82eb066d0cd619a824d01ea0b8430980bf891602fa19ac00106360bfe42882e185ba0cda160c21b04161f020c3c2c705820a8a010c18705fe0082148c2e1052105ce31e817286670bf44ca832f85de0bec42742e184b6093201dc03b14d1045e08b8afe85770b8440c428d8576206207ac0f51031067e146819e817b02f440c4047808e2062043c087103105ee0bd8818823b047440c40898112206217bc2f7103107760ee8818800b0a34002417382e620620b7c16f10310cb628488188657254c40c40a381462062190cc9f10310c7e3818818827b0a3409e431596de2062189ca1b10310c465b28818861f2a6440c430b93da2062184c7a710310c0e38688188603289c40c42ff935a206217ec9c11031016e02d881885e30bc440c42fb8b86206214dc29b10310be614685cc80bb017440c42f585ea2062112c28d04490bce4568818854f0a9c40c405f80be2062177c5cb10310a96152881885d70de440c421384262062105c20b1031086e10d88188423084440c42e787162062172c39110310b761c28818807700ec16e415382a62062170c00710b109061208c0e85070a0c40c407d82ea01f2151c2a310310b6e319875085b302ac5668461084212e438d418b921a062c079816d0436172c14d874d050900ce1c4810b11d6250459d803285ab0e4c40c42cf85be2d32165c5af13d10b261de83e2858b0c343d1425784ae0a4210ec21d10310afe4a28818857b15f42ea843b0f0e239c137810f0ce217f43198adf0abd043e2be85d5087e10ec27d88c10a56064c3c4810e81db168407688ec81e321240788c8285770e641d483e306e6212215bc5b3160d0a76458888484e31c64553419790ba12fc4324153800e244a0a7c8eb001903d61c281dd01ea096c0a988eb18d623ac0a74153870a0774138809d0de2003207ac0f512060a741c281dd013a054c0cb40f592060e141f283e902de03d414ec271052103d6386838503ba027455f80f5053a0cfa010c25f0041092e18683a91305090e25f8648836318641d88ac917962ed20bcc373103104261a1810902f227f20c4c06903620624010423f8b3a16bc3888818841f17542be82310c3616cc16f82430bda0ebc1d887950f42226c375823f0495061e1f283e9146e061c160806e806316ac31883cd04a215e401886d50f621ee447386c10baa185c3398ab1075a07b2040c25b041d00c62bc85250b5618c42ea81fb006225fc0ff8b0b056e0ea41d681f1010208de5f58236856b17540f642a18b3a16bc3318289871a20620b4c52507da05a20b5c67f02d509be27c8b5484cf0aec222425985c626220f3c5d508121d2c394825912e617b4040843b03ce1aea12cc5a30b6a1e245aa874e849f01dc127419f8c16067c3318c870b9908be28385ea8457095433441ed8bda07b42f5412382460f8a0f6c08105d901fe0f6807f069906562d58194814f029c376830917b9089e24581128447062413e419597ea15fc3be83290a8e07bc5f886050329087e00383890a9a0a7a107c2590c45062e0b680f30862062a106c25b138901565e987b10f7a1edc373877f00a9013e028804f04130c3401241ff980e2f4a0fdcc5b032107de09781290e3507ce18b81f283bf00bc58b40f183be0dc407841df8fda211a090c5b9024107460e588d083730c743fa40ff83f602b44ad40bd84b603fa05ac0b507e202f44c2408786e605bc32082f502d6286c4978085010e0a8c133826f133a0d840dc81a30c29073e24384bf016227e4300894f1401060624384bf016207f42d5804b030227e20bcc1ff0ecd048610080ba821300ec084411f8c26)))) (q (q (ReplayFast.packedGroup 6 0x2a742a080bd023214f42fe8c1481cb21844158201003e16bc07285d5182206d421f843b0ef60b4c3c388e713d609bc20487450e961c2c35d863309f62a820a6c26b0019051631b82c482370fa41f1814f125d04360b78860816b0efc086409b8b5615fc0fe87a10f2e1c6409a84c3008d00a605584870afe1d843c280b5113e010c2948328804705040a680c90672320c19f831b044a008c014811b01fa055c253809a821b05540c340e78cc6321c2c982f881af039c64382f88127321c20b40178b720c3431880ab099a005c328875d0f621ef43dd872701261b941ac835b15e609dc13d8273112a035c359814507da1a242338203021a1a4204ec1fd0afe16ac04e41898b5602bc442880704e21ef20b1c2570fc5035605f81888187030c06a800c823f025408f40878512021c14d82130e9903160ae8162800b1904062800501cd062e18781d302fd06261878155029e0c0c1644187829e01ba0bfc3e307ca0bc40c2411781d2105a030c2a7054a00a4030405b822e016c02e892f063e00341938139043105ee09c800c82df0ea410483ef01ad05b6443877f1491058e0a48668820705b442840f183fa223c5f140cb8baa1ec43dc878711ce1b0411a8aa101962632041c191024e020c07840538baa040c3e487c70e4a1afc029897a82c3088c23f415f875207ea0a1c143038d01860a1806082af055c3f8415982b21fc20aec2650fe105560d787f080b7016c3f8415382aa1fc202ec05d0fe1035606a87f0829f06ec3f8414d836e1fc20a5c4eb0fe105261c787f082830e1c3f840c381861fc2064c0c90fe1017e02f87f0827f13b43f8413b82961fc209cc1390fe1011e0c08046826f185c15e400586ee0012066c3070199037e26080de826715fc165412f8afe0b3a088c487027d0196032811081130c94044412386e204ea08fc17902dd04761b88140822f0a2449141158002308a03ac417009201d2087c5ed0b662192082c3171296048c1a740df815606740a440a9815210ca017c0df005e0d6a012c30d009e058c01240fd82be1fc207ac2b90f3a2e3a076c29d115d03a626c87f081c30d6434a835a81af0d641ad827303ed030617b821305450236109832c8107035c3f840178c621cac3db835906b61944139812f0252005a010c001004229544e24031856217b2010c08301820004046882b003e0084432862b0b56090c3d887b70f721e1c473877f0d8200c429285790baa317c4c78aa1131a25cc2f684fb01bb099c21f82ec8063124c089802101062194060808d1056273424985ab0c56090c3de8719097e00042bb81e310a207f404e87f1036e0924082809f1459008643280dd04be0304041808d1056093412d8627023a2124010803100ed008612d811d10920c1c04185ab110a1ec4393801f11ce03a455887b90d82097c31381c1018203843f8817b05ce0082070c5770b56000404e81fd056a078a06ec08301ba0304046882b04be000442885af04022f4c3de8719184e096c313857700ee078c04e810500aa1fc4424837501c2234206ec001041a216a046c00110a20234106408f851e13ec2f3408d800616bc432862b04861ee436087b70efe1ec44738493000221443128577011a078c1a582df02ce169c0f782cf038a015421f843b0bb221240c988550782288c41d87f107622b244e98689025a2ad2046c8e70f0e185c292808d13d6263413381e71075020e249808300020834428408381ba191c04780830c45023e047823d10c1023e06080dd097e185c02086250aee175443089a7100a023c07e883b04621cbc3d887b90f0e239c0a686c104de13ec08785eb15d616c407640dd90ca08e412640c181ba03040008a6111410376060800118462712068c2f505120fa2060c49301820932065c17503d9030610689c510ba032c06081370c8e020c06e853901a220ac31580f50b5619243de8719020b201445a883a81a3112c06840cb8c8e020c065886081a3091c1ef80d08197037431581d500822c9c27b8189154209f43e184a51146032c5ba87f081eb12bc06584c70fe1032e065896681bb078406089a710c103062ea86170c5616ac2928579018214fc3bd877f11ce1edc3cc8671045e1922060c5790a4a16ac2ea86170c560fac06086490f621ee43dd8b7f0f0e239c3608775042e157c338898d04de17ac47f84090a161ca45f640c1895e131c23a80cb0fe102fe17387f0817b069c5ef811481470c1c31882b6813b133405b824881330b7c0fa815c812b06f43f8406380c62122047c47f090211440c4827c810b0bd405e406984b62cf2023c1fd032901160fc85b9026900be09986d90d65005e35d8016804f20ac001c0c1052202fc001885d090e093416e81dd029e027c02385390c4215dc04e802f0fe2062c26088490c6e009c0ce83e5061e0fa41cc883b05a20bd41818619061a20140b0890509f20544042859f0b5a023a013c0470a720a4405f824d013a0b740a781dd005e062c4248637000621743f884c102e618842bb81050c46121c0c680690552045c006883b0436009c30c830d07520b84482860f0c2613dc27d84f9054201140f18151010a0b441f182a3030e0a2a042c4870c12274c2e988270f3e1dd409f4069831a011c29c8291017e093404e82dd029e0774017818b109218dc001885d0fe2130419986210aee) (q (ReplayFast.packedGroup 6 0x1992016c2f507d100ae0008851000a21840158179005a00e40018085105600c404e8800807300b431580050006022c415403184b6062a016c00500022144015825b10ca040c32080f304da0bec03a402b90c221240158031005a02744154031909200ac430800502c6009c0fe8063060e1c3c38b87150e4e1b4c34f875f111a00e443287af01e215040f783ed0c06149c018803b0002214412a800505120c3c41d403b90c20fc41f680ab0c6e00044288005031a061415680e1075a0b6422c812b028d00e6002800110a21674432828904aa08ac130826d02e6105a015c86100561334016882b016e16ac092402d800a000a015c8610002214400281630156009c553870f0e2e1c5444d87270ebe223401e8865007612bc01680f504960acc0eb8043007203ac10283f10055010e43085ad0b3e00c2016c25505120c3c016880080630c1c31b8005075203d412582b3006100ee00280010076214201ec005000221440d9818503860c0c4328289007a09b4134804300920182021c00110a209540028289058e05fa01ec00110a20014432803b851208ac17d82ef04aa243a01cc3a900d9009602f802480672184444868905b62a3c1748ac88063075c070402f8c1a1134044402d84aa0342012cbfd00b5008e59a81df16c10076252801b82c211ea00cc00500060084007882b10ba007c43085ab0c561f64121848701621ec43de87b70f72073c57485b711ce1a843bf86c10a760fb42238449003202f45c48171006219ca007c805003a0084432800f10b9005e09f8116801f000442880050cfe0c4c068817d0732000c415800f0586050c00b84c10cfe20ac0b58623109212144ee8a450f85005e002867f01a201ac189817d079603cc08180870091003e002867f01a20c4c1cc828910c215e429282f50236053c424894d13ba1f0c3be832102a6017c4858664800b00044288413003600044288017001e2184002807904a220ec02a8849133223441b88c83005a0734112401b800a2184007857f024220aa00bc0050c562184323800f0afe0b7c0fc80010b5e0484415801708aa008404187b10f7a1edc3dc88e70dd61dfc360824502ce096408787d90876176460a8ac50035005e000885110c2003c2bf8005024220ac315864705be07e412885af10ba065c02a82430096011442487b10f6e1d7c3cb87c306e2320c3bf8259021e027c580834b03de17643018c1515de14f434487d9156a04b4011400580022144209801700022144002800f05be21840fc82510b5e056c4328a6110760e24499829f1696067c082802d00a208940e681e508f206b200bc001080a003c16f8861105606d4002857f03f20004530885d0c4612144e287d9016204044d04005800210140008851002e20ac007885d10ca29841c48933090a124c3ec8025109219040798319000a1a2c06b40258c3221842bf82df0b5e18dc18683a902a218242e980250266096421d819302ca1f243e18725139229a2012c8610afe07e43ca87a10f2e226c37589c90075005e00b8455060a003c430857f0b5e219401e814b012e03c200bc00f10c215fc0008a6110ba046407d400f800221444308025100a003c315801704b6076429285790c2e04bc3c388e7181e2634550839904ce05d40918849188a25fc0af81f105c608da00bc00f004a2014000801701061ec43c388e7005e18ac430883b062e01fc1cc898d044d00be00b8021009e201200bc00f0c56191c01288050002214443085af10ba065c12187b10f0e239c00b883b062e01fc1cc83bb131a044c03b81f30396076c23c81a8802f21842d7800f0c56090c3dd87750f6e1d743d888e7004a201400088510c32023c0898485042e124c3ec8955113e005c424899906e2320c0f4809f0122280c021803907e22e24557802f0c061642017c27504f2224a00bc8610b5e18ac12187bb0eea255430c87b111ce1c9c4ac830d002e0ea4017400f8002214401288050066003a027c34100e100ce0198864801f0094402800110a22194530800f0712042c310883b14ee0854131814c801f0094402800110a22194530885d03b2003c42480050245009643080250c5620ac1008c4501ee20ac0008851100a20ec0e880a3109100de000808110a10096012825710c900960008a61100a03940ec401d849e2192007c3a9001d005e05584cd0c56218436a87bd0dca1ec439387b70752009400b804f04060fc401b801c80a3039c166863d0bb900f6430857f05be07e42d784f5060a00f40b680f10e2a02cc05287070d3602640f58bf0807b21842d781f905be0364383829700a20a4c13f80990e5615fc27a8305146219b4078870f0e2a08b4114889b0d3622344ea85a7021a0a0437e87010df61a9c3468067081e2b2401e80ef0262063c03e817681b3221c063406d90c214942ea830d0c6e1864393878711ce05141ad89eb0cf6111c094840900da13f2007c8610af2149418686370c3216bc4ee8241001e1f0c3e382330d7a1afc06c412f90c216bc5e7402f89f200ba07bc86101ee20aa047c6190f721b043db877f0f62239c3c3862b10c216bc2ea85250af2305c55082350bda17ac137808e823302c42438861040216bc4ad870f0e2e1c5444d88e70da61d7c44686c10231040610085af0e2e1c543af869b111a1b0454e810103de04bc29e823a8233) (ReplayFast.packedGroup 5 0x5c2e9802518a21f0c4518805110a004c4244025805621842d5862b0a0e2c2a00bc031001600ac25984c30e9e21840028003105600940508057002d0096002800310c216ac41580ed109207444024017805600640678005000621842d580bb1055004e05f83b5016a0c22005c03110c200b40058013108a203c00b80251092122c2258052804b001417a80bf004a046c18080c3004e05540a783dd00de0a0c046817b06cd009e00282f5017e0c041f08157077204e41b180c10019005e113880e802721840028031005a002c001882b002e20042d58227002620dc4428c2703fe25fc3de8205055e1c640534013800a0bd405f83570236004c061802702aa053c1ee806f05060d9c09d8139011a0032013c8610b5618ac00280bf005e0f842578399175a192200bc00b079a005c43085790b561494315800501962f4a00bc031005a148c005c865000a009c018802d006218ac0028861019a005c00980c30015005e01588610b5615fc04d818303fa18ac1828151002e12cc261802913f600ce04f800a805318ac014402f800a056407e813900ba038c006802f08e500b6000802b000a218441e886d003218643158003105616ac0fe857f060a026c0a88183002e12cc2618029008e03fc4fd8bf50e3a1bcc3e1803314b606c4114810704b900a601588610e1e1c54473888d182a2a7c38540178c560c140a888610afe07f42d586190072192409a80a1015a1edc38e86f30efe296c0d881ef0211003e3238001000a04540328173002d002e245844b17b611c425783eb089d0006430802b08aa00b40078005000620ac0fe857f007e130405b800b090e156c1e183f10e3a1b343b887c3009a081c1ce8029000200ea014c01f156229a4155836c8003115400088510cfe2184015800b090e00b4007857f000a000c415855b07da00fc0ce81fd098202dc1e18771096a1b340268207073a2e2408887c30f2e007c424823f005217b438c82d716ce27ec1d9403f80561154016800f10c215fc0028003105607f400f800b090e02c42ad83ed007600fc18383310e1e1c5c38a88e70da61d7c4468ab1151a013454e8a9f0e3500fe00088510cfe001405f88490af603cc0748048807700b4432400b80022144005803a807b03a4049403b805a00de01087e2805b00ac0028861005a000c4158181006300843ec402d88aa0064015c02b006e2172015c0210002214412d80050056047c00280370002214401580bf012a096c01680d5000620ac0188861109200fc0d58005000620ac43081890f9900e631588610b5619243de87b70e32031a018c00500022144015886504b602fc0ae80c5065e))) (q (ReplayFast.packedGroup 4 0x640158625090a0c8c004801f10ba2194002c003024e16cc3d887bd0f76239c37287750fb213040d0862b015606744fb80f901be22f426b80350bf2005400284fb0e821b5c34e8ab100e500ce0a08a77002200ea00fc033049a006400481410022007c01dc0370073002c0064037863a29e419c4033849a00ae010803304b600aa019c03310ca20ac46487d880672174004c01911a500060048000806301a4000402f823a0002016c2bb000100ae05c80008053087c000402787b60002003c007000100961438000803f034c0004019837e000200bc0db0001004e3c8800080232474000400f967a0002005c221000100161fa85390003000442e8005049a003c0678861000a000c415801303fa002c0158011006e16ac31584c700660922008c861000a000c415801303fa002c015801110c9004e291802b0082122c225801d0036104414a400f8cfe0a2440a8173082e093400282ef09ce0bf2005c24d0016003c00280bf0026012433f88148027002c002800f02960bf2005c86510c20014001882b015e00ac3158861079a001400c80031056007c2d5800b0c921ec43dc87bb0f0e239c36087750a4614942bc85d516fe26344b985ed042e0372005c00b0baa21842bc862b004a2dea005c861001616ac002802b0032000c415801f019e) (q (ReplayFast.packedGroup 3 0x403d8002802b00540188804802b0024000883b002a18a4001401580320004402802f109200543e188a314290066000814100321f640648915002200e419f4019801200644028001041e000a00cc00102822f4448f803715ed000601084130012006c41583cd0fb2217400e88c910ca29840008059100a007c054870f00321c5200ec01b0fb220ac00e885c803f05240038665004e00f200ec0251192219200dc0090082007c00bcb270896122c469801b003a12a40118016803f0024020801e804b19fc016401f8896122c00e8b6b08dd006636080090baa04dc16f85f0802b3084004c24d004a093400c86250926) (ReplayFast.packedGroup 2 0x24d082600840008003000a001c310802910c9001e0b480058012000c0208017000e000442e8005090e1f62003c0010066000e41d8003001e002400083cd10ca298400383890026009c6438aed0022105c424813d001a002c4cc400f800620141e68a61001d000e00480150afa))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h36 h43 h56 h58 h60 h63 h64 h92 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u107 := (R (R (R Z4106 u36 36) u43 43) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,Z882,(R (R Z1760 u97 97) u100 100),(R u57 Z2925 57)⟩,⟨(R u7 Z344 7),(R Z1049 u5 5),(R (R u107 Z2221 107) u123 123),Z3306⟩,⟨(R u107 Z538 107),(R Z1233 u120 120),(R u107 Z2415 107),Z3524⟩,⟨(R u71 Z742 71),Z1535,(R u124 Z2675 124),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,(R u37 Z1910 37),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨Z443,Z1121,Z2299,Z3339⟩,⟨(R Z596 u92 92),(R u121 Z1276 121),Z2485,Z3577⟩,⟨Z773,Z1558,(R u56 Z2755 56),Z3832⟩⟩,⟨⟨⟨Z178,Z4044,Z178,Z178⟩,Z948,(R (R Z2033 u36 36) u39 39),(R u121 Z3138 121)⟩,⟨Z472,(R u71 Z1163 71),Z2342,Z3401⟩,⟨(R Z651 u69 69),Z1341,(R Z2563 u58 58),Z3632⟩,⟨Z803,Z1591,Z2786,Z3881⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4108 u36 36) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z996 u28 28),(R Z2140 u58 58),(R Z3205 u122 122)⟩,⟨Z490,(R u56 Z1197 56),Z2369,Z3452⟩,⟨Z705,Z1484,Z2616,Z3715⟩,⟨(R u65 Z843 65),(R Z1653 u92 92),(R u56 Z2860 56),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u71 Z368 71),(R Z1072 u69 69),(R u107 Z2250 107),Z3319⟩,⟨Z557,(R u57 Z1244 57),Z2440,Z3531⟩,⟨(R u71 Z749 71),Z1539,Z2700,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z919,(R u101 Z1934 101),Z3105⟩,⟨Z452,Z1127,(R u101 Z2316 101),Z3359⟩,⟨Z602,Z1288,(R u57 Z2497 57),Z3591⟩,⟨Z777,(R u63 Z1566 63),Z2762,Z3854⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4053 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z961,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64)⟩,⟨Z478,(R u71 Z1172 71),Z2346,Z3427⟩,⟨(R Z678 u30 30),(R Z1365 u28 28),Z2570,Z3647⟩,⟨Z807,(R Z1604 u127 127),Z2798,Z3886⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4134,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1018 u92 92),Z2152,(R Z3210 u122 122)⟩,⟨Z494,(R u56 Z1201 56),Z2373,Z3469⟩,⟨(R u7 Z714 7),Z1495,Z2624,Z3754⟩,⟨Z864,(R Z1658 u92 92),(R u56 Z2875 56),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,(R u101 Z1891 101),(R u121 Z2943 121)⟩,⟨(R u1 Z398 1),Z1088,(R u107 Z2256 107),Z3325⟩,⟨(R Z569 u28 28),(R u57 Z1251 57),(R Z2458 u64 64),Z3564⟩,⟨Z761,Z1543,Z2722,Z3803⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨Z456,(R u7 Z1137 7),Z2330,Z3382⟩,⟨Z612,(R (R Z1312 u28 28) u58 58),(R u121 Z2523 121),Z3613⟩,⟨Z790,(R u63 Z1572 63),(R u56 Z2767 56),Z3873⟩⟩,⟨⟨⟨Z264,(R (R Z4067 u36 36) u100 100),Z264,Z264⟩,Z970,(R u121 (R u107 Z2102 107) 121),(R (R Z3183 u30 30) u58 58)⟩,⟨Z482,Z1182,Z2351,Z3436⟩,⟨Z690,(R (R Z1391 u92 92) u123 123),(R Z2588 u122 122),Z3666⟩,⟨Z811,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2807 56),Z3942⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,Z1023,(R Z2167 u122 122),(R (R u63 Z3232 63) u64 64)⟩,⟨(R (R Z515 u3 3) u43 43),Z1210,Z2377,Z3503⟩,⟨(R u7 Z722 7),Z1527,(R Z2644 u123 123),Z3759⟩,⟨Z871,Z1732,(R (R u56 Z2884 56) u64 64),(R (R Z3968 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4005 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z1905,(R u63 (R u57 Z3012 57) 63)⟩,⟨(R u65 Z422 65),Z1103,(R u124 Z2268 124),Z3333⟩,⟨Z576,(R u121 Z1268 121),Z2471,Z3570⟩,⟨Z769,Z1553,(R u101 Z2745 101),Z3828⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,(R Z940 u3 3),Z2011,(R u57 Z3123 57)⟩,⟨Z460,(R u7 Z1148 7),Z2336,Z3388⟩,⟨Z631,(R (R Z1337 u92 92) u122 122),Z2541,Z3617⟩,⟨Z797,Z1582,Z2771,Z3877⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4074,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z991 u28 28),Z2128,Z3188⟩,⟨Z486,(R u56 Z1191 56),Z2365,Z3443⟩,⟨Z701,(R Z1469 u30 30),Z2594,Z3696⟩,⟨(R u1 Z827 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u63 (R u56 Z2815 56) 63),(R (R Z3948 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4160,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1030,(R u107 Z2205 107),(R (R u63 Z3236 63) u64 64)⟩,⟨Z525,Z1222,(R u63 Z2385 63),Z3515⟩,⟨(R u71 Z733 71),Z1531,(R u56 Z2648 56),Z3764⟩,⟨Z877,Z1756,(R u57 Z2921 57),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,(R (R Z1761 u97 97) u100 100),(R u57 Z2926 57)⟩,⟨Z360,Z1051,(R (R u107 Z2222 107) u123 123),(R u124 Z3309 124)⟩,⟨(R Z540 u67 67),Z1235,(R (R Z2432 u103 103) u127 127),Z3525⟩,⟨(R u71 Z745 71),Z1536,(R u124 Z2682 124),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,(R u37 Z1912 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨Z444,Z1123,(R u101 Z2304 101),Z3341⟩,⟨(R Z597 u92 92),(R u121 Z1277 121),Z2487,Z3578⟩,⟨Z774,(R u63 Z1560 63),(R u56 Z2757 56),Z3833⟩⟩,⟨⟨⟨Z179,Z4045,Z179,Z179⟩,Z952,(R (R (R Z2062 u100 100) u103 103) u120 120),(R u121 Z3149 121)⟩,⟨Z473,(R u71 Z1165 71),Z2343,Z3408⟩,⟨Z652,Z1358,(R Z2565 u58 58),Z3633⟩,⟨Z804,(R Z1601 u127 127),Z2788,Z3882⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4109 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1000,(R Z2141 u58 58),(R Z3206 u122 122)⟩,⟨Z491,(R u56 Z1198 56),Z2370,Z3456⟩,⟨(R u7 Z707 7),Z1487,Z2618,Z3733⟩,⟨(R u65 Z847 65),(R Z1654 u92 92),(R u56 Z2862 56),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z895,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z2939 121)⟩,⟨Z387,(R Z1075 u69 69),(R u124 (R u107 Z2252 107) 124),Z3321⟩,⟨Z559,(R u57 Z1245 57),Z2444,Z3534⟩,⟨(R u71 Z751 71),Z1540,(R u37 Z2703 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4022 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u101 Z1936 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z453,Z1128,(R u101 Z2317 101),Z3372⟩,⟨Z605,(R (R Z1309 u28 28) u30 30),(R u57 Z2499 57),Z3593⟩,⟨Z778,(R u63 Z1568 63),(R u56 Z2764 56),Z3861⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4056,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R Z966 u67 67),(R u121 (R u107 Z2093 107) 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z479,(R u71 Z1174 71),Z2347,Z3430⟩,⟨Z680,(R Z1366 u28 28),Z2579,Z3651⟩,⟨Z808,(R Z1605 u127 127),Z2799,Z3939⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4135,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1020 u92 92),Z2161,(R u63 Z3225 63)⟩,⟨Z496,(R u56 Z1202 56),Z2374,Z3479⟩,⟨(R u7 Z716 7),Z1496,Z2630,Z3756⟩,⟨Z865,Z1712,(R (R u56 Z2880 56) u64 64),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,(R u101 Z1892 101),(R u121 Z2944 121)⟩,⟨Z410,(R Z1098 u30 30),(R u124 (R u107 Z2259 107) 124),Z3327⟩,⟨(R Z571 u28 28),(R u57 Z1253 57),(R Z2459 u64 64),Z3566⟩,⟨Z762,Z1544,(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,Z932,(R u101 Z1940 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z457,(R u7 Z1141 7),Z2332,Z3384⟩,⟨(R Z621 u5 5),(R (R Z1313 u30 30) u58 58),(R u121 Z2525 121),Z3614⟩,⟨Z794,Z1574,(R u56 Z2768 56),Z3874⟩⟩,⟨⟨⟨Z267,Z4070,Z267,Z267⟩,Z971,(R u121 (R u107 Z2106 107) 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z483,(R u56 Z1186 56),Z2358,Z3437⟩,⟨Z691,(R (R Z1392 u92 92) u123 123),(R Z2589 u122 122),Z3668⟩,⟨(R u1 Z814 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u63 (R u56 Z2808 56) 63),Z3943⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4151,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1025,(R Z2168 u122 122),(R (R u63 Z3233 63) u64 64)⟩,⟨(R (R Z519 u3 3) u43 43),Z1213,Z2378,Z3509⟩,⟨(R u7 Z723 7),Z1528,(R Z2645 u123 123),Z3760⟩,⟨Z873,(R (R Z1734 u33 33) u36 36),(R (R u56 Z2885 56) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,(R u37 Z1906 37),(R u57 Z3014 57)⟩,⟨(R u65 Z424 65),Z1109,(R u37 Z2278 37),Z3335⟩,⟨(R Z593 u92 92),(R u121 Z1270 121),Z2477,Z3572⟩,⟨Z770,Z1554,Z2748,Z3829⟩⟩,⟨⟨⟨Z158,(R (R Z4038 u36 36) u100 100),Z158,Z158⟩,(R Z943 u3 3),(R u56 Z2025 56),(R u57 Z3124 57)⟩,⟨Z467,(R u7 Z1149 7),Z2339,Z3390⟩,⟨Z635,(R (R Z1338 u92 92) u122 122),Z2557,Z3618⟩,⟨Z798,Z1584,Z2772,Z3878⟩⟩,⟨⟨⟨Z287,Z4077,Z287,Z287⟩,(R Z992 u28 28),Z2132,Z3192⟩,⟨Z487,Z1193,Z2366,Z3445⟩,⟨Z702,(R Z1470 u30 30),Z2607,Z3708⟩,⟨(R u1 Z830 1),Z1641,(R (R (R Z2853 u103 103) u120 120) u127 127),Z3951⟩⟩,⟨⟨(R u7 Z341 7),Z1032,(R (R u107 Z2217 107) u123 123),(R u63 Z3237 63)⟩,⟨(R u107 Z526 107),Z1225,(R u63 Z2392 63),Z3519⟩,⟨(R u71 Z736 71),Z1532,Z2651,Z3775⟩,⟨Z878,Z1757,(R u57 Z2922 57),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z3987 u36 36) u100 100),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z884,(R (R Z1762 u97 97) u100 100),(R u57 Z2927 57)⟩,⟨(R u71 Z362 71),Z1054,Z2223,(R (R Z3314 u120 120) u127 127)⟩,⟨Z546,(R u57 Z1239 57),Z2435,Z3528⟩,⟨(R u71 Z746 71),Z1537,(R u124 Z2688 124),Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,(R u37 Z1913 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨Z446,Z1124,(R u101 Z2307 101),Z3351⟩,⟨(R Z598 u92 92),(R u121 Z1279 121),(R u57 Z2490 57),Z3579⟩,⟨Z775,(R u63 Z1562 63),Z2758,Z3835⟩⟩,⟨⟨⟨Z181,Z4048,Z181,Z181⟩,Z956,Z2064,(R u121 Z3150 121)⟩,⟨Z476,(R u71 Z1167 71),Z2344,Z3424⟩,⟨Z654,(R Z1363 u28 28),(R Z2566 u58 58),Z3644⟩,⟨Z805,(R Z1602 u127 127),Z2796,Z3883⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4112 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1006,(R Z2142 u58 58),(R Z3207 u122 122)⟩,⟨Z492,Z1199,Z2371,Z3458⟩,⟨(R u7 Z710 7),Z1489,Z2619,Z3746⟩,⟨(R u65 Z849 65),(R Z1655 u92 92),(R u56 Z2865 56),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3994,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z897,(R u37 Z1875 37),(R u121 Z2940 121)⟩,⟨(R u1 Z389 1),Z1076,(R u107 Z2253 107),Z3322⟩,⟨Z564,(R u57 Z1248 57),Z2453,Z3545⟩,⟨Z758,Z1541,(R u37 Z2710 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1937 101),(R u57 Z3110 57)⟩,⟨Z454,Z1129,Z2325,Z3373⟩,⟨Z606,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3596⟩,⟨Z780,(R u63 Z1569 63),(R u56 Z2765 56),Z3866⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,(R Z968 u67 67),(R u121 Z2096 121),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z480,(R u71 Z1175 71),Z2348,Z3433⟩,⟨Z682,(R (R Z1389 u92 92) u123 123),Z2580,Z3663⟩,⟨Z809,Z1606,(R Z2802 u120 120),Z3940⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4138,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1021 u92 92),(R Z2164 u122 122),(R u63 Z3230 63)⟩,⟨Z499,Z1203,Z2375,Z3500⟩,⟨(R u7 Z719 7),Z1497,(R Z2641 u123 123),Z3757⟩,⟨Z866,Z1729,(R (R u56 Z2881 56) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4001,(R u1 Z42 1),(R u1 Z42 1)⟩,Z904,(R u101 Z1901 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z415 65),Z1099,(R u124 Z2261 124),Z3328⟩,⟨(R Z572 u28 28),(R u57 Z1254 57),(R Z2461 u64 64),Z3568⟩,⟨Z764,Z1545,(R u101 Z2736 101),Z3826⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,Z935,(R u101 Z1941 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z458,(R u7 Z1145 7),Z2333,Z3385⟩,⟨(R Z625 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3615⟩,⟨Z795,Z1580,(R u56 Z2769 56),Z3875⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4072,(R Z269 u5 5),(R Z269 u5 5)⟩,Z974,Z2117,Z3186⟩,⟨Z484,Z1187,Z2359,Z3439⟩,⟨Z693,(R Z1393 u123 123),(R Z2591 u122 122),Z3670⟩,⟨(R u1 Z817 1),(R (R Z1630 u30 30) u64 64),(R u63 (R u56 Z2811 56) 63),Z3944⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4153,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1027,(R Z2169 u122 122),(R (R u63 Z3234 63) u64 64)⟩,⟨Z522,Z1219,Z2381,Z3510⟩,⟨(R u7 Z725 7),Z1529,(R Z2646 u123 123),Z3762⟩,⟨Z875,(R (R Z1735 u33 33) u36 36),(R u57 Z2919 57),Z3973⟩⟩⟩,⟨⟨⟨⟨Z61,Z4010,Z61,Z61⟩,Z908,(R u37 Z1907 37),(R u124 Z3095 124)⟩,⟨Z436,Z1114,(R u37 Z2291 37),Z3336⟩,⟨Z594,(R u121 Z1271 121),Z2482,Z3574⟩,⟨Z771,Z1556,Z2753,Z3830⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4041,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z945,(R u56 Z2027 56),(R u121 Z3136 121)⟩,⟨Z469,(R u71 Z1158 71),Z2340,Z3395⟩,⟨Z644,(R Z1339 u122 122),Z2560,Z3619⟩,⟨Z800,Z1585,Z2773,Z3879⟩⟩,⟨⟨⟨Z290,(R (R Z4105 u36 36) u100 100),Z290,Z290⟩,(R Z994 u28 28),Z2135,Z3193⟩,⟨Z488,Z1194,Z2367,Z3446⟩,⟨Z703,(R Z1471 u30 30),Z2612,Z3710⟩,⟨Z833,Z1642,(R (R (R Z2856 u103 103) u120 120) u127 127),Z3953⟩⟩,⟨⟨(R u7 Z342 7),(R Z1044 u5 5),(R (R u107 Z2219 107) u123 123),(R u124 Z3302 124)⟩,⟨(R u107 Z529 107),(R Z1231 u120 120),(R (R Z2404 u39 39) u43 43),Z3521⟩,⟨(R u71 Z739 71),Z1533,(R u56 Z2654 56),Z3776⟩,⟨Z879,Z1758,(R u57 Z2923 57),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,Z1765,(R u57 Z2928 57)⟩,⟨(R u71 Z365 71),Z1058,Z2236,Z3317⟩,⟨Z548,(R u57 Z1242 57),Z2437,Z3530⟩,⟨(R u71 Z748 71),Z1538,(R (R Z2696 u100 100) u120 120),Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,(R u101 Z1932 101),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨Z450,Z1126,(R u101 Z2311 101),Z3353⟩,⟨Z599,(R u121 Z1280 121),(R u57 Z2493 57),Z3589⟩,⟨Z776,(R u63 Z1563 63),Z2760,Z3841⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,Z958,(R u57 Z2070 57),Z3158⟩,⟨Z477,(R u71 Z1169 71),Z2345,Z3425⟩,⟨(R Z675 u30 30),(R Z1364 u28 28),(R Z2567 u58 58),Z3645⟩,⟨Z806,(R Z1603 u127 127),Z2797,Z3884⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4133,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1017 u92 92),(R Z2143 u58 58),(R Z3209 u122 122)⟩,⟨Z493,(R u56 Z1200 56),Z2372,Z3463⟩,⟨(R u7 Z713 7),Z1494,Z2623,Z3752⟩,⟨Z859,(R Z1657 u92 92),(R u56 Z2869 56),Z3961⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2941 121)⟩,⟨(R u1 Z395 1),Z1077,(R u124 (R u107 Z2255 107) 124),Z3324⟩,⟨(R Z567 u28 28),(R u57 Z1250 57),(R Z2456 u64 64),Z3563⟩,⟨Z759,Z1542,(R u37 Z2716 37),Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨Z455,(R u7 Z1135 7),Z2329,Z3375⟩,⟨Z609,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2519 121),Z3610⟩,⟨Z787,(R u63 Z1571 63),(R u56 Z2766 56),Z3868⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,(R Z969 u67 67),(R u121 Z2100 121),(R (R Z3182 u30 30) u64 64)⟩,⟨Z481,Z1177,Z2349,Z3434⟩,⟨Z685,(R (R Z1390 u92 92) u123 123),Z2583,Z3665⟩,⟨Z810,(R (R Z1627 u28 28) u30 30),Z2806,Z3941⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4147,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1022 u92 92),(R Z2166 u122 122),(R u63 Z3231 63)⟩,⟨Z505,Z1209,Z2376,Z3501⟩,⟨(R u7 Z720 7),Z1498,(R Z2642 u123 123),Z3758⟩,⟨Z868,Z1731,(R (R u56 Z2883 56) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,Z905,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u65 Z418 65),(R Z1102 u30 30),(R u124 Z2265 124),Z3332⟩,⟨Z573,(R u121 Z1265 121),Z2464,Z3569⟩,⟨Z768,Z1546,(R u101 Z2738 101),Z3827⟩⟩,⟨⟨⟨Z152,Z4034,Z152,Z152⟩,(R Z938 u3 3),Z1957,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z459,(R u7 Z1146 7),Z2335,Z3386⟩,⟨Z628,(R (R Z1336 u92 92) u122 122),(R u121 Z2532 121),Z3616⟩,⟨Z796,Z1581,Z2770,Z3876⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4073,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,Z2124,Z3187⟩,⟨Z485,(R u56 Z1189 56),Z2361,Z3441⟩,⟨Z699,Z1447,(R Z2592 u122 122),Z3689⟩,⟨(R u1 Z823 1),(R (R Z1631 u28 28) u64 64),(R u56 Z2813 56),Z3945⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4156,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1028,(R u107 Z2198 107),(R (R u63 Z3235 63) u64 64)⟩,⟨(R u107 Z523 107),Z1220,Z2382,Z3512⟩,⟨Z728,Z1530,Z2647,Z3763⟩,⟨Z876,Z1755,(R u57 Z2920 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,(R u37 Z1909 37),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨Z440,Z1115,(R u37 Z2294 37),Z3337⟩,⟨(R Z595 u92 92),(R u121 Z1274 121),Z2483,Z3575⟩,⟨Z772,(R u63 Z1557 63),(R u56 Z2754 56),Z3831⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4043,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z947,(R u56 Z2031 56),(R u121 Z3137 121)⟩,⟨Z470,(R u71 Z1161 71),Z2341,Z3397⟩,⟨(R Z647 u69 69),(R (R Z1340 u92 92) u122 122),(R Z2562 u58 58),Z3620⟩,⟨Z801,Z1590,Z2784,Z3880⟩⟩,⟨⟨⟨Z293,(R (R Z4107 u36 36) u100 100),Z293,Z293⟩,(R Z995 u28 28),(R Z2138 u58 58),Z3200⟩,⟨Z489,(R u56 Z1195 56),Z2368,Z3449⟩,⟨Z704,Z1473,Z2615,Z3713⟩,⟨(R u65 Z840 65),Z1648,(R (R (R Z2857 u103 103) u120 120) u127 127),Z3954⟩⟩,⟨⟨(R u7 Z343 7),(R Z1046 u5 5),(R (R u107 Z2220 107) u123 123),(R u124 Z3303 124)⟩,⟨(R u107 Z535 107),(R Z1232 u120 120),(R u107 Z2409 107),Z3522⟩,⟨(R u71 Z740 71),Z1534,(R u56 Z2660 56),Z3778⟩,⟨Z880,(R (R Z1759 u97 97) u100 100),(R u57 Z2924 57),Z3981⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
