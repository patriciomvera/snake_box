import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2366294 : Store4 := (node (node (node (node (node (lf 155653) (lf 125906229436579) (lf 44535120437257) (lf 16040943787)) (node (lf 1433745) (lf 59927477723179) (lf 14698586323) (lf 16443416757)) (node (lf 100615985488019) (lf 3691405331) (lf 14967070875) (lf 3244303)) (node (lf 6375596059) (lf 35738356244535) (lf 141302345474209) (lf 3309933))) (node (node (lf 13221568645) (lf 30239724199971) (lf 181426532859980) (lf 201218077835310)) (node (lf 14026940553) (lf 8707709974640019669132) (lf 121510330785989) (lf 8523833451)) (node (lf 972865490711134344) (lf 34638307581975) (lf 121510733455517) (lf 3227943)) (node (lf 53330676293663) (lf 96111964126363120197550110) (lf 1859747) (lf 105563585773596))) (node (node (lf 84122371432581) (lf 26391030841352) (lf 14832771277) (lf 17248886961)) (node (lf 46731190509587) (lf 1071953480082866342) (lf 8191327264458147414166) (lf 572024230268092478)) (node (lf 102815008776339) (lf 4501275802401721630746) (lf 69825498701855) (lf 3350935)) (node (lf 123705863954589) (lf 140750441808032) (lf 1108016365787955398) (lf 116560312827956))) (node (node (lf 9887797112474236461060) (lf 10994736874783114616866) (lf 15101206733) (lf 811059)) (node (lf 30238247673875) (lf 12953460911) (lf 977398781112287384) (lf 3195139)) (node (lf 121506840682651) (lf 35738221912093) (lf 1144037465621479582) (lf 3342673)) (node (lf 8265006124671624773776) (lf 125907571875973) (lf 15638012073) (lf 125358553464916)))) (node (node (node (lf 1204357) (lf 99517145063557) (lf 468418346611163144) (lf 59930162339885)) (node (lf 1140957193) (lf 486415151055323148) (lf 14698569875) (lf 974935)) (node (lf 963857191877664914) (lf 33538661834773) (lf 1810525) (lf 3178773)) (node (lf 3468267126628559306774) (lf 35738356211759) (lf 9445746397716005191840) (lf 3260783))) (node (node (lf 882795696314450053) (lf 11342766243) (lf 15705260236) (lf 1958063)) (node (lf 7674638256168252833928) (lf 3288719399) (lf 1098999269854716114) (lf 8255135803)) (node (lf 118757994471560) (lf 531454995955236886) (lf 121510330736797) (lf 3244331)) (node (lf 35736342732817) (lf 35738356162593) (lf 57181383442500) (lf 116559507521576))) (node (node (lf 92919001391241) (lf 57177826205704) (lf 13758931085) (lf 1071986469257216176)) (node (lf 46731190542357) (lf 35737416622121) (lf 9076798001593970114710) (lf 1153061709118619886)) (node (lf 981886983952621714) (lf 137451571470490) (lf 12913153249393756520478) (lf 3227975)) (node (lf 88521223381137) (lf 55530505183301) (lf 1108016365787725990) (lf 116560447045686))) (node (node (lf 95118293082253) (lf 129204361732267) (lf 123709085524113) (lf 2056437)) (node (lf 47832447000599) (lf 12953460909) (lf 6241869907) (lf 3285391)) (node (lf 846764701413228684) (lf 11658617006051033448476) (lf 53332690051105) (lf 3195229)) (node (lf 2886000675) (lf 125908377182341) (lf 15638012073) (lf 1835104)))) (node (node (node (lf 1089541) (lf 125906229502117) (lf 119311039013063) (lf 15906726061)) (node (lf 5435957257) (lf 95119232770189) (lf 46734814781461) (lf 7986667575)) (node (lf 13745439023113) (lf 4026966036) (lf 53332555767885) (lf 3211543)) (node (lf 10671579287) (lf 69823350956063) (lf 1859683) (lf 3252619))) (node (node (lf 40134925950981) (lf 100617059360931) (lf 7315529805) (lf 17114718383)) (node (lf 3422740499) (lf 4228243499) (lf 1761367) (lf 16846250171)) (node (lf 50031738724379) (lf 16510279830) (lf 995415378645057692) (lf 3244337)) (node (lf 53328528744465) (lf 35738289143840) (lf 9003074085041039229092) (lf 102266124582956))) (node (node (lf 756688309946753156) (lf 1044928033423917192) (lf 1712209) (lf 1007735)) (node (lf 29139004465157) (lf 35737416572945) (lf 123709622509769) (lf 1148555360443678942)) (node (lf 33537319477269) (lf 35738222026805) (lf 140202833862875) (lf 3244363)) (node (lf 123705863938193) (lf 55531042086981) (lf 7047258153) (lf 1523770))) (node (node (lf 112711552966797) (lf 102816082649251) (lf 1728595) (lf 2023651)) (node (lf 10256777031044749778962) (lf 11879653521) (lf 6107586587) (lf 3211529)) (node (lf 990895282651873420) (lf 103916399665325) (lf 53332488618016) (lf 3211615)) (node (lf 11476967587) (lf 1630279) (lf 7315742763) (lf 11476967587)))) (node (node (node (lf 4630618117) (lf 8412490009117514285188) (lf 8560262142083443769480) (lf 130307497500845)) (node (lf 10805715085) (lf 130303739076749) (lf 46734747664404) (lf 2023639)) (node (lf 17593863946248) (lf 16376045732) (lf 12839366271999406604316) (lf 3277083)) (node (lf 18144022470681) (lf 69823216705583) (lf 1876195) (lf 1245208))) (node (node (lf 40134926082057) (lf 819750800968704162) (lf 7315628109) (lf 16040730801)) (node (lf 15944596496403) (lf 11879702695) (lf 531472590289027094) (lf 69827243663423)) (node (lf 102815008792731) (lf 34638710399019) (lf 69825498701915) (lf 3244349)) (node (lf 87046200935750735069642768) (lf 106115489988768) (lf 9003074085041038983332) (lf 1409068))) (node (node (lf 1155085) (lf 32438747504683) (lf 53331750363153) (lf 1007715)) (node (lf 83417800140907063963435012) (lf 106114751783085) (lf 123709622493337) (lf 17248821441)) (node (lf 2213753419977885646860) (lf 33539064504349) (lf 140202833862815) (lf 3178833)) (node (lf 123708011454617) (lf 117111747322053) (lf 15638241481) (lf 117661166649416))) (node (node (lf 385041) (lf 1053937981860438178) (lf 6107619411) (lf 1859795)) (node (lf 118207768879251) (lf 3557187619) (lf 16846135515) (lf 3195149)) (node (lf 4228128799) (lf 106115557138589) (lf 123710025179297) (lf 3342687)) (node (lf 99517145063587) (lf 14362935495) (lf 16040960235) (lf 99517145063587))))) (node (node (node (node (lf 286725) (lf 99517413531813) (lf 57729796874249) (lf 9224444023324234498218)) (node (lf 1433759) (lf 59927477755949) (lf 14295916691) (lf 134705476960436)) (node (lf 118209782145171) (lf 3959840803) (lf 14698569883) (lf 3260687)) (node (lf 4228112407) (lf 35738356244527) (lf 123709622460577) (lf 3342701))) (node (node (lf 11074117765) (lf 1324083581899038754) (lf 1794253) (lf 1958123)) (node (lf 11879587985) (lf 8707709976289488437388) (lf 134705007239381) (lf 8523833435)) (node (lf 118757994471574) (lf 279253416822489110) (lf 123709890928845) (lf 3309863)) (node (lf 18143888220177) (lf 1581121) (lf 1876069) (lf 1277980))) (node (node (lf 92919001325701) (lf 57177826205734) (lf 15906513101) (lf 15638077617)) (node (lf 46732801122323) (lf 1450033) (lf 9076798002144061571222) (lf 572022031244836926)) (node (lf 120407194820755) (lf 4501284809600976371738) (lf 69825364451415) (lf 3178821)) (node (lf 106113677910169) (lf 1153027620096835744) (lf 1108016365787955366) (lf 117659824472116))) (node (node (lf 9887797121270329483268) (lf 10994736881380318609451) (lf 123709085556881) (lf 679987)) (node (lf 47830433718291) (lf 106114751766697) (lf 1008925627905540248) (lf 3227907)) (node (lf 121506572230797) (lf 33538661785629) (lf 1144036915530088606) (lf 3227987)) (node (lf 8265006124671624741008) (lf 125908377247941) (lf 15638241481) (lf 1736788)))) (node (node (node (lf 1335429) (lf 125906229469349) (lf 468418346611146760) (lf 1639370194860933196)) (node (lf 2214731789) (lf 486421748326440972) (lf 1744981) (lf 974903)) (node (lf 963870386419851410) (lf 4026966066) (lf 53332555817045) (lf 3195157)) (node (lf 10805829787) (lf 35738356211743) (lf 9445746397716005126304) (lf 3285391))) (node (node (lf 1122313) (lf 100617059377319) (lf 1679437) (lf 17114718383)) (node (lf 1204243) (lf 4228259887) (lf 1098997070630109380) (lf 17114816747)) (node (lf 1269787) (lf 531458844581478422) (lf 1008927827197329612) (lf 3309867)) (node (lf 53328528777233) (lf 35738221944865) (lf 59380406698052) (lf 117659019165736))) (node (node (lf 110511187435657) (lf 97318121824421) (lf 15906611405) (lf 1153052362329948336)) (node (lf 29138736029701) (lf 35737416605737) (lf 123709622509781) (lf 1153061709118619870)) (node (lf 1286173) (lf 1126003273486385306) (lf 12913288357932669026334) (lf 3342663)) (node (lf 106113677893785) (lf 55531042054213) (lf 1108016365385072806) (lf 1490998))) (node (node (lf 112710479126669) (lf 102815948431523) (lf 14027399313) (lf 2007267)) (node (lf 47832446984211) (lf 11879686289) (lf 6241869851) (lf 3326211)) (node (lf 990879889489084556) (lf 106115557187765) (lf 53332622934096) (lf 3244381)) (node (lf 3422871587) (lf 954875284611965060) (lf 1925227) (lf 1867876)))) (node (node (node (lf 872488965) (lf 125905692565637) (lf 8560262142083443769540) (lf 15906676941)) (node (lf 3288604689) (lf 130303739125925) (lf 51132995510293) (lf 2089207)) (node (lf 18143619751945) (lf 12617949348) (lf 53332555767837) (lf 3227927)) (node (lf 14966579355) (lf 34638576148527) (lf 7181475939) (lf 3187075))) (node (node (lf 22541666230281) (lf 11745419427) (lf 5436448781) (lf 17248936173)) (node (lf 3025491222364862709779) (lf 7449468971) (lf 52232641372183) (lf 16846119099)) (node (lf 10404368998033204142098) (lf 135252212498582) (lf 1008927826794610844) (lf 3309873)) (node (lf 53330676293657) (lf 292768064666468384) (lf 8707908163813707907236) (lf 109962706092076))) (node (node (lf 900803498022609028) (lf 1044931881915957384) (lf 53331750395977) (lf 974947)) (node (lf 46731190509573) (lf 11215841098488869093392) (lf 123709622509721) (lf 17249067233)) (node (lf 51129505521685) (lf 35738222026797) (lf 123710025195679) (lf 3260747)) (node (lf 123708011454621) (lf 55531042021381) (lf 57731139051561) (lf 125357211287616))) (node (node (lf 918828891648401540) (lf 129205167055019) (lf 5839167571) (lf 2023635)) (node (lf 10256777044239291965458) (lf 12953460881) (lf 4501428942933745877018) (lf 3227913)) (node (lf 990895282853224588) (lf 103916399665309) (lf 123710025212113) (lf 3244383)) (node (lf 11476983971) (lf 21878079559) (lf 7449960547) (lf 11476983971)))) (node (node (node (lf 4630683653) (lf 1368103) (lf 8560262142083443753096) (lf 1067481769849749676)) (node (lf 11879456909) (lf 6936768500368374268044) (lf 414377900465750036) (lf 2023607)) (node (lf 17593863929864) (lf 134153036538020) (lf 12839352759550854397980) (lf 3178785)) (node (lf 35736342749213) (lf 69823216705567) (lf 15772459235) (lf 94568469331996))) (node (node (lf 9740061028098951421956) (lf 1384489) (lf 7315496973) (lf 15906709681)) (node (lf 29138736029715) (lf 11745452199) (lf 531476438915268630) (lf 572024230805094494)) (node (lf 102814874558611) (lf 67624193466427) (lf 53332690034719) (lf 3277117)) (node (lf 87046201075363972919820304) (lf 140750441906352) (lf 16040927399) (lf 100067638165556))) (node (node (lf 24740957921293) (lf 32438613270563) (lf 1513254010118275088) (lf 1007699)) (node (lf 83418980732527781374738436) (lf 11879702701) (lf 119311307448473) (lf 141304291655872)) (node (lf 3394471143134332141588) (lf 33539064438813) (lf 140202699612375) (lf 3211601)) (node (lf 123708011454609) (lf 125907840344261) (lf 15638241449) (lf 125357748158536))) (node (node (lf 385055) (lf 1053944579064430763) (lf 5839151123) (lf 1126035163149254866)) (node (lf 100615985504407) (lf 3557187603) (lf 14832853147) (lf 3244301)) (node (lf 6375612447) (lf 106115557073053) (lf 123709890961617) (lf 3178861)) (node (lf 125905424130211) (lf 1646665) (lf 15906726115) (lf 125905424130211))))) (node (node (node (node (lf 286739) (lf 95119098552453) (lf 468418346611163204) (lf 1941613)) (node (lf 11678236816) (lf 270242368941539340) (lf 14698602707) (lf 2023543)) (node (lf 118209782210711) (lf 3959840787) (lf 16846119067) (lf 3293455)) (node (lf 6375596055) (lf 35738356244511) (lf 9445746397716005191888) (lf 3211631))) (node (node (lf 13221601413) (lf 1324087980348203042) (lf 1925325) (lf 17114718443)) (node (lf 14027071633) (lf 1433647) (lf 9003002018649834406084) (lf 8523833403)) (node (lf 118757524684936) (lf 531458844581576742) (lf 123709890928797) (lf 3162411)) (node (lf 35736342732825) (lf 35738356260913) (lf 486445941139456068) (lf 98967321215016))) (node (node (lf 110511187370117) (lf 57177356419080) (lf 14832738501) (lf 1153052362330144976)) (node (lf 15944596496389) (lf 26941189365801) (lf 9076770979996205891734) (lf 141304358887647)) (node (lf 120409073868947) (lf 103366643761306) (lf 69825364451359) (lf 3227973)) (node (lf 123705863954585) (lf 1613893) (lf 1071984269831225510) (lf 1474612))) (node (node (lf 86321394720901) (lf 10994736881380318601250) (lf 14027432081) (lf 549504032302579762)) (node (lf 30238650343447) (lf 11879686313) (lf 1794139) (lf 3252619)) (node (lf 121508719730843) (lf 11658630518499585720348) (lf 1843297) (lf 3277139)) (node (lf 8265006124671490523280) (lf 117111747289221) (lf 15638241449) (lf 125358687682646)))) (node (node (node (lf 1335443) (lf 125905424130181) (lf 114912455614661) (lf 1639370194860736556)) (node (lf 2214731785) (lf 97318390292645) (lf 51132995625029) (lf 8523800663)) (node (lf 1253401) (lf 32988906012692) (lf 53332555816989) (lf 3227925)) (node (lf 10805829783) (lf 69823350956087) (lf 9445746397715736690848) (lf 3309935))) (node (node (lf 22541666164741) (lf 11745435815) (lf 5436448837) (lf 17114718443)) (node (lf 1543675923) (lf 7449485359) (lf 1098999269653364932) (lf 17114816731)) (node (lf 32437673631771) (lf 12282282134) (lf 1008927827197329564) (lf 3326251)) (node (lf 53330676293661) (lf 292768064666468384) (lf 59380608049220) (lf 1376296))) (node (node (lf 110512261177481) (lf 1044931881915957412) (lf 14832738445) (lf 1153052362061512880)) (node (lf 46730922074117) (lf 26941055115281) (lf 119311441764553) (lf 1153061709118554334)) (node (lf 18143888236557) (lf 137451504222362) (lf 12913288357382577635358) (lf 3162443)) (node (lf 123705863938201) (lf 46734143692805) (lf 1908841) (lf 105565599039546))) (node (node (lf 95118293049477) (lf 129204227498147) (lf 15101206673) (lf 2007251)) (node (lf 47832447049751) (lf 106114751733905) (lf 6376087635) (lf 3350935)) (node (lf 990895282853224602) (lf 106115557187757) (lf 53332622934048) (lf 3277149)) (node (lf 441380254091886627) (lf 1026932878649892996) (lf 7449976939) (lf 2080894)))) (node (node (node (lf 1409359877) (lf 125906229436549) (lf 8560226109437932765320) (lf 15906676909)) (node (lf 5436088337) (lf 103915728511141) (lf 50583239802948) (lf 17114783959)) (node (lf 17593863946260) (lf 134153036538020) (lf 53332555702301) (lf 3277079)) (node (lf 14966579351) (lf 34638576148511) (lf 6778806307) (lf 3219847))) (node (node (lf 40133852274697) (lf 12282290339) (lf 6241755205) (lf 16040960177)) (node (lf 10403111059) (lf 7449468967) (lf 531476438915366982) (lf 2089087)) (node (lf 10404369013426501148690) (lf 135252212498582) (lf 1826911) (lf 3178813)) (node (lf 53330676293649) (lf 35738289045536) (lf 9003056068993060733092) (lf 116559775957036))) (node (node (lf 900812294115631236) (lf 1044931881915941000) (lf 44535388905489) (lf 974931)) (node (lf 46732801187861) (lf 11215908654132681342992) (lf 119311441666201) (lf 17249067201)) (node (lf 51131384602653) (lf 35738222026781) (lf 140202833862871) (lf 3293515)) (node (lf 106113677861009) (lf 11953868503918762827780) (lf 7047028777) (lf 1572928))) (node (node (lf 918828892453707908) (lf 129205167022243) (lf 6107603027) (lf 2056419)) (node (lf 87421443301523) (lf 3691421747) (lf 14967087323) (lf 3326217)) (node (lf 1302559) (lf 103916399599773) (lf 123710025212065) (lf 3277151)) (node (lf 1017906985415508131) (lf 21878194247) (lf 7449960491) (lf 1017906985415508131)))) (node (node (node (lf 306255770582843397) (lf 30239321546787) (lf 876621) (lf 1957999)) (node (lf 10805715081) (lf 8707709976289488486564) (lf 50583239688212) (lf 16577650871)) (node (lf 119307817394327) (lf 1499191) (lf 123709890978005) (lf 3277089)) (node (lf 35736342749209) (lf 69823216672815) (lf 15369789603) (lf 98966515908636))) (node (node (lf 9740205143287027277828) (lf 26940786663433) (lf 3984911095072614285324) (lf 15906513073)) (node (lf 46730922074131) (lf 16040452267) (lf 122610110881991) (lf 572024230805094462)) (node (lf 120407060603027) (lf 4501284810151336230954) (lf 69825498701911) (lf 3326269)) (node (lf 88521357631641) (lf 140750441906336) (lf 16040878247) (lf 102266661453876))) (node (node (lf 24740957888517) (lf 58827831877675) (lf 1513262256791060496) (lf 1007667)) (node (lf 1237015) (lf 106114751783081) (lf 123709622395033) (lf 3162371)) (node (lf 3394471143134332092428) (lf 35738221977645) (lf 140202699579551) (lf 3244369)) (node (lf 7084274890716363292816) (lf 125908377215173) (lf 1908937) (lf 1638472))) (node (node (lf 148437157003280) (lf 1053944579064422562) (lf 12470404365078758055954) (lf 16443547861)) (node (lf 118208171548823) (lf 3959873587) (lf 14967070931) (lf 3162383)) (node (lf 2080595991) (lf 103915996946589) (lf 141302345474257) (lf 3195245)) (node (lf 99517413499043) (lf 44535120453701) (lf 16846266603) (lf 99517413499043))))) (node (node (node (node (lf 141839281831940) (lf 125905692598437) (lf 468414498119122952) (lf 59930565189677)) (node (lf 1187857) (lf 486421748326441002) (lf 14430134419) (lf 1040503)) (node (lf 819742003801809042) (lf 1482805) (lf 9224371956933029675162) (lf 3326223)) (node (lf 6375858207) (lf 69823350956091) (lf 8302034753247350751392) (lf 3244399))) (node (node (lf 13221798021) (lf 100616656707747) (lf 1925339) (lf 2089199)) (node (lf 14027202705) (lf 3288719403) (lf 990910679573217476) (lf 8255266875)) (node (lf 972865490711134344) (lf 531458844581576726) (lf 123709890863261) (lf 3195179)) (node (lf 53328528777241) (lf 35738356260897) (lf 59380608049250) (lf 100066832859176))) (node (node (lf 110512261111941) (lf 468400752277372936) (lf 15906480325) (lf 1153052362330144944)) (node (lf 29139004497941) (lf 35737416622125) (lf 9076798002144061472918) (lf 9445881521099734106334)) (node (lf 981871590655615122) (lf 137451571470506) (lf 69825364418591) (lf 3211591)) (node (lf 123708011454623) (lf 46734412161093) (lf 1108013066850189478) (lf 139650057355316))) (node (node (lf 95117487743109) (lf 102816082665643) (lf 15101206729) (lf 2023669)) (node (lf 47830836387863) (lf 106114751766673) (lf 6376104027) (lf 3260675)) (node (lf 121508719763613) (lf 11658630518499585654812) (lf 53332690051153) (lf 3178845)) (node (lf 1335331) (lf 125907840311429) (lf 128108474212521) (lf 1753174)))) (node (node (node (lf 10872832132) (lf 99517413499013) (lf 119310502125765) (lf 15906726117)) (node (lf 3288473609) (lf 103915460059301) (lf 51132995624981) (lf 8523800631)) (node (lf 18143619768341) (lf 3557179412) (lf 51133398294557) (lf 3277077)) (node (lf 14966595743) (lf 69823350956079) (lf 9445746396616225063072) (lf 3342703))) (node (node (lf 40133852209157) (lf 12282306727) (lf 6241787981) (lf 140203773485231)) (node (lf 1812127763) (lf 3154468903) (lf 1098999269854716100) (lf 17114816699)) (node (lf 32437539397651) (lf 16510279846) (lf 1008927827197264028) (lf 3178801)) (node (lf 35736342700049) (lf 35738289143856) (lf 9003074085041039229124) (lf 98967589650476))) (node (node (lf 110512261243017) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 1153051262549885104)) (node (lf 46732801155093) (lf 35737416605713) (lf 119311441764505) (lf 1153061708850118878)) (node (lf 18143888187405) (lf 1548349) (lf 123710025195735) (lf 3195211)) (node (lf 106113677893777) (lf 55530236715013) (lf 7047258185) (lf 116560715481146))) (node (node (lf 112710479093893) (lf 129205167038635) (lf 1008921229187940496) (lf 2056439)) (node (lf 10256632915856673923090) (lf 12953460905) (lf 6376087579) (lf 3178761)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 53332622835744) (lf 3342685)) (node (lf 11208532131) (lf 1026937276964839556) (lf 7315742819) (lf 11208532131)))) (node (node (node (lf 4630585349) (lf 6641602578041397330052) (lf 8560262138234951729288) (lf 15906480301)) (node (lf 5436219409) (lf 130304812884133) (lf 50583239802900) (lf 17114783927)) (node (lf 13745371906056) (lf 16376103093) (lf 51132995575837) (lf 3195163)) (node (lf 1318945) (lf 69823216705591) (lf 7181459491) (lf 116558433779736))) (node (node (lf 40134926016521) (lf 12282355879) (lf 7315497029) (lf 17248936145)) (node (lf 115459056910483) (lf 7449600047) (lf 531476438915366934) (lf 69827243663455)) (node (lf 87421711769747) (lf 1531963) (lf 53332690034775) (lf 3195197)) (node (lf 87045020344130017658339344) (lf 35738154827808) (lf 9003074083391570215076) (lf 125355869110316))) (node (node (lf 900812294652502148) (lf 1400875) (lf 53331750395921) (lf 974899)) (node (lf 46732801122309) (lf 97318524526761) (lf 123709622493385) (lf 141304358772929)) (node (lf 51131384569877) (lf 33539064504365) (lf 123710025162911) (lf 3342667)) (node (lf 123705863905425) (lf 11953940561512800755716) (lf 1908965) (lf 116561655005256))) (node (node (lf 253969) (lf 837765199746654370) (lf 5704933395) (lf 2056403)) (node (lf 100615582834835) (lf 3959857203) (lf 14832853203) (lf 3178765)) (node (lf 2214846487) (lf 106115557138605) (lf 123710025179345) (lf 3318163)) (node (lf 95119098552483) (lf 14430052551) (lf 7181459499) (lf 95119098552483)))) (node (node (node (lf 11074084997) (lf 30239724216359) (lf 876635) (lf 69826438324271)) (node (lf 11879456905) (lf 8707709976289488486540) (lf 121510599237843) (lf 2056315)) (node (lf 87971199107208) (lf 34638307680279) (lf 123709890977949) (lf 3211559)) (node (lf 53328528793625) (lf 69823216672799) (lf 1925347) (lf 102265050841116))) (node (node (lf 9740205152083120300036) (lf 57727649128487) (lf 14027432133) (lf 17248886993)) (node (lf 29139004465171) (lf 16040452263) (lf 9076798002144061571270) (lf 572024230804963390)) (node (lf 120409073885339) (lf 4501284810151336230938) (lf 53332690001951) (lf 3277119)) (node (lf 106113677910173) (lf 1153027620096835744) (lf 16040648871) (lf 109963242962996))) (node (node (lf 42334217805837) (lf 58827831861283) (lf 14027432137) (lf 811091)) (node (lf 17044108140563) (lf 11879702697) (lf 1008925627905638600) (lf 3187075)) (node (lf 88521223397517) (lf 35738221977629) (lf 1008928926708973726) (lf 3260753)) (node (lf 8265006124671624773784) (lf 117111478853765) (lf 1908905) (lf 117661971955796))) (node (node (lf 1302673) (lf 1417261) (lf 14430150867) (lf 16443547829)) (node (lf 118209782161559) (lf 3691405347) (lf 16846151899) (lf 3211535)) (node (lf 4228112411) (lf 864795044787617948) (lf 123709890896033) (lf 3244397)) (node (lf 125905692565667) (lf 40136939708425) (lf 15906726059) (lf 125905692565667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9a3f7c3dd0949 0xe2c3f8c4b70cc6 0x94a3f9c0ed0a7e 0x3a3fac5df045e) (w 0x2123fbc1f90412 0x1cba3fcc1d10382 0x1f416986fd0f26 0x1c37686ea85a7)) (q (w 0x1cbe16183ae8dd7 0x108437187910ea1 0x1ff61e887fb800e 0xc323ffc0dd064d) (w 0xbdc185480185ea 0x1c37286e29007 0x1b843ca86fe8dc7 0x862372c00700fa))) (q (q (w 0x19ea10cc009001a 0x6b41d848058912 0x2026236858a900f 0x9f2405c1b30761) (w 0x2036151829f03e2 0x16c2407c2f70619 0x8442d848118c2a 0x76c04248138c2a)) (q (w 0x1a40544815838e 0x1f43768706902f 0xa8a383c74b0ddb 0x4e41a4481980d2) (w 0x1bf43c986ee9037 0x21240ec07d007e 0x120c254481f83ae 0x208e29a86ba9043)))) (q (q (q (w 0x15b2412c1a5076d 0x2d408348278a7a 0x6b42b648298322 0x11fc262482b8a26) (w 0x20be213852e905b 0x108437f87950e9d 0xe5c35f483180fa 0x20d6177864c9067)) (q (w 0x191a41bc6810fc5 0x120c05b483985de 0x20f623384189077 0x1272393c7950e4d) (w 0x179c127483f8a26 0x1e5438b4841840e 0x1262421c7110e2f 0x19e4255484588e6))) (q (q (w 0x212624084a8908f 0x212425c35b0fa1 0x8ac19642dd85ba 0x213e17a8324909b) (w 0x1a5c36448518d16 0x215617a830e90a7 0x215e33e83dd0b69 0x2166198866f0691)) (q (w 0x216e1fb86990989 0x95242ec6970661 0xc6a42fc20305ca 0x16642d7486183fa) (w 0x21960fd825090c7 0x219e172820704a9 0x94a434c35d0f71 0x19e4254486b85be))))) (q (q (q (q (w 0xa2c2f8826490db 0x16442d4486f850a 0x62e0c5834890e3 0x2162439c53d0d7d) (w 0x1abc3f648598272 0x21de1c6834910eb 0x1b2a43cc26b0695 0xd0a43dc5550d2a)) (q (w 0xdc41a4487d8bee 0x22063a7842090ff 0x20ea441c59d0b61 0xfdc26448858276) (w 0x222634e8330910f 0x952445c3dd0b5d 0x99c1a3488d85de 0x224640d8084911f))) (q (q (w 0xe5c1934893911e 0x1a444948958d1e 0x197435f48978cd2 0x1a9419e48998cae) (w 0x1b0c32886c09137 0xc3433184988d83 0x101c04884048d87 0x227e23984b6913b)) (q (w 0x22860c985010ac1 0x228e2f685f30b49 0x2296047808d0769 0x77e0ef807f03c9) (w 0xfdc42d86790b8d 0x229e3ca86e083cb 0x22a617b83510615 0x22ae07f83f70989)))) (q (q (q (w 0x1b7e36f874d0841 0x1d3617982e10109 0x1b22456c3d90949 0xf7c20b48af8cea) (w 0x166c2d748b1808a 0xb7c04248b38c1e 0x22d607d808485bf 0x22de2a78485097d)) (q (w 0x22e6311859f0b81 0x19f410683e90b69 0xf742ec85b49177 0xf8c25248bd8b32) (w 0x1b743c98708917f 0x21206dc00701b6 0x83412840a38146 0x1c0c3c5873e8e13))) (q (q (w 0x23061b583148e7f 0x171a461c0cf0621 0x166434c83f70bb2 0x207e0e2881e918b) (w 0x16d4223802107d5 0x22ec10682510b62 0x23261ab8802918f 0x16d2465c6590b4d)) (q (w 0xe408b48cd87c2 0xaec0f9827c919f 0xf6426684a484fb 0xc92468c6770cd2) (w 0xa8a469c21f0726 0x1ba43a948d580e2 0x1d4e3b686e98842 0xcba46bc353075d)))))) (q (q (q (q (q (w 0x14d42c548d9844e 0x2376067849891b7 0x16c246fc07102e5 0x3fc19848e18bb6) (w 0x239601c811a91c7 0xf2c24e48e7834e 0x16a432f849891d3 0x23b60d9811491d7)) (q (w 0x90a477c02b0491 0x11cc24a48f18436 0x23d60d283b091e7 0x23d23a8c7510841) (w 0x40c19948f786aa 0x23ee06e833091f3 0x16c247ec0c911cd 0x82c18a48ff8bae))) (q (q (w 0x240e23984969203 0x1bf2482c1ad076d 0x116c03e87590f26 0x24260c98148920f) (w 0x19a42c7843f0949 0xb2c1db490b8cee 0x1bfe37f807c921b 0x15c2487c3770629)) (q (w 0xb640424911834e 0x1a4419342d985ce 0x198c24b42e781d2 0x1b9248ac30f1227) (w 0x240248bc0e501c2 0x196c24b49018cfe 0x11cc1e584989233 0x247606e81149237)))) (q (q (q (w 0x129e253866d095d 0x46a257c3790625 0x1a0418c491f818e 0x248e33c85ca9243) (w 0x12a2492c4590811 0xca2493c47f099a 0xd44186492985ea 0x86c19a492b85ee)) (q (w 0x24be1b8831a925b 0xc323abc7570841 0x24c606a89139226 0x131426384850ac1) (w 0x13dc226852a9267 0x170249ac16d02d2 0x1bca49bc6930c4e 0x38408b46f38f22))) (q (q (w 0x19ac2ec85c09273 0x13c129493b8cce 0x1d163c88744927b 0x1b763c986dd000d) (w 0x225c49fc1c902e5 0x24fa44bc6691126 0x18a42e1493f80d2 0x2506333866b045a)) (q (w 0x7d24a1c13b02d9 0x180413c494584d6 0x252617783c0928f 0x1c224a5c599126d) (w 0x108c2964047808e 0x178c2d7452d8a66 0x1c2601582408a67 0x12e24a6c02b0489))))) (q (q (q (q (w 0x19ac2d9494f88e6 0x196c24a45b38b72 0x25461b783488b73 0x1b36367866f0d99) (w 0x240a16ec2ed05b9 0xbd418542ed81aa 0x208e30e88228d9f 0x254e22284410825)) (q (w 0x12fa4aac0dd096d 0x10a24abc4f709ea 0x193c4acc44b0bf2 0x8ac197495b8c9a) (w 0x257e07b811e92bb 0x130a4b0c2070b65 0x12442d4496381f2 0xfdc25f49658cbe))) (q (q (w 0x25a6015841892cf 0x192a4b5c0d51001 0x14c24b6c6250c22 0x65c1df45318296) (w 0x1774313864c92df 0x25ce30b864a92e3 0x24da40bc46b102d 0x1c0a457c627115e)) (q (w 0x1cfc03e47038f16 0x25d601581208e7f 0x374091497781ba 0x1a641fb84c692f3) (w 0x130433984c692f7 0x1bf43c9871a8983 0x6de03e81b7098f 0xff62b583fd0969)))) (q (q (q (w 0x1252263c4c700f9 0x150c418471b92ca 0x18542d9497d8a8e 0x2606067891492ff) (w 0x260e220844b0c95 0x2616358826f068d 0x19dc301498786ea 0x13c09449898cf2)) (q (w 0x23be47781289317 0x2636225844d053d 0x263e34e81050661 0x13744c8c4670b0d) (w 0x1d3c3ca87849327 0x205a3a7c4210c42 0x122405b48178096 0x1ac41a3499581ea))) (q (q (w 0x26661358346932f 0xb6e17582db0109 0x169a4cdc661061d 0x16740fa499d8cc2) (w 0x2686067830c933f 0x1b424d1c3cb0b59 0x9b414e49a58a6a 0x1b86370800684db)) (q (w 0xe824d3c0e90651 0x229c38843a18e7e 0x1f239fc0f1000e 0x3a425b47038e06) (w 0xfdc2e048a788e6 0x16224d5c6991353 0x251a4d6c6d70aaa 0x1a0418b4947857a))))))) (q (q (q (q (q (q (w 0x22f633e88bc935f 0x204a4a0c5df1281 0x179443348138cfe 0x225617e889490cf) (w 0x2582458c4db1161 0x1a640f249618bb6 0x242e291890a83cb 0x225a3f9c6910fe5)) (q (w 0x1b9c003489786ea 0x1b9e380807c800f 0x1f237ec6fd00f9 0x1d54210407d8e0a) (w 0x1c063b2847c8843 0x1c9223ec76308f9 0x1e4c37e47058f26 0x1be63ca86f88dfb))) (q (q (w 0x1cda385c7950e15 0x1e543b447258f2a 0x1d563ca877c8e6f 0x2202370c7950dc1) (w 0x1e443a447638f2a 0x1c363c8870c8e93 0x1c82389c7910e25 0x1e4423e47218f22)) (q (w 0x1d7e3c5875e88fb 0x1a3b2c78b0f11 0x1ddc03e40078f16 0x10863bb842080fb) (w 0x1cb237ac7410de9 0x1d0439e472d8e82 0x1d0634888a68e7b 0x10a23b4c3751125)))) (q (q (q (w 0x51400747778c22 0x171433885c88efb 0x172617a83268b8b 0x19c633486770955) (w 0x120c07a8141016d 0x1e2633e85b681eb 0x1bac3c5c5950cc9 0x14f43ab86e90e02)) (q (w 0x1df41a447918a72 0x111c25647938d66 0xbec37147958896 0x1acc4a8488185f2) (w 0x19f43f74893827e 0x12c23580a88fdf 0x19f42cd867a914f 0x26c634c84c292a3))) (q (q (w 0x1acc0a2854f0a0d 0x26ce3348348828b 0x10a24dac9850851 0xcc24cbc26b132e) (w 0xb8c1dc49b78d36 0x26ee07d89b69373 0x26f61b683b905b2 0x21344dfc0490109)) (q (w 0x213607b80f5023e 0x180a436c66b10d9 0x1de2316c62d0b3e 0xdd440c47798dda) (w 0x19a433b84a89033 0xc94328833c9383 0x270e17e821f04b2 0xfaa4e2c68f0649))))) (q (q (q (q (w 0x271e2da85b1088e 0x912383c70707e9 0xb1412349c9843a 0x245a4e5c917043e) (w 0x96437249cd843a 0x270e1c989c2939f 0x724e6c21f1399 0x34c02e83cd0062)) (q (w 0x27464e68324803b 0xe5c34782fd112a 0x235e16588d693a7 0x17044eac679097d) (w 0x210c07849d787ee 0x1882421c0af0266 0x17d44ecc07d0f1a 0x1a9435e83430566))) (q (q (w 0x13be277813293b7 0xa2a4eec477092d 0x2ca4efc2cd00b6 0x245a059c47701c2) (w 0x278608d81150066 0x278e01981b10235 0x279629c85411061 0xc5a4f3c0c90f45)) (q (w 0x27ae3d189e986f2 0xf2c47549ed8192 0x9124f8c5d313df 0x1d241f949f38436) (w 0x1a3443949f58dce 0x116422989e490e7 0x142c288875693ef 0x27ee1e585a893f3)))) (q (q (q (w 0x27f606180d70ff5 0x21ca4ffc3c50b51 0x144c24b4a018d4a 0xf2c2054a038192) (w 0x1a941c38872940b 0x28263758760940f 0x116c505c6df0eb1 0xe3c1c886e6941b)) (q (w 0x28462a080f2941f 0x284e1f8861d0b81 0x285610d80dd0669 0x170a50bc38711ed) (w 0x169c12185910436 0x14ce1ed85329433 0x125a50dc39b0d7d 0x89250ec4750a16))) (q (q (w 0x116c2b74a1f8e42 0x288e1c386be9443 0x1b82512c61d0b85 0x1992513c49907a6) (w 0x286a514c59512ca 0x28a2515c6a50a82 0x131c0dd4a298606 0x5e40bd86be8377)) (q (w 0x126421a83d6945b 0x1d0c3708477092e 0x286a517c6fd0dfe 0x3ca50dc6a5030a) (w 0x33c4954a318a7a 0xc1405789da9467 0xb24381871501e6 0x6cc50388ed076a)))))) (q (q (q (q (q (w 0x139c24b4a35870e 0x61408a4a3788ea 0x6bc1da4a39833a 0x286c08a4a3b85a2) (w 0xeba51ec6a5145a 0xec251fc2c90706 0x1522520c19d070a 0xe5c17386bf146e)) (q (w 0x17dc3b14a438d4a 0x19941a0850f0a2e 0x17de23b812f092e 0x199428b85970ec5) (w 0x28dc2794597892e 0x291623a81310a1e 0x1b82523c155092d 0x276a524c303060a))) (q (q (w 0x164c3b14a4b872e 0x28bc24c866507a2 0x1637f800508ee 0x14f4526c3f30969) (w 0x287400280f308e6 0x1b9c3a487030e2a 0x1635286ff1492 0x1c7c3b88a430449)) (q (w 0x293e370871e9493 0x46c528c02d13a5 0x28ec51e81b3146a 0x10d428c4a35870e) (w 0x15242398845092e 0x1bf438187670eea 0x1db428c4767946e 0x10d424c45198dd2)))) (q (q (q (w 0xb4124476d892e 0x38c18186e294a7 0x15bc2c9854d0cca 0x1db43b1845b07ae) (w 0x274252aca1d0932 0x11cc23b80f30702 0x1a9c3b149d18cc6 0x1c544e8876d14aa)) (q (w 0x1b9c3a187590eea 0x287437e86ff0e06 0xe0c1da4a558366 0xf5a52cc2c914af) (w 0x1d0c52dc3030f16 0x29763ab86df0dd6 0xd0a43ec87d0cc9 0x297e18186a704be))) (q (q (w 0x1d743ad86e30ec6 0x15342b74a6188b6 0x1c0c3ac877508b6 0x239452cca590dfa) (w 0x10b424e4a638366 0x116c2b84a65885e 0x29a629d856c94cf 0x912535c50b0ad9)) (q (w 0xe1c46b4a6d8072 0x92408983b494df 0x29ce3b6851894e3 0x1bfa53aca37092e) (w 0x1d8c1da82d10592 0x125c3b685f30ad2 0x29de18284770cca 0x46a53cc355100d))))) (q (q (q (q (w 0x45253dc033035e 0x1bfa53ec19f0306 0xeda53fc39f073a 0xbdc4d04a818366) (w 0x2a1616183be9507 0x90a543c689113d 0x2a2e35e8a89856a 0x2a363528399058a)) (q (w 0x2a3e01981a30235 0x922548c4610b15 0xd544124a93859a 0x2a5e18286e2952b) (w 0x37e05e80df0229 0x1f9c3e586950661 0x2a6606e80e701ca 0x91a54dc395064d))) (q (q (w 0xe44678a15942a 0x2a7e038844e953b 0x1fb453186d50fa9 0x195434386890eda) (w 0xb452a4a63943a 0x239408d83831543 0x6cc51a88ed076a 0xba41dc4aa393c6)) (q (w 0x164c2d386070f72 0x1bb447583d10eae 0x2a2e1cc8a8a954b 0x1b543f686a5154a) (w 0x278c5318aa30faa 0x2a243b34aa3943a 0x1a941c386bf0d7a 0x1fb454a8a7b0d0e)))) (q (q (q (w 0x1fa436c86d30faa 0x2d419a4a899546 0x79c0f6800f0436 0xcc11282469547) (w 0x1b8c37086e70e3e 0xce43dc806d1546 0xedc1da83530706 0x1f2c36a87d50366)) (q (w 0x194c343868b0fda 0x1d5a19cc6850cae 0x16a435386a907a2 0x1b9c37185951452) (w 0x6cc52b4aa58dda 0x1fb43528a8a94af 0x2a9452b87d50daa 0x922545c0cd017a))) (q (q (w 0x2f419c8a8b0066 0x1e8c0b68173019a 0x91a19cc7990192 0x2a940898a8b856a) (w 0xe1c51d83b50d7a 0x1f543f686870d4a 0xce43f486d90da6 0x1e6454480bd019a)) (q (w 0x2a260d381148673 0xc4a553c67f062d 0x2aae3dc8aa98422 0xedc10883530f71) (w 0x2ab63cc81b30626 0xce4557caa70fd5 0x2394550811a8673 0x6cc47682c9146a)))))))) (q (q (q (q (q (q (q (w 0xee43ea4a3593c6 0x278c5318a351543 0x1d9c35f4ab18586 0x1a9450b83871567) (w 0x1fb453d82c90d0e 0x1fa436c86d30faa 0x2ade16587b8956b 0x1832558cab11569)) (q (w 0x16a412f8ab987a2 0x1dec3718aa30b4e 0x1ee437e86e700da 0x1f5416582d10592) (w 0x1a2c3f687cb0daa 0x1a1432b86530d0e 0xb441648aa49547 0xb0c5518aa11577))) (q (q (w 0xb2c5554aa18f46 0x5cc5508aae9547 0x2f406687a302da 0x1e6419c8ab10192) (w 0x33c17b830e8673 0x1e6419c87c51543 0xe140ce83b48673 0x28f63438a3c9563)) (q (w 0x15bc016842f14c1 0x239408d817d0ada 0x29f44768a3901be 0x1fa43ea819f143a) (w 0x28f43f686d30daa 0x8dc1604a6180ee 0x1fb43e582570c56 0x1944343868b0686)))) (q (q (q (w 0x12442d246518cae 0x9842f8859310fa 0x124c53344918686 0x16a443ec3d10796) (w 0x1d74248866114cf 0x2f451486e30e52 0x144424a4491819a 0x1ca63ae875110fa)) (q (w 0x10a430282690c59 0x79c00785a7027a 0x1a9c35487290dc6 0x124434f86590cb6) (w 0x33405e86d30fd2 0x1ee409580c90f46 0x1f7426889908c5b 0x14d42a380390fce))) (q (q (w 0x1a9450d86bf0232 0x194431687ed0db6 0x1c4034806d010a 0x235c16187eb0f72) (w 0xe140ce8ab11546 0x5d403b807b0746 0x4ac0b980cf0f8a 0x298406487a302da)) (q (w 0x28aa316c7990672 0x1b543f487ed0d0e 0xce431687d50db2 0x1faa19cc7e30fa2) (w 0x1b4c3f6462d8cfe 0x6cc1c386db8fd2 0x28d2394c3b7075e 0x279c53d8ab514c6))))) (q (q (q (q (w 0x1ca416587b906fa 0x1ca61a78a830f8a 0xb44e98a8d0009 0x2a3c47e81150236) (w 0x1ee40d386870192 0xddc3f487ed0f46 0x1f5436c86d506f2 0xd3c54187c50e52)) (q (w 0x45454c87ec8e53 0x1e8c0648199147a 0xd3c54187c506f2 0x66452087d48333) (w 0x1f4419c834f0e52 0x1fa219cc7990fc6 0x1fb2394c6d31502 0xd4c165872914de))) (q (q (w 0x204c49587c48e53 0x16642e687290f72 0x1f1406785d10fd6 0x173439487b91026) (w 0x1ca62e887eb0b32 0x280430e89a90fcd 0x1f2c1cc869b0d7a 0x46c01689d3000a)) (q (w 0x278c35287dd022a 0x18744d587e6800b 0x24ae35286bd1402 0xde43d181a70009) (w 0x1f1433f8aa713da 0x166436c87e91542 0xe6c36a87ed0fd6 0x1fa43f686871256)))) (q (q (q (w 0x1ca43ea86d90daa 0x17543f587dd0b32 0x1f4419c85cd0ba2 0x1d5a002c7990fc6) (w 0x196c35386a90eda 0x6cc50e8a588673 0x19d436385550fd2 0x1f742ee83f70b82)) (q (w 0x1fb431387e714f6 0x24ae2aa86cc8e53 0x1ca447281b30fd2 0x1db43f687e70c4e) (w 0x1a1432a86870d12 0x29541648a568e53 0x23b4472811b005a 0x29324c8ca7b0366))) (q (q (w 0x14d42aa87e708e6 0x27c43ee84670b16 0x5ca4d4c6ed0e96 0x279e2ac808500d2) (w 0x119c3ee80391409 0x279c3dc49ed88a2 0x2a5446b834f0f46 0xa941648383147e)) (q (w 0x29ec4f6858b1352 0x1ca44c887e90fda 0x2aa43f542a58fa2 0x10ec03049a98f8a) (w 0x96c143c287050a 0x10ec54e8a2e8877 0xe043e5843b8d2e 0x26a43dc835311ae)))))) (q (q (q (q (q (w 0x1bf437b8a33152a 0x1f14551879914f6 0x1f8c3cc87eb1466 0x26a45518a529353) (w 0x1e6451987c50fd6 0x10ec3dc49a98fc6 0x1e8c1c0837d0f96 0x28cc3e28a95075e)) (q (w 0xd3c53d86fd0dee 0x274418185968877 0x29144728115145e 0x1ee41be87a3034a) (w 0x28cc3e2843b0596 0xce438187150dfe 0x1e8a21dca7b0dda 0x6944e8c7b906fa))) (q (q (w 0xb4529811b0596 0x28cc3e289a90876 0x16da21dc7e30f32 0xd3c55545b78b3a) (w 0x10ec1c18a3f11ae 0x1f143f682a50fd6 0x1f4400287291466 0x3ca152c7e30f32)) (q (w 0x281c53b811b14a2 0x1d9c38a81b311da 0x1af450b8a7b0e06 0x1a941c386bf146e) (w 0x162c23387dc8877 0x91c3f480391353 0x10ec16482b514ae 0xe1c35f86bd0a6a)))) (q (q (q (w 0x1f4439482a50d4a 0xa963f180050f32 0x10ee3ee845112e1 0x27b4394c5550b15) (w 0x239421d856f0fd2 0x2a8c3f5443b8fce 0x39c1a7843b12e3 0x4541d882c30fda)) (q (w 0xe140ce8ab1147a 0x28cc3e282a51472 0x1f8c00287990fa2 0x1aac0388428854b) (w 0x1b240b987b90ab6 0xedc1a783530d9a 0x2a8c53387ea8877 0x1ee437e837d0eb2))) (q (q (w 0x10ec16582d10592 0x189c49587e90366 0x1a1432986890fce 0x3243d18a330f8a) (w 0x285408c443b8f32 0x1fac55280331257 0xd3c3e58aad0d2e 0x295c1da83b70702)) (q (w 0x1e6406680bd0366 0x91c34b892c93cf 0x1d0406e81110f96 0x14d42aa87e7113e) (w 0x28560d786e6940b 0x119c3ee80390491 0x279c3f48a050b16 0xdf455149e78f32))))) (q (q (q (q (w 0xb2c55d87b90fd6 0x28cc3e2843b13ce 0x3243d180cd017a 0x29c43cc443b8f32) (w 0x279c55d897093cf 0x29bc1c387b906fa 0x1f1421d87ed0d0e 0x1e8c06680bd1466)) (q (w 0x21f221dc7990192 0x1aa42d483d11416 0x124624886590d4e 0x162c4b685510851) (w 0xb0c24887e913da 0x5cc038816d0256 0x12463dc80c90f46 0x1fa429a89ed0b15))) (q (q (w 0x1fb43528a2b0d7e 0x1fac04286510922 0x5cc551812b00d2 0xb0c3dc834f02da) (w 0x67455888d70762 0x1ec03b8175070a 0xa9406487a30876 0x143e88a330f8a)) (q (w 0xc9203dc7990fc6 0x263c3a64175843e 0x273419342a58782 0xef43ea443b864a) (w 0x116c3af87748923 0x15c42b68a650a9a 0x144c0d388fd08e6 0x19465478a1d1406)))) (q (q (q (w 0x3740ca88cf1351 0x1a5c1e083310e9a 0x744e489168d53 0x13443ee8039119e) (w 0x152c3a087e7135a 0x1bb43ba8339148a 0x1aa43e589c30e06 0x1ee454786510fd2)) (q (w 0xd3c1bc83770f46 0x12463f687d50922 0x3243d183790779 0x12463ea84910a97) (w 0x1ee41a782e90785 0x19463e288c91506 0x6641de46a98f32 0x1f543cc86a90922))) (q (q (w 0x4cc0d38a428333 0xb438b87750236 0x292c48b86ff0e06 0x1afc51b889501c2) (w 0xc9410f821d0d4a 0x1b82248c2fd072e 0x46c524809314a6 0x87c248803313c6)) (q (w 0x225419280e1043a 0x452248c2fd072e 0xd04239814d01e6 0x1b8c12d8597050a) (w 0x1c4c37f8a450bee 0x2a5a0a6ca8f0dce 0x2a3c373814d0606 0xf041618a53151a))))))) (q (q (q (q (q (q (w 0xde41bb87a30f72 0x1a1c24883bd069e 0x152c3ea414d8d4a 0x124451e814c8923) (w 0x1f540cc86510faa 0x1e643f187d100f6 0x236c25a407b800a 0x1a244c887e908ce)) (q (w 0xfc41fb87e708e6 0x12e20a6c7ed126e 0x11cc34483b7021e 0x24dc1f883f70fce) (w 0xb2c53787ed029a 0x28cc3e2414d86a6 0x16640a687b91026 0x6660738114829b))) (q (q (w 0xfdc49b8a3d0fd9 0x6660ce81990fce 0x204c3dc83531219 0x6740cc80cf0f8a) (w 0x1b320a6c599029a 0x11cc34484b50a6a 0x24dc1f883f70fce 0x4043a641998c4e)) (q (w 0x8041e08331001e 0x21141e285b5042a 0x166434d82a50fce 0x23143f342a58cfe) (w 0xe5c19282e70436 0xa94328454b85fa 0x1fb4343854b0f96 0x1f120ccc5990332)))) (q (q (q (w 0x1f540cc80cf0922 0x17543f587dd029a 0x1403d85cd0ba2 0x163f187990fa2) (w 0x1b2a03dc699110d 0x143d6414d8d2e 0x16642ec85b08333 0x12462ca85a6854b)) (q (w 0x165e0c1817d0685 0x1022088c1110489 0x6bc1db45f78072 0x187c35e465185a2) (w 0x108621087808c3f 0xd0a354c73305a9 0xe5c35e4733872e 0x21f607981188ebf))) (q (q (w 0x23aa399c2fd0e65 0x844487488787a6 0x8d42e148db8cfe 0x1774487c69b0b42) (w 0x264639386fe92e3 0x26a6164838f075d 0xd024d6c321048d 0x165437149c38606)) (q (w 0x39454d49e78ea2 0xbf446949ed85fa 0x2816156874e91a7 0x282e15a82ad0485) (w 0xc14514c4770cc9 0x1e2e181878a945f 0x1e1639387850c41 0x28ce0bb81850ad9))))) (q (q (q (q (w 0x204a51ac5930b4d 0xfdc49b4a3d8b32 0x290e33685ae926f 0xe4e1ca83930dcd) (w 0x1ca2522c3971401 0x17cc33247298dae 0x292e10a800e9493 0x29362d2865f0929)) (q (w 0xf0a528c2bf0471 0x1aea52ac2e906ee 0x284e34684b51426 0x295e346853d0d75) (w 0x2966174837b077d 0x29861c6868f0d7d 0x211a3cfc3790f3d 0xf742da88478cd6))) (q (q (w 0x1a044974a638cfa 0xbac232897294cf 0x29de074832a92e7 0x29f617f83010dc1) (w 0x2a0607380e30dc9 0x20b634e80ff1059 0x22d251ac6071469 0x2a0e1978331046e)) (q (w 0xc32546c65d0d79 0x46a54ac0c706b2 0x270254bc02d018a 0x106a338c671088a) (w 0x1d243a849c188ce 0x2a6e10d832e9533 0x5fc03186f90dfd 0x16a20aec15b02ba)))) (q (q (q (w 0x80c497417f9336 0xbd41c683269337 0x2a8e35287d0953b 0x9e216fc2f105bd) (w 0x4ec1a442f183e6 0x2a944cc800e954b 0xbc615d82f09557 0xec2556c45f089d)) (q (w 0x2ad61c58ab18342 0xd341a3836f028d 0x2af626d84aa9577 0x2afe06e85351361) (w 0x16ca560c5990b8d 0x33c0bf4ac3888a 0x2b160d983b482ff 0xfaa563c53d0ad5))) (q (q (w 0x14444fe4ac9804e 0x195421d49fd8a16 0xfc425d46558cc6 0x239e06388e69597) (w 0xb9c566c663096d 0xf7c2554acf81d2 0x2b4e35186ba95a3 0x2b5625580210249)) (q (w 0x20c256bc59f0cf5 0x11fc2524ad98d46 0x2b7644c832495b7 0x2b6256fc4730969) (w 0x1bdc0304ad98d42 0x2b242d74ae18dfa 0x2b8e1af83b09593 0x2b9634d82350669)))))) (q (q (q (q (q (w 0xc62573c01b01b5 0x2b40774ae98422 0x2bb61e284ac95d7 0xc2a577c3cb02fd) (w 0x31c1884af1933a 0x14fc29b883095e7 0xb440da83b695eb 0xe240da883095ef)) (q (w 0x2be61d783b7156a 0x2bee1c6868f109d 0x46257ec0b90dc5 0x33437049ad935a) (w 0x2c0608b8aff817a 0x41a581c6630971 0x8743724107832a 0x67c08c46e5843e))) (q (q (w 0x2c1e1728646960b 0x15ba584c2c304a5 0x222a585c091011a 0x1b4c363488b8cfa) (w 0xfdc4164b0d8aaa 0x252e2eb894a905b 0x16644628a511355 0x5a42268072961f)) (q (w 0x6fc0424b1182da 0x2c5617288d49627 0x170a58bc3f115bd 0x93258cc6230b3e) (w 0x167c4d54b1b85de 0x73c5894b1d8c46 0x28f62eb8a3c9627 0x2c7e18586610b51)))) (q (q (q (w 0xcba590c6610615 0x2c961178b238d36 0x1b9a593c7210dcd 0x15c42b68097030e) (w 0x6340924b298556 0x3ec0934b2b8252 0x2cbe2898930965b 0x18c43644b3186be)) (q (w 0x1b743a183d49667 0x2a0e34d8a82966b 0x2cde0a881570ae1 0x279a599c6931665) (w 0x1a8433249e78b26 0x143429c856c9673 0x2cf61b1830a9677 0x197c2d24b3f85ea))) (q (q (w 0x2ec1874b418932 0x18441364b4385f6 0x2d161ad833e84db 0xc5633f82010629) (w 0x3a5a3c6b30851 0x8361068b4983f6 0x1e5a5a5c35f0fa9 0x9425a6c0d5018e)) (q (w 0x2bba04fc24d013e 0x841f7424d8ba6 0x167c31185ca95df 0x154435686ca969f) (w 0x2d4e26d84a696a3 0x23925aac1910211 0x13c12a4b578366 0x2d6e080833096b3))))) (q (q (q (q (w 0xdf41894b5d810a 0x2d86228856a96bf 0xfba5b1c61d0b89 0xdcc18b43ef888e) (w 0x26ac41184be96cb 0x2d45aa482387ee 0x2d9e034816e96ab 0xfb25b4c20504a9)) (q (w 0x2dae25584a9088a 0x2db629485210851 0x120c5b7c7f70631 0x2dce35786c896e3) (w 0x12d25bac8a10991 0x2dde29e88730cb6 0x2de61e483cf0ff5 0x2dee1ba813b02e1))) (q (q (w 0x15c25bec4590add 0x13225bfc459036a 0x170a5c0c4870206 0x9425c1c5a10452) (w 0x212029c09f00a6 0x176c560409f931e 0x263e117832e84a3 0x942023c5e7008d)) (q (w 0x1e4a128c22f0d36 0x51a3c9c00d0012 0xd24054844f02c2 0x7c147828d0526) (w 0x5860338009004e 0x2a22146c3cf0b51 0xf74255428f81d2 0xd2e137834a8527)))) (q (q (q (w 0x42a544c09d00a9 0x82418c410b9656 0x3740cb81229583 0x270626e89c0970b) (w 0xa7a5c3c13b001d 0x4ac0b1834304ae 0x2d1e3588b469713 0x2e0258ec5dd1639)) (q (w 0x1a7447c4b818d3a 0x516243814491f3 0x14ca5c5c6130a65 0x166447f45338b32) (w 0x2c3634a8b0c91ff 0x2ca5c6c69712b9 0xbdc54a40b38602 0x2c3e2ec8b0e952b))) (q (q (w 0x2c52457c693115d 0x13544554b158c2e 0x11e02388c69157 0xc623bbc6170eed) (w 0xdd455548c78cfa 0x2e3e1af8af29557 0x12a2574c68115d1 0x1a4453b4b918d02)) (q (w 0x2b3e3488ace94ef 0x2dda3f8c6910fe1 0x1a3c2a54b778d1a 0x208e34c88228a97) (w 0x22aa059c0bd0165 0xd449248ab8d3a 0xf7426d8846806b 0x290e33c8a42908f))))))))) (q (q (q (q (q (q (q (q (w 0x9bc30886230c05 0x289610d8a249727 0x2d1a54ec68f1539 0x174c1244b958ce2) (w 0x16840fb8944972f 0x2516107800e83ef 0x131c0dc4b9983fa 0x2e6e3078428898f)) (q (w 0x2ccc11c4b9d8c26 0x170433a85a110a6 0x462599c6930b8a 0x1c540794b9f8072) (w 0x7344a14ba18e06 0x121c4b1494386e6 0x2e8e09f834892c7 0x99c14d4ba58d66))) (q (q (w 0x2ea630785b0974f 0x1ac4139c273068d 0x2eb601981189757 0xadc35d4baf8362) (w 0x1b41514bb18d7e 0x2d061e58b409767 0x191a5dac777053d 0x27725dbc64d0886)) (q (w 0x33444349dd817a 0x2eee06784969773 0x21e25dec99d061d 0x21e61ba813f0d66) (w 0x283c5dfc0d11101 0xec4188830b05a2 0x20ba5e0c35f076e 0xe5c4e2482f884a)))) (q (q (q (w 0x249601b8924938b 0x2ed25e1c2db1769 0x21e44cb807104d6 0xd1409c82db06ea) (w 0x7da43cc26b06ea 0x10d43a741f78452 0x287e50f8a0e932f 0x2ed633086530649)) (q (w 0x1a6c5e2c235065d 0xcac32b8322978f 0xb6c30b829e8647 0x21409c8b108657) (w 0x27125e4c8790016 0xb3c37f49c585fa 0x186a5e5c763058e 0x1a044f44bcd84fe))) (q (q (w 0x2f3e101831293d3 0x5a25d9c2051765 0x6d43764bd18522 0x27564ea85ca97a7) (w 0x2f5633f8211125d 0x1b9a5ebc8810615 0x201a5ecc0311102 0xe0453c480786be)) (q (w 0x2f7634e88e297b7 0x247a199c0f70665 0x7cc11c491f834e 0x2f862ca81ec97bf) (w 0x8545f1c483001d 0x5445234be58402 0x2c9e5938224948f 0x227a5dfcbbf0621))))) (q (q (q (q (w 0x72c1dc4be78a7a 0x55c0a8856c97d3 0x2fb6340831a97d7 0xc5a5f7c6e50651) (w 0x1bac3a54bf186fa 0x2fce39e83668e97 0x10525fac02707d9 0xe041d74bf7878a)) (q (w 0x23725fdc35317f3 0x33c1874bfd8796 0x1e8a600c65717ff 0x300e3f18b6d96da) (w 0x10be2b6842f0add 0x2e4a602c3dd094d 0x301e35887b90b3e 0x300a604c6150f71))) (q (q (w 0x9343f24c0b884e 0x1fba3ecc7d90fbe 0x1ac45c947e5899a 0x13fc33d4b938b3e) (w 0x8340238052981b 0xfb2023c5db0b32 0x2d2c3d140538042 0x84c1f385b2981f)) (q (w 0x21a43ea43e78c32 0x304645084c28c33 0x5a40b984fb0291 0x166430a888a9827) (w 0x1f9623f87e4982b 0x204610385991021 0x10a2083c107097d 0x189c2e14c178d56)))) (q (q (q (w 0x306e0f782389833 0x1f8a60ec1830231 0x1eb43ee87eb049a 0x307e3158084849b) (w 0x308636586c90aba 0xc3a611c6870fd9 0xf7c2534c258cae 0x30a660184a8984f)) (q (w 0x2c7423f84cd018e 0x1a2424587e7184a 0x1f9c2ee8936984b 0x308c3448c250cd6) (w 0xcc406e8118926f 0x30ae3ee8c258072 0x24dc34586850f96 0x1eb43ea87e90366))) (q (q (w 0x24dc60087e2926f 0xfc42288408926f 0x189c2eb894b0c8a 0x30be1fc894a985b) (w 0x2e3c33486ab1851 0x11fc2658627161a 0x24dc61187e30fce 0x1a243f34c298d12)) (q (w 0x17741fb88ae9863 0x308c49b86d31862 0x1f6661787d8915f 0x2c343568b9d1859) (w 0x1f7431385d50072 0x1a2424587d90da6 0x122c61188af049a 0x259a3ecc9371852)))))) (q (q (q (q (q (w 0x1f643ea48af89a2 0x11ac4ad47d98f5a 0x1774599493785e6 0x259e36a83f70c4e) (w 0x214a586c59d0cf5 0x1f643e586d50c4e 0x10a2429cc230d16 0x116c2b54b3387c6)) (q (w 0x52c60184ac9853 0x1ab433b86691666 0x30b661188530d56 0x1b3425e89f30b95) (w 0x12a436a86270072 0x1fac46885d10fba 0x1a143f384291806 0x19a433a86890fb2))) (q (q (w 0x214c35686ab0cee 0x214e616814b1846 0x23462ea85d10fb5 0x247c01c89670fb9) (w 0x1f643f487e70f46 0x1f8c61188530d12 0x21ec3f348539802 0x259e36b8689123f)) (q (w 0x2ccc26585230949 0x1ab43f187e70852 0x259c33486770d56 0x16ec19a44a58d12) (w 0x10fc0428863020a 0x1e8a221c4630886 0x1ca4293830d06b2 0x1b3431888150886)))) (q (q (q (w 0x1f9c3e884290aaa 0x1abc35586ad0f96 0x129406789670cd2 0x1a243458c230dae) (w 0x242a221c6570d0a 0x22bc12644638996 0x18c4214881508c6 0x2d4436686770d56)) (q (w 0x1a243f3855510f6 0x1a142218c230dae 0x9363d688530fb2 0x19ea221cb330b69) (w 0x103c25644638b32 0x263c126440f8952 0x93634587cb0d0a 0xd463ea83510fa1))) (q (q (w 0x902252c1c90ed1 0xfbc32445bb925a 0x18c6025808487df 0x2cca32bc0410251) (w 0x89c432472992a2 0x1f6611a85c6844f 0x205a053c0a70c8d 0x21240ac2eb0392)) (q (w 0x3f44df48178392 0x2c1a429c1230252 0x845b548658bbe 0x114420548af8956) (w 0x7540e180849217 0xfa4109878892cf 0x26fe222852a8f13 0x1b42583c6af1549))))) (q (q (q (q (w 0x1022600c6ad0ab6 0xfa425544098e0e 0x30b6117832c9847 0xcb240ac8150ed1) (w 0x9343cc4c2f846e 0x308e33e8c22849b 0x30c602081c90241 0x5ca619c5090ad9)) (q (w 0x238c3f34c3580d6 0x934344868511c7 0x1ee41bd87a2849b 0x1a2c12687ca8d0b) (w 0x133c56a800e849b 0x227401d4ad581fe 0x4ec05b489d880e 0x7c0138414986f))) (q (q (w 0x1f662d087d8882b 0x121c0818c11016d 0xc641048b6a9823 0xd7c1884c398d02) (w 0x224661788909877 0xcc2442c0f71109 0x4741984c3d81ee 0x2ec43a786ba987f)) (q (w 0x310e41587a29883 0x137a622c041001d 0x1f12623c48b17ba 0x6842b64c4986a2) (w 0xf361e684949897 0x1c6e1e5871b11d1 0x23a62c9859513f9 0x27f62d4871b13e2)))) (q (q (q (w 0x27f2434c8690f89 0x6d45ec49fd8796 0x243418585bb0342 0xd3c1ba87b90596) (w 0x1f3e45487ce97b3 0x300a3e1ca070f85 0x30fc0b94c4d980e 0x21e4007806d189a)) (q (w 0x1f8c434835d110a 0x10a2626c14b0d36 0x148424f8b4715ae 0x10a2251c4a30a52) (w 0x1acc256800f07ca 0x225c3b486770d62 0x225e4428879127e 0x5cc02c899110dd))) (q (q (w 0xbe40cb81a1036a 0x1ee4165830b076e 0x26a43f184a3112e 0x1fb419b869b189a) (w 0x225a251cc470f5a 0x225e43483a71866 0x1f42251c4a30f89 0x133c56bc7e7140e)) (q (w 0x1f0a619c7ed0f9e 0x1f1c3de87c1099e 0x14f44aa47c39866 0x26a43ee87e717b2) (w 0x1a6c1858663069e 0x1f8c26787ad069e 0x1f0c25187c50fda 0xb2c12144a3988e))))))) (q (q (q (q (q (q (w 0x283c16483b48f87 0x144c38d47c78dce 0x2f660d6890c92ab 0x1e8a5dfcbbf0615) (w 0x6b45e04c339662 0x1fb43d687a31783 0x2a62251c4a30f8a 0x1a8435183f3085a)) (q (w 0x21cc5bb88f30ad6 0x14f456f4b778a7a 0x3bc058830c988f 0xe4455840ef95d6) (w 0x313647d8a869563 0x1f8c3f38c4f8a7a 0x136c26a869b0fda 0x17b42d344a38946))) (q (q (w 0xb444834c518b26 0x10bc285876298a7 0x6a43734c558ada 0xb445074c578336) (w 0x316662b83b70762 0x128e3ea84a30fd1 0x1e3c28d841f0c41 0x198c185476f8ede)) (q (w 0x6ae0d58b7c98b7 0x9825bec0ad01b5 0xd042c983831322 0x128a1a0c665067e) (w 0x2d9456b44a3964a 0x14f43f349918d02 0x311262fc6c118bb 0x47c1b98891187a)))) (q (q (q (w 0x1ee2448c69b187e 0x30fe3d687d114de 0x264426f4c4586fa 0x1d2a4c8cbdd0946) (w 0x1f841f98be10022 0x12ec331847b001e 0x1f9c29e84b7150e 0x224406e834704ae)) (q (w 0x2d9461e86690cfe 0x8d410d869b06e6 0x26441fd84db15ae 0x1fb459184a317ba) (w 0x1e8a3a5c7d50fd2 0xc4a448c3b1035a 0x2f9c3f14991869e 0x2f643dc4be78fce))) (q (q (w 0x31861a783710f46 0x2b5a631c53d150d 0x2f9c340831718c2 0x128c4db80dd0f5a) (w 0x1fa43f68bdd0e96 0x80452544a38faa 0x1a6c4c784a28e97 0xd7416583ae8947)) (q (w 0x31863898a0e9497 0x10bc2b782d11419 0xaec1a34c65876a 0xb3c1db4c67865a) (w 0x10bc164874e98d3 0xd845ec4c6b876a 0x23604684c697b3 0x24344d483910492))))) (q (q (q (q (w 0x31b61ae82cb1496 0xbb2637c1bd02d1 0x2c2c1244c718a26 0xec416884c698e7) (w 0x2540db4c75875e 0x31e606e889e98ef 0x185463dc2db0545 0x238c34e87e698fb)) (q (w 0xebc1be8ab691c7 0x31fe4d787e2956f 0x1a945114c81869e 0x320e1c387d09447) (w 0x205a642cc0f1121 0x72408f4817837a 0x6f40424c878092 0x322e33383309913))) (q (q (w 0x1a045b74c8d96ca 0x82c33f8318991f 0x321e6438c889923 0xebc04982c7098d) (w 0xd744864c898762 0x325648687ac9927 0xd2264bc8a90fa1 0x14e45354c99968e)) (q (w 0x326e16886e694d7 0x16ec4bac19712e9 0x9222ddc2cb1926 0x19f4149497592ea) (w 0x327604b856e8527 0x2cd264fc3611219 0x14f425b4ca1886e 0x319c04e80849947)))) (q (q (q (w 0x323204ec1250246 0x2b5a633cc4301ba 0xd741884ad797ba 0x27642c809c991b) (w 0x316242cc2cd18e5 0xd7c5df8c599352 0x31be09c8c6e98e7 0x3c0368c31010a)) (q (w 0xd3c4348879194b 0xdd46524ca7985e 0x329661787b910f2 0x3292654c1bd02e5) (w 0x1a7407f8c110b76 0x1e8c3e287e70946 0xc2c06e8acc9823 0x14f443487b90b76))) (q (q (w 0x19dc25289348b77 0xdd4653813b016e 0x19dc0438768894b 0x4ec38a80b70e06) (w 0x43444f8ca501de 0x1f8c13f853d063a 0x3be2528ab11352 0x9fc07788851949)) (q (w 0x21cc44b87e281df 0x2a1c25b865b18b6 0x16ec1ba80ef01ba 0x128c3e2869b0a7a) (w 0x1f12077c7a31822 0x3be07784a59782 0x2d9406e86690139 0x14f4621889f06e6)))))) (q (q (q (q (q (w 0x1a045b287a2813b 0x274442c7e30b77 0x1ee204ecbdd0fce 0x243418b889786e2) (w 0x14f46218c81106e 0x2740a581ad0fce 0x27625180ef17ba 0x2b5a077c7cf0f81)) (q (w 0x23ca04ec7ad013a 0x1f52251c47307fa 0x2c2c123409d813a 0x24d60c184b68f9f) (w 0x106204ec09d0fd1 0x11c425a4acd88d6 0x25fc02183ea95af 0x81c2f28867162a))) (q (q (w 0x2f0607b812490cf 0x2b32608cc3d001d 0x30cc3f14acd8bd2 0x310e0de81229867) (w 0xcc204ecb250139 0xf840074c5b81f6 0x82c5f18b6a9903 0x10c340831903f2)) (q (w 0x2f046474ca5809e 0x2743f64bc1994a 0xbe417d8ae6813b 0x36a573c30b0622) (w 0x12aa653c2f905f6 0x1f2a655cb6b004e 0x121c61b4cad871a 0x121c5ba80b6986f)))) (q (q (q (w 0x32be3a5831a96eb 0x4ec5528677016d 0x32ce10f874e9963 0xed450582d10dfd) (w 0x14442b486bd0ec6 0x16a438d86590b26 0x32d62a085390796 0x32de3db83cb0f65)) (q (w 0x32d42d4865914c1 0x23443db87b3196e 0xc9c05684968f67 0x1ede3708a7d08ee) (w 0x32d639d87650c41 0x19643f589fb0fb9 0x26fa4fdc8d114c2 0x5cc0b4802909f6))) (q (q (w 0x21e4007402980da 0x1a943e88c37137f 0x159c38d4cb794c2 0x221a65cc3cb080a) (w 0x1bcc01e8cbb802a 0x6840da821f0dce 0x17441da82430492 0x32fe1e985a8997b)) (q (w 0x298436086a113b1 0x330e65c87ea9983 0x1f42622c3731889 0x331e3dc8cc586a6) (w 0x2ddc3a385110ec5 0x21cc1f986a10d46 0x3ac3724b77988e 0x88a664c325064e))))) (q (q (q (q (w 0x1d4435e82b50e42 0x19642c98595176a 0x1c6c2d484390a16 0x1af2665c3cb0b5a) (w 0x142c32c8bb51966 0x28d438d85a90a22 0x87c3104cb38796 0x32760498c9c999b)) (q (w 0x171c2e081ef14a1 0x3ac1e987fc94a3 0x196435083270b52 0x1b0435e85430cba) (w 0x333e21c85ac8ffb 0x3c2668c3d111e6 0x1b9c3db87130002 0x1ede5bf8a330dfe))) (q (q (w 0x362669c42d0929 0x3a003c0070e1e 0x218c47f8027186e 0x21e43f58c090bae) (w 0xd4443480dd13fa 0x1f743678a4b0b92 0x2743e584df0f8a 0x1c6c47485a88e1f)) (q (w 0x31f2474c3cb10aa 0x3c109806d1952 0x21e43db8c370a12 0x21a406e821f043a) (w 0x1b3c2e4884f06a2 0xd3c258810d0fba 0x1c3c34187c50d9e 0x1a0e04e87cb09be)))) (q (q (q (w 0x1a0c387c5d50fb9 0x2ddc3f346838fc6 0x33024fec4d507f6 0x1fcc632821f036a) (w 0x298435086a3109e 0x1f243e087df0a7a 0x1a0c1fd84d513fa 0x2ada341c7d5013a)) (q (w 0x1faa3e4caa7069e 0x330c65b4ab79966 0x1f2407c8b7507e2 0x3c189820f0d32) (w 0x2adc3d9820f03fa 0x1f7418987c911a2 0x137c3f187cb188a 0x30da3d9c7e313fa))) (q (q (w 0x1ecc34147c981f2 0x1f5404e8cad013a 0x15b463b856a8d07 0x1fa434187ac8f67) (w 0x27f601283ec8d07 0x31aa55bc4cf0fcd 0x2dd610f8cc1036a 0x1b0435086a3064a)) (q (w 0xe343f988731132 0x1f2c55b8c378a7a 0x1a0c04e87ad18ef 0x1af2341c7e90faa) (w 0x1a8c63245b98b72 0x31961c68a610d42 0x17544aa8a3d0fd5 0x14f43f384d50fba)))))))) (q (q (q (q (q (q (q (w 0xd843f187b91056 0x1e8c65684a51122 0x2f4a341c683013a 0x1a0c3d648918342) (w 0x255606a89148d07 0xeba341c6830fa9 0xed25e9c2cb06c2 0x1fa2654c2d10352)) (q (w 0x31ac36046838d06 0xe3453086a10d46 0x31dc3414c6b8a7a 0x1a0e3ea87ad013a) (w 0x1fa263bc2b51981 0x108430646838d06 0x32b604e87ca8843 0xeac372854118c9))) (q (q (w 0x32f406180d705a2 0x1f6c367884f10aa 0x3a3dfc38d0f7e 0x2b406d88790022) (w 0x1f2442a821d0f6a 0x3bc54e884f1496 0x3be1c6810d0f82 0x1ed64bd88a10691)) (q (w 0x1af429a861d13a9 0xc9c10d865d1132 0x31f24eac6990646 0x48c0368213037a) (w 0x37443c87c9001e 0x1b3c54e87b906a2 0x1b3c1a7838d1496 0x23a43f54c658f8a)))) (q (q (q (w 0x1efe46887bf0f8a 0x275406e8c431265 0x1a0c3df869907ee 0x3194077810d071a) (w 0x3be3d68cad0d06 0x2dd23dfc5110e9d 0x213c36086a10d46 0x1f0429e87f310e6)) (q (w 0x31aa3e0c38d0fbe 0x1f9c29e8a87170a 0x3bc65686830f82 0x1b0415a87be8f83) (w 0x1a84351884f0946 0x1e9429e8b7714c2 0x3bc3e087a90f56 0x1ec2077ccad071a))) (q (q (w 0xf323d2c9c50f86 0x1bfc1938a7d0cc6 0x10221e6cb7f0f6e 0x159c1da82d1047a) (w 0x87c10e83cd0ad2 0x102606e89d4879b 0x1a641fb892310b5 0xc9c30e821b01ba)) (q (w 0xe3444c86c1064a 0xfdc204897a8f57 0x19fc3e48cae8f63 0x1f065518a608f6f) (w 0x17541e68aa90f49 0x1f043ee8541071a 0x1e96258810d0f6e 0x1e943d585350f61))))) (q (q (q (q (w 0x1ed44fd47a5871a 0x226434f832701ba 0x1c0a3d5c38d14c2 0x1c541f889251416) (w 0x37435e80f10982 0xc94191865d0602 0x14d41c684b1079a 0x1ec446887dd0a82)) (q (w 0xe343d583cd8a6a 0x1f023d5c7a5021a 0x31143d287ab079a 0x32b41c68683021a) (w 0x17b45bc40ef81de 0xc044ce86bd0b52 0xf3632e866105fe 0xed2077c0ef0fc5))) (q (q (w 0x1eb23d2c1b5059e 0x1efc25140ef81de 0x1afc35186a116ee 0x22643f381750d82) (w 0x32b43f18c5d071a 0x3be3d187ad01de 0x116c1e884311499 0x128e25280ee82eb)) (q (w 0x1fac2e88cb902e9 0x1bb43b08707147a 0x1ee416485410a7a 0x32a41da882b0ae2) (w 0xe340d68513193e 0x3bc65684a30fc6 0x128e04b82d282eb 0xab43d5ca8d0649)))) (q (q (q (w 0x150425187b58552 0xec4415857106c2 0x1ea41c68513076a 0x3bc0d681750f4e) (w 0x2552077c7d5013a 0xd2c21441758a26 0x8745be47a78276 0x2d1c40284288f7f)) (q (w 0x11dc07847c3801e 0x4406d47df88e6 0x2bec00780ad043a 0x31243e48879153a) (w 0x4343dc86cf10aa 0xe3452583070916 0xc1c3e584a50f46 0x129604e80ef0f5a))) (q (q (w 0x3b457d8b7518bd 0x29842e486a10d46 0x1f2c1c687e70a7a 0x129604e84a50f5a) (w 0x1eda427c4310841 0x29bc3e847b786e6 0x1edc51e8c3e91a3 0x216c1fb84088f6f)) (q (w 0xdcc5f68cab0813 0x23a623f8681071a 0x30fc1be820f17d9 0xe34474840916d6) (w 0x1e8c3db847f0d02 0xf343f544098f8a 0x327c3dc8a3d064e 0xfdc06e87dd0baa)))))) (q (q (q (q (q (w 0x139427a84bf0986 0x12ac41784450852 0x1f1434086990952 0xe34204814b035a) (w 0x1a0c04e847f0f96 0x3be3d680ef094a 0x32a4076821f13b1 0x1bb2204c327064a)) (q (w 0x18843a7878f08ae 0x1b042b782b508af 0x1a8435183250fe6 0x14f41c68a610cba) (w 0x1f2c61b87e6894b 0x1f5404e80ef0f5a 0x1a0e55f86be81df 0x1ede16589750769))) (q (q (w 0x1a9444a8abf14c1 0x23a65cc831a905f 0x3bc3f449238cda 0x24ce1ae830a81df) (w 0x244e48980d717ad 0x14442b48ad90d7d 0xb1c16786e71226 0xd7455883af0762)) (q (w 0x6b41b083b09227 0xb5e16b8ba692eb 0x26c208ec11d190e 0x332a4bdc48701f2) (w 0x81412749d58b9e 0x6c2dc424f8086 0x1c2c38180d9056a 0x2b407887110e2a)))) (q (q (q (w 0x1c5415a870281e3 0x125c32d87df0d7a 0xe345bb40f181e2 0xed404b85708b73) (w 0x1d3c360470b836a 0x6d463b49fb8a22 0x298625287f30d82 0x128a551c38d0a7a)) (q (w 0xab42514ab18552 0x312a251c3b50ae2 0xf4c0034abf8a82 0x198c17f8497092a) (w 0xc940788326800f 0x14f45518adc81e3 0x2ac42b84aa3871a 0xc9407881ad076a))) (q (q (w 0x25d41c6870b157e 0x2a8c55f870b01e2 0x173c38d40f1871a 0x2141618ba69563) (w 0x2b760cb81bd076a 0x26fa5bac2050051 0x244c3dc49bf8f92 0x2dd44df4913871a)) (q (w 0x2dd63d18913192e 0x137c1fd85b90fcd 0x81408e8b7489bf 0x325c4df804300da) (w 0x4763d1891309be 0xe343ee89d50fd5 0xc4c3e2820b0476 0x2f3c3e245b98f8a))))) (q (q (q (q (w 0x137c26a85b893ab 0x4763ea87cb023a 0xe341d883610f71 0x2b8c4ea44df835a) (w 0x1f5426f838d035a 0x3a08ec11d0f96 0x4940fc820901f2 0x1f14027831309bf)) (q (w 0xa22dcc9130b72 0x1b41028c3115ba 0x2a744df80dd0086 0x27541c68c85192e) (w 0x1f9a014c7cb0b72 0x4743e580291546 0xa6077809d0faa 0x30cc4898375192d))) (q (q (w 0x15a4078411d8f96 0xdcc3e887c105fa 0xe341d881ad0f46 0x4741a787cb0f8a) (w 0x2743ea810d0476 0xa63f1802901de 0x14f41c68a6115f5 0x476652812881e3)) (q (w 0x16e618c820b1871 0x16e2489c18f0ac1 0x1f9a2dccc8f0906 0x133c078c7cb01e2) (w 0x302c0b849bf8f8a 0x4844d888a11226 0x10c0368a9d01ba 0xd4443c87c9001e)))) (q (q (q (w 0xd3c1af8c0f0c32 0x1f2c367847f0916 0xa404e89bf01de 0x3c43e248a18f8a) (w 0x323a078c09d1142 0x59c29784f512f6 0x12a408e8445135e 0x1a04267847f0956)) (q (w 0x59e3408b70823b 0x1f02450c34f135d 0x12940d687a316ca 0x1a043e587e70a7a) (w 0x3bc04e80f1023a 0x2c22014c7d50052 0x28b4263409d8436 0x3be1d88093055a))) (q (q (w 0xfca014c0290fd1 0x2efc64d40f18e8e 0xdc372411d876e 0x1f06078894e894b) (w 0xf7445e8be50955 0x25ee10a83129227 0x4ec00387ff016d 0xa43f640078156)) (q (w 0x2ad45e58af88053 0x2d0c06187968fff 0x16b42d3801b13ce 0x333a4dfc5d1177a) (w 0x14e435f49d5886a 0x17b43a84a618d46 0x2c2a55ac6bd1547 0x1c4401f80771462))))))) (q (q (q (q (q (q (w 0x23741e986e10de2 0x198c17c82fb17fa 0x28c6350876280ef 0xffc2b78c471421) (w 0x1c443a183d70802 0x237400b86e10dba 0xf5e33182f905f6 0xb44408a0f1569)) (q (w 0xf5c03b89bf0066 0x260418785110cba 0x6cc08d88ed10aa 0x1e643f480cf143a) (w 0x127203bc7e30052 0x11dc09943d787a2 0xb408d43ff88ea 0x1da41758818937f))) (q (q (w 0x11f433248198cea 0x2c2c08c447d9102 0x2ad61e988809423 0x1d821b3c73906cd) (w 0x100422d803f0dea 0x15c408d809114ca 0x1d8461446f5893a 0x1f5239cc6ed13ca)) (q (w 0x5c37a407780ee 0x273237ac83f0236 0x46412280f3019a 0x102a4e6ca2f0236) (w 0xe42ea8b570926 0x3cc57f811495bb 0x4cc4ed82fd0606 0x29ac4f285f3145e)))) (q (q (q (w 0x1b9c38986ff0a7a 0x6cc2a087030e32 0xb2c5cb49db8d7a 0x1bf4350861e945f) (w 0x116c3ad87590ec6 0x2b8e2e9871a8c3f 0x1a8c1b4873d0ead 0x115a57cc6a50d42)) (q (w 0x125432d86bd055a 0x29ac30f841d085a 0x6cc1da8571157e 0x207408d4b098e16) (w 0x16ae2d5849307a6 0x207632d8cd315f1 0x2dc630f841d08ad 0x27dc1b485f31399))) (q (q (w 0x1c945b880390baa 0xab43e386ff0e26 0xec440e86bd0946 0x2afc3858a6b076a) (w 0x6cc2b6853d0ae2 0x46c200861e8947 0x1c2c064883f14ca 0x29ac2518abf0ae2)) (q (w 0x27944fd44a38366 0x173c2d5461f8a22 0x164c35f85a70a82 0x116a2d5c61f0d42) (w 0x1bb43b082d30072 0x198c32f81ec8c3f 0x10742168263092a 0x2bfc169861f047a))))) (q (q (q (q (w 0xda44768119076e 0x1c4c39d872b01e6 0x283c381807d0dfe 0xe3c1c88387071a) (w 0x15b429e857113ba 0x1c9438842638366 0x4641db80f306d2 0xe341318091012e)) (q (w 0x15c44ee8391070e 0x98e0d9856d0a7a 0x46c079809118c1 0x14f413180c9022a) (w 0x6cc4ee856d0ae2 0x1992131c391071a 0x20c457f85f303d6 0x187c35d85d5048a))) (q (q (w 0x142c288856708b6 0x123c37687610dfe 0x4e0098ae0891f 0x159e12082b513b1) (w 0x44c30fca731231 0x196c35086a30ace 0x2be22b3c6bf0d82 0x15c2388c4a30a22)) (q (w 0x14444ed472b8862 0x1c0c39d84a306d2 0xb2438886bf0a82 0x1c464058ac505a2) (w 0x1eb438885130945 0x1eb41658ac48947 0x1dc3cc84a30e23 0x2bdc56c44a38052)))) (q (q (q (w 0x19bc496481d95f2 0x2ebc3b4824101ba 0x1cec38180870066 0x116a48cc3a506d2) (w 0x123e288848f11ca 0x8442f188191025 0x8463dc87eb1812 0x23b433280b101e5)) (q (w 0x164c2d48493091a 0x1f7429e82110ba2 0x1d842478add0ade 0x283c41886ed0e26) (w 0x207448c8af7076e 0x1f2c3e885110a16 0xe343dc87a304c6 0x6cc1c78391070e))) (q (q (w 0x3cc5cf845a8163 0x283c37687130ec2 0x3ce1c78391071a 0x1eb4058851304c5) (w 0xa2412b83468163 0x10ac2188433168e 0x15c42b6853d01e6 0x3ce16581b313ba)) (q (w 0x84601c85d50491 0x80400781031961 0x1f2c3f58313042a 0x98c2e88a3484c7) (w 0x116c2b7853d0fce 0x1d84079851113f2 0x6cc1c783910dda 0x3ce1c683870fa2)))))) (q (q (q (q (q (w 0x86c131c69b0669 0x2ebc12080dd0513 0x1e8c10880f30066 0x1f2c1db834f06c2) (w 0x1eb416581b3071a 0x1f1425187990162 0x2642058c02900ee 0x1ee41d880f38406)) (q (w 0x1faa219c7990366 0xd3c5848ab11202 0x1faa247c1b30762 0xa0c24789010b56) (w 0x1e941da8a6b058e 0x1e640d983b1069e 0xc4a219c23b0866 0x32410487a306e6))) (q (q (w 0x37408188ed001e 0x123e34e833111b2 0x1f9c5f3853d18cd 0x1e643e587d1091e) (w 0x2c4219838d070e 0x1de01480770f8a 0x26fa058c21318f9 0x121c4914433819a)) (q (w 0xe8c24580768947 0x941f540778d6a 0xfae377803e804b 0x1af22d5c2011105) (w 0x1bfa34ec9c5144a 0xab41694761835e 0x1de03b87e89033 0x207607b8c8b062d)))) (q (q (q (w 0x4d2441c8970fa1 0x2d7a278c4f108ee 0x17a441e49198406 0x6a416783b2907b) (w 0xf4424a43b386c2 0x1e40dc49238a2e 0x49c115881e80f3 0x6e60248128824f)) (q (w 0x4a2115c69913ad 0x4dc05b481f839a 0x149c0b941018202 0xec40bd8c74925b) (w 0x1ac421449bf9352 0x147c29387a78f4e 0x2d1c5d18428939b 0x4ec4e6816c93af))) (q (q (w 0x5be3fc816e93b7 0x277619e81e90445 0x1f724fbc19d1429 0x5ec26349fb9356) (w 0x24be107892e942b 0x2ae2020c0410151 0x1d82512c5a90be2 0x26fc35f4761833a)) (q (w 0x275c29388de94cb 0x1e8c1b9898511bf 0x2ae647987e694e7 0x1ee44c3837511bd) (w 0x1e6463688df839a 0xc3a55fc7a30aca 0xe9c50784331102 0x2afc06788c314f6))))) (q (q (q (q (w 0x196c30f4ac598e6 0x207a30fc6a10d46 0x3744a7481f809e 0x28e451b883095bb) (w 0x2b8644b8312946f 0x207a584c7b90406 0x32408a481f89ba 0x29f41934b71834a)) (q (w 0x2dde0d483b696eb 0xc325bec1050109 0x197c24d430d85f6 0x2dfe15d8bde8937) (w 0x2f3a4fec44913f9 0x122c6054b8586ee 0x1f6634d87d8972f 0x31225cfc6951801))) (q (q (w 0x19fc2d54ba38746 0x172612685c88b57 0x20425d3c5d71829 0x133441648118bae) (w 0x1e9e1ba87a6905b 0x2b42026c04d1599 0xdd44e64acd89b6 0x24a61268928939b)) (q (w 0x276a346c68d188d 0x1a5c61049db86ea 0x2b5623f8ad49797 0x4a231c69b08c5) (w 0x19f448940138112 0x244e0738b048113 0x1ec20b2c1651711 0x1fc0b047b18d1e)))) (q (q (q (w 0x2c163488cc882c3 0x118a08ec35f0239 0x1a042dc4b898cfa 0x268e2e789a28b73) (w 0x28520b0c42302c1 0x28561d883af0126 0x6040be8899064d 0x1a944ee89c497bf)) (q (w 0x197419349dd85fa 0x131c5f2c177145a 0xe401989f497cf 0xb9a5f6c94f0232) (w 0xfa546c68f151a 0x2bc5d046f38de6 0x3fc3cc4bfd82fa 0x17d444d4c018fce))) (q (q (w 0x2e622fac6bd0c42 0x225c189881d903a 0xdcc3d14c0b8f72 0x30865b287d0982b) (w 0xd3c5534c298f46 0x2a6e54d82429863 0x17446058c338596 0x85418c4c378d36)) (q (w 0x3dc11a800f1873 0x1a6c33f8331065e 0xc1465f86e2987f 0x1e342fa86610606) (w 0xec462c819b00fa 0x1a941aa8a3f1952 0x174461b87d1070e 0xc163438c3f0fd6)))))))))) (q (q (q (q (w 0x25122fac5d11865 0x17d43dc887913b6 0xdcc33f83130fd6 0x1dc3d181cd16ca) (w 0x20745af45f58d0e 0x29bc53287b9069e 0x17d43e883870d4a 0x159434d83050f46)) (q (w 0xc163cc868700ee 0x17d6027804316d5 0x148629485210f4d 0x287a252c0310949) (w 0xbec59c481d871e 0x1c7c39386e104ca 0x93415781e9044a 0x1141f089c0844b))) (q (q (w 0x9c00742658bc6 0x23fc2d787d9004f 0x2dda38fc5990bae 0x714596494585a2) (w 0x29962f38a62943f 0x101a596c59b1751 0x185c54f4b5f879e 0x2c0c1734a9f88c2)) (q (w 0x2d965cc87b89607 0x1a0e35286831129 0x23525bbc48316d5 0x2ea65d289d70eee) (w 0x2c0a34ec68f0d39 0x1acc5994b0381d2 0x30fe359867a986f 0x1172621c6130b5d)))) (q (q (w 0x5ba622c6fd0eb2 0x25420b7c26700e2 0x184c2d949518d62 0x312617e82e6988f) (w 0xdc61b983710f35 0xdc43ce83750f5d 0x1e6e33c8b9086e3 0x284028801f14c5)) (q (w 0x2861ee84170826 0x2b3a3d7c3d90851 0x2c943d64a638a7a 0x1f2c625c305159f) (w 0x217a62fc38d0fc6 0x85f809e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117522257818525302825),(3,19184294323365916799033424830486401900391885406232),(9,2804112281281264459785),(14,3136275280045185146885),(18,954875284611965069),(19,108312969625746),(20,1144037463540572278),(26,3837359656632313913361),(32,62870636594534725597626501),(35,73752924506090983979679890),(38,972888033719558289),(41,1026932878649893001),(59,1008876143438897217),(60,87046200998802779254521880),(61,999917328870744214),(62,222654191878160),(68,1031443076219478197),(70,29015916919841163728584713),(78,1044928031409709095),(79,118209782333584),(80,574473397201542202150809305240),(81,97318457319582),(83,9445804952208547651729),(88,8449455557607280443525),(89,382836206641291283),(109,25388696716618210033680388),(111,382823562593116179),(119,172883715516371644342692574816658753028120),(120,26307264583),(121,99517413531709),(122,959369535638675603),(128,945856537733341331),(131,4990007617582793537179848369430674),(133,65289890285392778077814920),(136,3837107435808707764245),(142,19647000130797662296588317),(147,557138306424949844814251344008),(162,8302025745498272915603),(166,1153061709118423223),(174,125236539970805682994354307221482377445380),(176,5071117445933608440931238286598277),(178,39216708723984610932953954258514305074),(179,117112149811369),(183,4564086916403296485998796700098714),(186,53332018634781),(191,3837377677627759173657),(197,1126003273486311583),(204,8117522257819062239384),(213,436900845800628241),(219,19344510362924130330935312),(220,972870438983245969),(221,29016581061176261829951504),(239,1008911880453062808),(242,8560262145931734204566),(251,102815948415139),(262,125905424130194),(264,40135395975193),(268,1026915284316102803),(274,2576108680696581446011149353279492),(275,8560320675132556468360),(277,8781695136259584483529),(294,974901),(295,70124191570778093304094853),(296,125907370434729),(305,12282282134),(306,1031448023216103557),(310,8670816488142069334179),(313,1126029112076886191),(318,128655344099495),(323,663553996715348162934523166724),(324,12282150951),(326,468429893161000965),(327,3579060193705750372372),(329,1031443076219551945),(338,1099008066820055204),(361,1807988108998335512592),(363,56826413392396192471875724),(364,106114751766686),(365,11879686302),(366,106114751733918),(367,11879653534),(371,391847256133091353),(374,414379000178581533),(376,128654404575399),(386,55315034540727853883138072),(390,32988905766931),(394,125906699329699),(401,34088551759894),(405,7564011842070027419788),(409,1107986124788408467),(412,1837536273637007380),(416,11145265866102550199589576959313884792795395473424),(421,9224430486133851660442),(424,105565599014965),(435,14610109570293113913372),(440,851283137400242204),(457,1783460091014864912),(464,19345137664825822487494672),(473,292768063659679761),(486,2576158204948831451233527777386547),(491,454914145604182036),(499,1044961021390069893),(501,14314997682363089100804),(503,589329584810048834439105347716),(510,292183169190877664491053064261),(511,10404346509172259651611),(516,19608364547763099324181431746256248861),(519,9003002017000365564103),(522,8560226109437932511365),(528,490950639540076588),(535,53332622811168),(537,382828510462550021),(541,292172589650920822259486687236),(545,604185469892033728732838142116),(555,33551602640948233337421854),(561,1126034062630863031),(574,65965414036981566971374739240761049092),(583,4361181109674836603257107943792665),(584,59380608049187),(589,445906946349367316),(593,968389930979336365),(594,22064925534484117701410825),(595,120960776315076),(599,106115020128413),(608,999917878962077846),(611,29015916919841163728584720),(623,65289927174386122902151304),(631,10404391516031340994578),(632,10404346509174138716187),(652,3911142140323983622172),(656,8154420250116200046739),(662,123160135106716),(664,995415378645057565),(665,1099008066820088009),(677,8449514079107024347161),(691,11601985120964804270756277082392041923085491970064),(715,4501271293853754974231),(725,1062977070777671843),(729,1062977070777794724),(731,9003074083389556687011),(732,972894630923641001),(733,117110539198492),(738,130857454583974),(740,34088551882774),(762,604183655912936430036950655113),(763,3837283095438648746009),(780,105564659490869),(783,4686026990258655297556),(790,16443154532),(792,905319193217540233),(808,292766963879583761),(810,25087498400989216531152900),(811,972865490711093381),(824,138003206545613),(833,534855084482293098060597125175),(834,106115556016156),(838,572010484829167686),(846,609136625364445089286265987127),(852,14905257468874591666192),(864,69826371108926),(865,382843355748802580),(870,140754603065566),(871,4026982453),(877,17248010336),(878,213857293451268),(879,213862125879372),(880,216056316706820),(881,218255339962372),(882,16624242828372074685399044),(883,217706389553168),(884,220459195646028),(885,224852409729028),(886,224853215133712),(889,14647039075689861029892),(890,240188176051341563911299342356),(892,3219725),(894,213858098855952),(895,215507366297616),(896,14757800630218742456338),(897,220455168622608),(898,3186987),(899,387348603703902224),(900,75319768064038),(901,436899745752399889),(902,3252501),(903,13422633001),(904,6198542893668553302041),(905,3252503),(907,3219739),(909,468429892758446153),(911,9003074083389691060370),(912,3252519),(914,3219773),(915,3219755),(916,75566940555442764249710789),(917,490945691871977504),(918,3350827),(919,97311141642300),(921,4686022466316049661978),(923,3219805),(924,2576128492271936313337056757792784),(926,3350845),(927,25993159635432724009992196),(928,423386199433338905),(930,3252549),(932,3252551),(933,125906229436562),(934,12953460894),(935,499957838794817582),(936,217710416576588),(937,191871893323852),(938,3219821),(939,224307486343244),(943,4686022498755333808183),(944,1765446791144415257),(945,216061149134924),(946,3285359),(947,237713202667162534831567568912),(948,1126002722790940816),(950,46734747738132),(951,123314529196757489274961948),(955,15906586797),(956,192967377928208),(958,986391133604241540),(962,164384438304814),(964,8707894651364685750405),(965,4501537034272000925731),(968,1416263397510015110796392331549878651709440004),(969,120409141239955),(970,1099008615502201037),(973,1022438076189417653),(975,7121294495048188510236),(978,436884902143959057),(979,8043699253277296402579),(981,4686004479955556556838),(983,1053962173867958469),(984,67103352950436191049072695),(985,240188780772613882345525837848),(986,4686004453566807679023),(987,534836343918376170534755213353),(991,1703858592503990330643491647037444),(992,14462778826378778837014),(993,609140252437497739804618801284),(995,119688341907599528437202960),(996,968376734759198867),(999,31435650401695414199042065),(1004,127556637876387),(1007,10256772556582583205911),(1010,1031445275377049801),(1015,8449599696438547857609),(1016,423386197889835030),(1017,436896996973273119),(1018,100617126486152),(1019,99517145063570),(1020,123706736386205),(1021,3911115109376611991556),(1022,21103888029797014820185766484267950114),(1023,262472608100382515613655293997),(1024,32989040254996),(1025,4027015221),(1026,9224480056518695936147),(1027,436884902144024605),(1028,9445746397716004733073),(1029,436884902144081945),(1030,584378427639960483573290868876),(1031,32989308690452),(1032,134155787935913),(1033,1044961022799421613),(1034,9224277363195825594521),(1035,95668317429913),(1036,4095397884937202024464),(1037,1126003273486295197),(1038,38385793133250524494446608),(1039,1013420428419637401),(1040,1098999269854716051),(1041,4706078642234871835248118434054262),(1042,292766964349378585),(1043,572010485164728352),(1044,100065961246871),(1045,436900846606229533),(1046,968391031363395737),(1047,65289927304967415640055863),(1048,3911115109377417396240),(1049,4686022498754260066359),(1050,9445804950007913652393),(1051,16443154516),(1052,9445804952208547520681),(1053,117108324352147),(1054,8302007721203017785480),(1055,436895897662758932),(1056,69218419556783805007446152),(1057,27204003916433218269806615),(1058,47834460618772),(1059,1031449123533430937),(1060,1098999270056067285),(1061,102258675392541),(1062,64382199801014222205427859),(1063,490950639540117548),(1064,34088551882790),(1065,7969961809431265280153),(1066,3691421716),(1067,8560320698775009566884),(1068,3837359668175508414481),(1069,972895731106521238),(1070,17114259606),(1071,8560194573243746951321),(1072,1098981675319533731),(1073,1099008067021611204),(1074,1153052362329661609),(1075,567040618440688142582923108505),(1076,98967589756989),(1077,1044931332160143496),(1078,124809335472341),(1079,737830399441419373901708017676),(1080,124801549901892),(1081,572024229395619902),(1082,16845856894),(1083,6936818029511867621431),(1084,102815948365981),(1085,1153061709118447831),(1086,688320655740185639014228967432),(1087,1126002723327942810),(1088,218256615301124),(1089,103915996004396),(1090,102816484589596),(1091,468429892288151557),(1092,14429905046),(1093,8707908163813708046537),(1094,1044941227764777096),(1095,1126003273486426285),(1096,1842025578270933025),(1097,120409476784285),(1098,69822948237334),(1099,103916399665196),(1100,69825297104947),(1101,4685752250888431747114),(1102,653663775507530689626870317060),(1103,531476438915391510),(1104,14295670845),(1105,499958389490360388),(1106,35738288791561),(1107,7416383839136856023180),(1108,4362559541),(1109,968389382095954073),(1110,73752592536779443454714057),(1111,73752887684684622807498889),(1112,8560248627436069265541),(1113,1099007517265797316),(1114,824254399589310608),(1115,9076811514592278274246),(1116,135255702700230),(1117,8560320698775009304709),(1118,125908377215140),(1119,73752924596188818204934349),(1120,1098984424501321892),(1121,46733271146521),(1122,125908511432870),(1123,125908377051300),(1124,3959857197),(1125,67627213717605),(1126,73753035317191153861034117),(1127,328785314464317460),(1128,837739354041720873),(1129,531457195314110505),(1130,71334187369106840803901597),(1131,292768064599334953),(1132,135252212523171),(1133,125907034874029),(1134,382851052867067929),(1135,1013412731032903724),(1136,9003074083391569993892),(1137,12282175574),(1138,328785314934104084),(1139,3578997142212260896793),(1140,1098981675319533714),(1141,468429892288544788),(1142,436884899660742676),(1143,7969714099902524817449),(1144,91816200634409),(1145,50583374045252),(1146,292768064666312729),(1147,292768064599203865),(1148,118209782268051),(1149,16510279703),(1150,3579051196402905620505),(1151,134156258156708),(1152,125906699329705),(1153,50583374045204),(1154,436884902009765917),(1155,2988714853098133372944),(1156,1004422576154566802),(1157,941309501624582152),(1158,292766964148150304),(1159,130857454461091),(1160,436899746758762521),(1161,436896994691325960),(1162,50583239565332),(1163,16624427273292065200537604),(1164,99517413531805),(1165,454911396825079828),(1166,83015275585556),(1167,1153061709118447702),(1168,14295670948),(1169,454910297112158237),(1170,3837359656632314044433),(1171,1098999269787607241),(1172,30240126844950),(1173,609121811521793427190948503560),(1174,8301958174457740894348),(1175,1098981125563719813),(1176,414377898989232157),(1177,35737685082157),(1178,4353854987594686259231),(1179,77379812740001846319915153),(1180,247711724743057416),(1181,1103512765959053510),(1182,8560194570494699421849),(1183,8117414164280441512081),(1184,16443105449),(1185,68010194762987969937875091),(1186,292766963879616529),(1187,131403183644834),(1188,140750441750688),(1189,17114636486),(1190,75323526160422),(1191,531472590490353686),(1192,9076856556085908750523),(1193,8560284664479895593158),(1194,50583239565341),(1195,9076793500193768792262),(1196,131407546130650),(1197,9445777922363506688176),(1198,135252212572329),(1199,824246703007883400),(1200,1062975419295572137),(1201,9076798002144061104275),(1202,468429892288667669),(1203,106114550341785),(1204,8560262142083443769353),(1205,382838957366747165),(1206,9445881512850846253229),(1207,1153027620096835617),(1208,130855374086307),(1209,1153052360249286801),(1210,436884902143959069),(1211,972865490710093833),(1212,118757994471447),(1213,125906699329669),(1214,38387305910397901178519568),(1215,1044961020786090148),(1216,50583239565337),(1217,1153052361323290800),(1218,129205234262189),(1219,129205167038621),(1220,1071986469458567338),(1221,972888031773327513),(1222,8154384221869138354346),(1223,16510279849),(1224,12148047933),(1225,8302034753246343725209),(1226,986375739904565395),(1227,4095654617057352785966),(1228,1126003273486409891),(1229,1098981125563719849),(1230,59380608049203),(1231,1031417784297619619),(1232,382838957232504857),(1233,59380406591561),(1234,1148555360443678815),(1235,4353823444802960932889),(1236,571992890830872617),(1237,1071984269831364809),(1238,257510570782376071020819980296),(1239,14295728309),(1240,999917878962176150),(1241,134702792401050),(1242,981896881570799789),(1243,1499286),(1244,869298093786734752),(1245,12282224793),(1246,7121285486199130292377),(1247,2576103732865691508687271683653656),(1248,8560302670631463493768),(1249,4501275802401184702490),(1250,69822948237350),(1251,604184865318429938479321612420),(1252,468404600568045576),(1253,17281079589159103469449283220818427908),(1254,8302030231502895423635),(1255,146090526637718666236546646020),(1256,103915995889692),(1257,38385571736285695195611140),(1258,57181383401549),(1259,1053954475608727709),(1260,499957835841650704),(1261,8301877101418111017107),(1262,727947128782242879673892978728),(1263,3984766960640668704785),(1264,136187308481103552499790544900),(1265,436871705521192977),(1266,38387305919409498479771664),(1267,3726688208735562776580),(1268,117110941851805),(1269,134153372082204),(1270,531457195313979417),(1271,468429892288585748),(1272,454910296507883540),(1273,91816200577032),(1274,324298208920715280),(1275,1783461189653897241),(1276,1837526928593756245),(1277,1071984269831364680),(1278,125357748953229),(1279,108308875485282),(1280,572010484828979259),(1281,436895898602283033),(1282,499957838794817585),(1283,572010484829003835),(1284,185269991129092),(1285,61029875048489),(1286,3911115112128210075664),(1287,1783495275789672464),(1288,3579091706258489786385),(1289,609136625364445089288413700178),(1290,237713201929364845971105873944),(1291,571992890763616281),(1292,609138438974449861828635131945),(1293,572022027821768727),(1294,53332421550100),(1295,8302007711304795758728),(1296,101553347939359301575114768),(1297,572022030170857531),(1298,901253295665719023547298709547),(1299,118780688402291256329404434),(1300,4501537032622934736915),(1301,572022030372134943),(1302,572024230804463647),(1303,3726571101399275610120),(1304,1769984480800096332),(1305,53332488216599),(1306,58830852235309),(1307,2150170652287019151859979508678672),(1308,427877700808679444),(1309,292768063391211537),(1310,15369412781),(1311,292766965087723561),(1312,292766965087592473),(1313,1062977070777917636),(1314,572010484828954679),(1315,382851052397142045),(1316,4501537039771236974642),(1317,292768064196681769),(1318,3984965149814021595204),(1319,162180246945796),(1320,74357498213472275128451237),(1321,468400752277266437),(1322,1153027619627049120),(1323,572024230268117079),(1324,1153027619090071709),(1325,53836208575439373411277148594419032068),(1326,166077403320514069659184104464944715677700),(1327,481919248948813850),(1328,572022030372397118),(1329,4685909891718998056985),(1330,8449581680389965291684),(1331,959369537115234468),(1332,436899747496984607),(1333,572010485097603104),(1334,468414496172720153),(1335,571992890763747369),(1336,31434469665959508711776277),(1337,8301877105817029967900),(1338,32040076422538524711157780),(1339,391847256132993049),(1340,436884902144073757),(1341,292756517445337105),(1342,216057726263300),(1343,1765480877145907216),(1344,26295833830209098598187012),(1345,12282175632),(1346,1153027620096704561),(1347,51682885672982),(1348,900812295256481924),(1349,4095645585116200509448),(1350,4685968438514153873433),(1351,184663529318678545),(1352,9445746397716005101728),(1353,468399103009759240),(1354,32439150026777),(1355,184665178854596613),(1356,179777265418316),(1357,1107986120626798633),(1358,571992890495377430),(1359,8302025737800416338077),(1360,46733204037657),(1361,1783486482649661516),(1362,1126003273486278803),(1363,15369470133),(1364,125906699329709),(1365,1126002722790940804),(1366,8707854107422362206348),(1367,12617949284),(1368,55531511914569),(1369,172883715516334502816857256929651169853456),(1370,14647169704821623529523),(1371,119311307055190),(1372,117653918883908),(1373,75565907375628004613144722),(1374,9002970490153102508185),(1375,4564005188783550565905867284381720),(1376,134152566677637),(1377,8707908163813372436644),(1378,4564005188783550655984458378158121),(1379,572010485164728400),(1380,4949492321115697447297210518143141),(1381,896281203341713430),(1382,9002970490153102155909),(1383,1499176),(1384,9002984002601856082053),(1385,572022031244836955),(1386,73752408055811411581018258),(1387,950324398870159430),(1388,4686026979260921790480),(1389,9003002018649968648388),(1390,680108420758151238),(1391,531476438915391558),(1392,102816485244972),(1393,454914145604149289),(1394,12282257558),(1395,3099363785746399068184),(1396,125908377051309),(1397,10256632915856673923093),(1398,1098999269653364805),(1399,1026937276964839561),(1400,486445941139144757),(1401,32988905840665),(1402,32040113316027771239383056),(1403,436884902009708561),(1404,38387933014113719121444892),(1405,571992890495377446),(1406,14646867932857311076356),(1407,1769961385082691605),(1408,14499523666597409636360),(1409,4353823453050103586841),(1410,215420307215227245216076529668),(1411,1148521271623131283),(1412,102816485285932),(1413,53332622319625),(1414,9224480056518897189027),(1415,8449577170191993077922),(1416,56825859922511189674950788),(1417,106114550341789),(1418,7564011842069960360093),(1419,896281203341713493),(1420,135255702700198),(1421,1044941227764793508),(1422,15772344521),(1423,468429891147628597),(1424,6644269109),(1425,1499302),(1426,1499305),(1427,1992455546986249306128),(1428,14610258206123582955552),(1429,118757927362696),(1430,1099007517265797284),(1431,436895897126084637),(1432,436895897461628957),(1433,1053968221517553861),(1434,25390246441303525124358148),(1435,436893148413927445),(1436,4686004478308705255474),(1437,572010485097168925),(1438,29140413947933),(1439,30240126902301),(1440,3984965149813551734804),(1441,3556974611),(1442,36874525160251198638628890),(1443,16845996219),(1444,1031417234474549380),(1445,105557210341405),(1446,954846687443263509),(1447,135255702421670),(1448,1153061708850012379),(1449,990909029500354713),(1450,117658147291287),(1451,3578997148809330630676),(1452,8560194570494699405465),(1453,135252212441235),(1454,1107986125325230224),(1455,3837377671030823256069),(1456,114905475432540),(1457,127556637737071),(1458,99516876472364),(1459,66497856833787026402918545),(1460,8560081978854747472005),(1461,73752887684684622807498884),(1462,128657693253660),(1463,134152566677650),(1464,382841704400756758),(1465,1153061708850118843),(1466,14499672300780288917508),(1467,73752887684684622135976068),(1468,32040260867454665727688722),(1469,8117409660680814092428),(1470,968374536876777616),(1471,100067035119783),(1472,999917328065290387),(1473,1108016365787488419),(1474,106115020202153),(1475,842262201297494148),(1476,1126025815219912887),(1477,1099004218328064201),(1478,140200014897321),(1479,35737684910105),(1480,990910679573217461),(1481,15772115117),(1482,138003206545595),(1483,121510733455388),(1484,99517413499026),(1485,130307497607372),(1486,15906676954),(1487,140203706245335),(1488,25993897577256564964868112),(1489,102266661511229),(1490,120409141239965),(1491,125908377215149),(1492,70729097265497420464423069),(1493,129205234262191),(1494,184665178586136593),(1495,436871705521209361),(1496,572024230804963375),(1497,71333560125763489614766213),(1498,54429986775078),(1499,1153052362061488304),(1500,468429892288192517),(1501,414377900465627161),(1502,486445941139087380),(1503,218257085079581),(1504,7969952807180618244249),(1505,8043627187986475761804),(1506,16510279843),(1507,1499299),(1508,56826413387887094682329232),(1509,9445881521097653280912),(1510,1067481769849749549),(1511,103366241132713),(1512,56825896865543331444400282),(1513,292768063659778077),(1514,125906632220845),(1515,218257085079556),(1516,436884901003075613),(1517,436884901942714397),(1518,14429905049),(1519,4686004453566807531547),(1520,454891052973998115),(1521,117112149655684),(1522,4686004453566807547935),(1523,21103887995121998301804034225172840464),(1524,869298093987963033),(1525,436900844995321877),(1526,2393539760489103718124438262325270),(1527,2393460521748304015173008079585284),(1528,134152566710429),(1529,15089724916209562255388),(1530,1026932878649893029),(1531,8560226109437932273733),(1532,292766965087789104),(1533,292766415063482413),(1534,3173083200348500451344),(1535,46732801359897),(1536,100615448084504),(1537,128657692196892),(1538,1031445275444158665),(1539,15772114988),(1540,15906676780),(1541,842273747780182060),(1542,9076897086833958805714),(1543,105563585749045),(1544,1107986124519972996),(1545,56826376431345803499552908),(1546,103916399665180),(1547,140204578652364),(1548,1148553160480800934),(1549,819750800968704165),(1550,283744370790965256),(1551,140203772854416),(1552,134152566579258),(1553,1031443076219551877),(1554,9076622283131834335257),(1555,990910679573143685),(1556,134152565768220),(1557,9076698904798639161369),(1558,12282306710),(1559,12282355862),(1560,15369412669),(1561,9076622300175875285033),(1562,8117490733720645378193),(1563,9261319493223376789691),(1564,134155788001413),(1565,35737684910100),(1566,135252212392083),(1567,9076897086833690296507),(1568,38387896309801497882476620),(1569,9003056068993060806852),(1570,3542139695506580029456),(1571,1044961021390258340),(1572,391847256401567769),(1573,6752323552334943100952),(1574,1107986119956029525),(1575,9076622312822406832213),(1576,61030076842085),(1577,200569258611428190019054280734),(1578,14499618276828831719456),(1579,1783461189653897245),(1580,14610393299268795703325),(1581,135252212441241),(1582,117656267792479),(1583,7822234708608754901016),(1585,572010484829167638),(1588,292766964148076561),(1591,6936818032266821443724),(1592,436896998315434013),(1593,571992890361061405),(1594,1947272272896231480638395224653848),(1596,680108421227929685),(1597,8707709974639616966796),(1599,12617949268),(1600,1031434828808208530),(1601,102263104741439),(1604,237704134875028256363372576792),(1605,16443170966),(1606,35737685041172),(1607,117110136447122),(1608,15369412777),(1609,292763115857453088),(1610,756640475553046560),(1611,12482781237),(1612,112162804031642),(1614,53332622581777),(1615,292758717542432797),(1616,32946327961800136819097604),(1617,4686004472810408919062),(1619,25389397796478001650769924),(1620,292768063391244305),(1621,73752887684684622807498917),(1624,846779544820170899),(1626,174280042954798),(1629,468429892288061445),(1631,468429893161099269),(1634,102258943959085),(1635,102266124640317),(1638,13503516619791837503527),(1640,468429892422901837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2366294,get4 s2366294 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2366294 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31863d685d11589 0x2b9e6398ae7163d 0xe8c01480770f2d 0x1f12632c6870d6a) (w 0x31945928c5f18c2 0x1f2c3f583870fa2 0x1f12630c7e3071a 0x31cc5674c4b9896)) (q (w 0x237c3d14c679896 0x312c56788df9496 0x319c3cc8c6118ca 0x1af41fc8b6298d7) (w 0x2f7440f822f0bbe 0x1f443d187ad0d4a 0x1a1c63287c5060a 0x1a9407786bc903f))) (q (q (w 0x207c1a883af0fa2 0x31942b283a318d6 0x319c3cc868718c2 0x207e2f4864c81df) (w 0xed40a881550939 0x54c4794b63875e 0x268a633c3cb1236 0xfd42028c450862)) (q (w 0x31640cd874918ce 0xf2c65485d10762 0x35461d4c458592 0x311662283ae9877) (w 0x240c0698a7d1609 0x1ec42c387e70a12 0x1b04350862098b3 0x1e3462c85350d7e)))) (q (q (q (w 0x1f437f84dd08ce 0x31140cb819b0fba 0x32a42b289a90762 0xc9a622c6870f96) (w 0x1bb40c28545079a 0x1afc45186210f1e 0x61634385d10d7a 0x6141e6c6590b51)) (q (w 0x32a41e58b630592 0xf4c45141858ba2 0x3ac24886210dc6 0x1f44a786050f1a) (w 0xb0c16483f30c92 0x291c3e383b50e92 0x8ac3f384730a8e 0x1af435f861d0a6a))) (q (q (w 0x6143ee85dd1952 0x1ff2115c6870ba2 0x8740f287e70812 0xc9c19280dd0436) (w 0x1774115865d0d42 0x1a1c2e881850fba 0x6143ee84dd08ce 0x31d20c2c7cb188a)) (q (w 0x1a1c4d483b117ca 0x1c7403c83b483cb 0x151c3748a050e9e 0xdc5f340798a86) (w 0xb2c5058249076a 0x3332115c5d10d0e 0x37439d83230eca 0x128c41789b106d2))))) (q (q (q (q (w 0x1e2204c34f09a6 0x1af445186bf19a2 0x128e34385d10796 0x10263dc84090f89) (w 0x1f9a2a2c8df192d 0x14d435b84090946 0xf2c451854503ca 0x10262b285d10456)) (q (w 0x2be42d284390929 0x102435f86590cb6 0x15942e881e50456 0x8ae1e586870a8a) (w 0xf2c11583cd0d79 0x2f9a115c6870ba2 0x282c12483b5114a 0xf362e886870596))) (q (q (w 0x10a41e885eb00f1 0x142428f852711e6 0x14d43d889930fce 0x13743d181cd0aca) (w 0xda410f8cb480f3 0x226435086a5064a 0x7941e680790d7e 0x8ac3ee85450aca)) (q (w 0x301c21440798d0e 0x37428f85270f6e 0x14d419387d11326 0x1af4360865d0d4a) (w 0x8ac3ee84dd00f2 0x6143e587a3039a 0x1e6463286870ba2 0x61607787ca80f3)))) (q (q (q (w 0xf4c2398a7d0cc9 0x107c2c988a30a92 0x159434386bf0c42 0xf4430485a48457) (w 0x1af21e6c65915b2 0x1dd43c683cd0456 0x66c381807d0dfe 0xecc1d783b1058e)) (q (w 0xb4a115c68706c2 0xec40d4819b0f6a 0x1f121d9c687075e 0xd3c5e7840986be) (w 0x1eb411587b90766 0x16fc10483ee8457 0x20f412982551382 0x1f1426e8467009e))) (q (q (w 0xebc16187ad0fba 0xece1b0896b06c2 0x1f9c47981531089 0x20f44e083f7078a) (w 0x1eb43ee84dd009e 0x2c243e243ef8762 0xd541af87d10f5a 0x17342e783b307de)) (q (w 0x24643dc422b8456 0x1b3c3e28be51912 0x1eb434383b10f46 0x142400343b38aca) (w 0x8240fc800f1286 0x1f4418b83130cda 0x9fc1ae835310d2 0x1e34387a3069e)))))) (q (q (q (q (q (w 0x3a1a9c9db001d 0x21e410d89db049e 0x24643e28ba315f6 0x1c3dc82e50bbe) (w 0xecc3d687a3039a 0x1e43cc8c650456 0x1fac0c28c6101de 0x17a442f40078fc6)) (q (w 0x3be1ed8c4680f3 0x219a0c2cb250f95 0xe340c2422b86ea 0x94c07b8126849f) (w 0x287c11382df001e 0x179426e8265009e 0x5dc54388e2824f 0xec42b284c7142a))) (q (q (w 0x315c5df8c4a844f 0xec416782c7044e 0x93c3cc8c65075e 0x1b3c64887c4844f) (w 0x89e00382270f96 0x1f2c3e2821b15f5 0x13c09380791082 0x8ac3d1412785ca)) (q (w 0x25fc1e286c301aa 0x1f12115c5e5040e 0x2062115c22b17aa 0x1f4435286bd145a) (w 0xebc1d880930456 0x93c11387b9024e 0x1e640038c650476 0x35c11241278d0e)))) (q (q (q (w 0xa1418886610cc6 0x1f14045830b0482 0xe4462f808d098e 0x29bc4d483af071a) (w 0xb2c6328565076e 0x2f4a045c1270f5a 0x22c63987c518be 0xd4a045c1270f5a)) (q (w 0x2afc4eb85cd07ce 0x1f144c3837510f2 0x1c1c38c5f0fa2 0x31943cc87a3039a) (w 0xc1418587c4811b 0x7944df87cb1132 0x1eb46328565011a 0x31cc04587b9024e))) (q (q (w 0x22c3dc8a3d0f8a 0x22e00381270f5a 0x92046cac90b61 0xa8c4bf80258892) (w 0x179430a820705ca 0x49e1a787ad10d2 0x7963d6834f1201 0x896663834f1551)) (q (w 0x89e33a8b8b168d 0x2d9a115c99b0f71 0x2a7c5a3876903a2 0x198c09d88dd078a) (w 0x2454187800f0a12 0x33c43c834f0426 0x1f9c28481448483 0x211424e800f0f4e))))) (q (q (q (q (w 0x25fc1e283e107b6 0x1d9a0a2c8790bc6 0xeac35e86bf1516 0xe44728ac5033a) (w 0x9040a287dd0baa 0x1f140678a7b0c3e 0x1a1c03b85650f46 0x90661888691746)) (q (w 0xf6c0078ba50f4d 0x21e42f1897f07c2 0x51460742658f3a 0x1eb41038265019e) (w 0x21a42048241024e 0x122c1d18c311746 0x49e1a7868700ee 0x1afc24685ed14e9))) (q (q (w 0x187c48a8bbd0d7a 0x17440678ac502fe 0x1dc2b287eb0f8a 0x5165d181270d0e) (w 0x2e941a2816f1369 0x2ecc007813b139a 0x1dda0b7c87905ca 0x1f14607816f174a)) (q (w 0x1dc1d188690f5a 0x2e8c0a2834f0d0e 0x83c63d41458812 0x1c43d3416f80da) (w 0x1c464c424196f6 0x5bc007426582e2 0x21e413281390276 0x2f42182c145069e)))) (q (q (q (w 0x19a4133831b0ff2 0xa821a9c87f068a 0x2e64007826f00da 0x149c4e688790852) (w 0xd3c03b83050a3e 0x992150c687028a 0x185c214851f027e 0xd3c03b82a10c22)) (q (w 0x1ac41a542a18d0e 0xd2e51c8818860b 0xc5a150c2a10f45 0xd3c0a283490cd2) (w 0xf861c6881c8767 0x182433284751061 0xf842ca849103d6 0x28d41c8838f079a))) (q (q (w 0x174412480330486 0x1d9a0f5c2cb0d0e 0x6742b386bd1416 0x7ac53883b50c3e) (w 0x174416582490066 0x7ae34380770aca 0x1bc04282730851 0x2642139c66900ca)) (q (w 0x1ee40f587ad0fee 0x49c1d9813b0fd6 0x7ae3d182a1028a 0x119c150c5dd0c91) (w 0xf363bb864a8767 0x23cc2a183cb14b9 0x40c3f3847319a2 0x2dc06e88950f96))))))) (q (q (q (q (q (q (w 0xa4421485eb1312 0x142428f85270532 0x1a1c245819902d2 0x1eb42e887d10d4a) (w 0x286c5d042918156 0xe420381190966 0xa641d943e18796 0x147c2c083cc8533)) (q (w 0x1f74233829902e2 0xb6c16889d307c2 0xa440cb81c1076a 0xc4c5cc8a0b0156) (w 0x5141a78077021a 0x1afc35e861d198e 0x7ac3e886a5070e 0x1fac3d685d11772))) (q (q (w 0x5145e78687024e 0xa460f58cc7069e 0x183214cc9910289 0x16a437583d10f06) (w 0x1984181899d0bd6 0x9fc29381650852 0x113a0b2c13d0156 0x10a4330846113fe)) (q (w 0xa7c12b82690686 0x594002815f0ff2 0x1ddc16d85d11772 0x80c09e81370f5a) (w 0xa4409582991732 0x1fac3e883870d4a 0x1dc245810d198e 0x514093834f0d0e)))) (q (q (q (w 0x28da09bc7a303d6 0x29ec35e86bf18a2 0x1a1c2e888eb07a2 0x1a8c21085a682cb) (w 0xf440b286590d42 0xd841da82c911d6 0x1fac2e880c9034a 0x266a0b2c127026e)) (q (w 0x7ae1c687cb1916 0x1a1c35e834b0d7d 0xf2c1e983ea84d3 0x1a8c24c876d0dbe) (w 0x2294134865b0d42 0x51411d81eb076a 0x37406481a50236 0x1fac1aa87d116e2))) (q (q (w 0x4dc1b087b9024e 0x90c14487ca828b 0x17440b2838d074a 0x49c3f581450f5a) (w 0x49e09b8b7101ba 0x4de343861f1565 0x51650789f718d1 0x596181825b1135)) (q (w 0x143c0ac80af0269 0x1c0c38c815d00c6 0x56a031c6fd0dee 0x2be28b876d09e2) (w 0x2dc4486843300c5 0x23c3818719015e 0xe441c783b70236 0x49c0d280c90762))))) (q (q (q (q (w 0xec41c687cb159e 0x2ea2031c127034a 0x32c44c380af9732 0xc1c1b887a30f72) (w 0xd4c05a80ae826b 0x1e8c3dc8135130e 0x16a2057c30706e2 0xb0c057413593ce)) (q (w 0x49c19b8063076e 0x1ee2057c68700ee 0x2bc0cb815994e6 0xcdc031868700ee) (w 0x56e0938c94815f 0xa1412181e910dd 0xa2c2f6860b0ba2 0x45c4228ba082bb))) (q (q (w 0x18400980010032 0x1074310401382ba 0x187c3b386bb0026 0x1c9c3aa86f90d0e) (w 0x2aba009c07d0f1a 0x4c08982490ba2 0x1e8c3d6876106e6 0x1a1c09380770aca)) (q (w 0xe441c6833700c6 0x56c1d481af071e 0x2a943fb4013815e 0xdcc18b83130cd2) (w 0x18c030c7a30033 0x1f12009c3370026 0x4c031c1271186 0xec40d280608027)))) (q (q (q (w 0x562030c1270026 0x1dc03087ad0596 0xec40d28197075e 0x18c09386870026) (w 0xcfa030cc830027 0x1b8c38b830309de 0x27dc3b080bd019a 0x1af435f82ad026e)) (q (w 0x1dc2b287d10d4a 0x6941d780930026 0x1a1c03083b1033a 0x1b4c43d4013824e) (w 0x18e29a874080c3 0xbc203bcbe1122d 0x19fc4e340af8c02 0x4de10a831a824f))) (q (q (w 0x21720acc61702dd 0x149c61a415b923a 0x10a43fc808502bb 0x2b7a0f5c27104ea) (w 0x40c44442698d12 0x1b242ac8c1e8517 0x1fe2148c6d30d96 0xa66366858b0c56)) (q (w 0x2bfc099825f1385 0x11842938298855b 0xd2e36985550533 0x60e0c18187150d) (w 0x247a1a9c6af0fa1 0x23fa1b8c3530da6 0x108c33f820b173a 0x189c5cf43b38fd6)))))) (q (q (q (q (q (w 0x82c2f28b2d0852 0xece1d987eb0cfe 0x15bc22d84031681 0x1dd43ac86070a9a) (w 0x1c0c37e883105a6 0xedc08d8a1d011e 0xf5a1e6c1b30026 0xecc1e683d78a22)) (q (w 0x8ec1c583890fd2 0xc7c03b43b38f8a 0x10cc12b87eb0642 0x1ee41a38bd511da) (w 0xedc57b82cb112e 0x1fa40d983890f5a 0x1f443e583b30f8a 0x9e203bc37106a6))) (q (q (w 0x1b9c37181e71282 0xc6c58a87b9059e 0x2d921d9c4250fee 0xf363d683130596) (w 0xb3c1f0cc550dfd 0x9bc36887b90a6a 0xecc21485eb0c4a 0x2c1c1db8347079a)) (q (w 0xece3d18373174a 0xe2434a87e90366 0x2f406687c50716 0xd4c3e580770192) (w 0x1de3e887e706e2 0x6cc1e6c91d1111 0x5bc55543eb8fd2 0xedc16587b90eee)))) (q (q (q (w 0x2e9440d80190f5a 0x1fa40d987a306e6 0xd4c1f580c90f8a 0xdc403b87e70fa2) (w 0x27c0328c128033 0x2e340828103001e 0x1e8c34a888911b2 0x18603087e880cb)) (q (w 0x1ddc40640778fce 0xedc16182cb0f72 0x156c312842900d6 0x2f2c36586c90102) (w 0x184413e43eb8d2a 0x2e7a14dc2a30536 0x7cc214829d0c66 0x1b4038800f04da))) (q (q (w 0x18140b741f38536 0x2bfc0f38491001e 0xcd406e8105022a 0x19fc3f585d103e6) (w 0x1eb434a8b9911d2 0x165451281ec820b 0x2bfc0b7c3030922 0x1fac10d85d1022a)) (q (w 0x40c5d08aa9066a 0x1ee43c081050156 0xb44165807d0dfe 0xe141c183370586) (w 0xe043e587e70d2a 0x14b40cc41058f5a 0x4141f541df83be 0xb2c3dc81df06fa))))) (q (q (q (q (w 0x43459287ad076e 0x1f2c3f3848b0746 0xe0403b81b30aca 0x4163e28019066e) (w 0x155436986270d99 0xcac13e833483e7 0x23a403881030202 0x1ee40f981df06fa)) (q (w 0xe8c08683b70596 0x19dc33486950916 0x1eb435686ab0852 0x77e29387e88203) (w 0x6cc0cc81f38f46 0x2c940808197034a 0x1aac214848b021a 0xcdc1c087cb0d5a))) (q (q (w 0x643e287e7020a 0x40603186ca8033 0x4163e583811841 0x4140cccb710f45) (w 0xeca082c7cb01d2 0xdcc1a4812b0166 0xd4c1c583890296 0x6cc3e583810fa2)) (q (w 0x6cc08a80cd0332 0x3a408086d30fd2 0x199c3e5838106a6 0x189c3644101820a) (w 0x66634b86d3020b 0x14d4136c6270da1 0x1a5c47d8a8704fb 0x31e4198429b8202)))) (q (q (q (w 0x1a2436982990a6a 0x1aac35684290d2e 0x1bfc38b82ac8533 0x14dc05e808f1062) (w 0x23ec54381150232 0xa643f481b3076e 0x1a7c08086970296 0x10ac1a983850706)) (q (w 0xa6c35586ad0852 0x1e8c47d8b70811f 0x1f140808697011e 0xe043e540198032) (w 0x4061a78316811f 0xa6e3f386950209 0xab62e685cf13f5 0x20c42f58ba904f1))) (q (q (w 0x5cc0f180870102 0x1fdc5d2800f04e6 0x28d441841e385be 0x9c43dc8085010e) (w 0x1b94121427384d6 0x1eb44d6803304f3 0x9cc00781e30022 0x15b4284850b055a)) (q (w 0x14d42aa87e9085e 0x19ac34a810d0da2 0x2c1c1a3867f0fd6 0xd2409580b30272) (w 0x1ec3ee41e38f96 0x1b8457f811b005e 0xda413f894703ce 0x21c37e86ff0e6a)))))))) (q (q (q (q (q (q (q (w 0x78c36282bd010a 0x4ac09c88290166 0xe2c3e883470692 0x4343e583810712) (w 0xe9c1d2834f0746 0xa6c080866d0296 0xbe3e280190fce 0x1c9462a8a3506d1)) (q (w 0xe4019845b0eb6 0xcdc24787ad1256 0x15bc21787c5074a 0x26415140b3874e) (w 0x1941018b8d16fa 0x241a032c7ad1112 0x24ac01c80998066 0xe143bb82db00ca))) (q (q (w 0x2cc3e88cc70706 0x15743f4842f0ade 0x2e7c15685350aaa 0xe9c1d2834f0da2) (w 0x1fac335814b0d2a 0x643f381010cfe 0xbe313802f0f8a 0x15c42a680910ef1)) (q (w 0xdc2032ca1d1056 0x6401787a306aa 0xe2c032811a8123 0x144c06480130712) (w 0x1941e687ca80cb 0x1e8c06480910fd2 0x1f9c00c83a7005e 0x174411287ea805f)))) (q (q (q (w 0xd545f887a280cb 0x1abc1a98cc70123 0x6401780b38cd2 0x1bc496402f8f8a) (w 0x180400787f913ae 0x1b4409c81eb057a 0xd1c1a48b07174a 0xe043a087d10a6a)) (q (w 0xd245aa833083c7 0xcc54041e78f96 0x10cc2e88bed1256 0xe0c3c58b250f5a) (w 0x79c0f5c7d10676 0x19fc3f581e30f96 0xd3c08681010cce 0x11cc25883a7074a))) (q (q (w 0x1f2a0f1c6890306 0x2dc406e80e910ba 0x1d020f1c1e30f46 0x157c136422584fa) (w 0x7ac3338ba51036 0x19fc3f582250f96 0x280c3d181010cce 0x1a240c181e30fd2)) (q (w 0x641d383a5069e 0xbc23984b10f8a 0x6600c87c50166 0xbe2a6876d1441) (w 0x64059c0cf10a9 0x23ec08a41838f96 0x620f1c697074e 0x6406781e31186))))) (q (q (q (q (w 0x58446a40198306 0x2e943bb82db08ca 0x4e41a38267010a 0x278c5d041618692) (w 0xac5fb4183822a 0x4c00c87ec83c7 0x7ae2938a908033 0x89636386250852)) (q (w 0x1fa2139c0191015 0x202c3f4427d8da6 0xab600c83b08537 0x4cc1ff84eb092d) (w 0x1bb438b8339067e 0x43c15481af0ec2 0x27b41d883af01c2 0x1a2c00c8327064a))) (q (q (w 0xd2c60b432b85fa 0xcde34a887b16a2 0x10a214cc2990331 0x14236851f12da) (w 0x147c404415d82ba 0xcac3e84225844a 0xcae3d187cb06e6 0xcee30985e30c89)) (q (w 0x7ac112851f182d 0x1fe42aa86d31012 0x1f9c04f86970536 0xa643f441eb971a) (w 0x1e8c0f583b10366 0xc5c19587ad0032 0x89657f8a2683d7 0x1f443dc88d703d5)))) (q (q (q (w 0xc5c3d1837306fa 0x20043e541eb8032 0x66214cc7c5019e 0xa644d082f706a6) (w 0x640f5829b0f8a 0x7ae357887a8333 0x6660cc81a50559 0x1b2a148c6970521)) (q (w 0x1f1214cc6670da6 0x19a4082429b8c5a 0x1fa40cc86d30cce 0x282422d410584e6) (w 0x9ce27e85628333 0x1fb2156c4ff0ac5 0x416082832b8026 0xd2e24e81e30235))) (q (q (w 0x4121b4c7410f95 0x1f9a1b8c7c50202 0xa6429a85550e82 0x79a1bec3710f96) (w 0xdf418e82990aaa 0x199c082834f021a 0x1fdc18941e786e2 0xa66082834f154a)) (q (w 0x1fa414c87110f71 0x5644eb42998032 0x206c14c89871556 0x1f14082834f03ce) (w 0x2aac0b0842882b3 0x18641a78987174a 0x56608281590746 0x79e00c8a3b0875)))))) (q (q (q (q (q (w 0xb9c3f386d3066d 0x1f443e582fd0032 0x1a9c1a1429982b2 0x1c5c3b181e90266) (w 0x3343b987710dc6 0x1444285811b0a9a 0x4c38588a5193a 0x3360d98019076a)) (q (w 0x27b413f823b05a5 0x1f4417e83250552 0x10cc0f341338d16 0x38406681330f5a) (w 0xb9c1928327076a 0xa643f481b313da 0x1f443e5868b05fa 0x564663814b0032))) (q (q (w 0x28cc5d040cd820a 0x2e8c0798cc68267 0x572079c10502b2 0x1b4c14881d105d6) (w 0x122c08680f30f5a 0x4140668cc7069e 0x1d6401740f382b2 0x1c0c37e84770eea)) (q (w 0xbe50e88e50306 0x1d6c3718a5f18a9 0x14442b7845b0eba 0xbc06f8a331472) (w 0x10cc51d801317fa 0x239400c83b50592 0x296a009c1b3022a 0x1bf437687430672)))) (q (q (q (w 0x21140738a810eda 0x45400984730d12 0xb242198a3b11ca 0x4e0d98019076a) (w 0x144428584930269 0x1b8206fc133005f 0x1bf437f877b02de 0x97c18181ec81cf)) (q (w 0x169c3ae884f0dc6 0x14ec21689e708b6 0xbc2b68571092a 0x8f401c896501ce) (w 0x334430640e7817a 0x1bf424886a70ef6 0x1a244898a810f16 0x39c08c80df08e6))) (q (q (w 0x4c05e8aa90fd6 0xed451d84330592 0x6cc5e787ad00ca 0xd3c00c80f30fd2) (w 0x33418e8cc704fe 0x5643e881051746 0x3a40f587e68027 0x1f2c3d18b710da6)) (q (w 0x144c37a40658026 0x8ec03287e9019b 0x4c3d180c9034a 0x3a4501807680cb) (w 0x2ee45478b710caa 0x1eb45ea87eb0ba2 0x1f1400c87cb00ca 0x1e8c1b087b90192))))) (q (q (q (q (w 0x4c08283a3181e 0x1e8c0d280c902b6 0xd543d140198026 0x41400980190fa2) (w 0x1f4404881048027 0x19a43578ba3198e 0x4e19581050026 0x200200ccb331885)) (q (w 0x4c3f14065818e 0x2460bc8c1c80ef 0x95206fc1ef065d 0x22f2073c20b0bca) (w 0x331c3ea40f38e96 0x4ce1c088d6820b 0x1c6a085c10b0249 0x23ac06180d7005e))) (q (q (w 0x27d20acc3cb0b9e 0x56e25b84b501da 0x57621184270c35 0x1af20b7c6931831) (w 0x60e1cc833d0566 0xeda0f3c275068d 0x1afa0f4c1ad06c2 0x6061cd833f0302)) (q (w 0x19ea0f5c669111d 0x1ac461b423d8d62 0xa461b987a084eb 0x2b8c4f880bd005d) (w 0x2fba14cc5d31772 0x1d1a159c2fd13da 0x27d41f980331602 0xb9c10e821f030e)))) (q (q (q (w 0x11cc25c87410652 0x32842d4432b81d2 0xce625e83f8866f 0x1d7a1a1c0c7051d) (w 0xe5c34143718d4a 0x179c45d8b4886e7 0x4bc4e7437d94ca 0x1a9419f889b025a)) (q (w 0xe9e3408c38874b 0x3e624380f90989 0x93417b86a50cc9 0xf3628089088767) (w 0x12fc45b855b0051 0x2382014c24d090a 0x2ec18643eb8b32 0x14a41ec8b52861b))) (q (q (w 0x15c404b824887b3 0x272a1f7c1b10066 0x1e1413043ff9392 0xd7c1db4403843a) (w 0x144c488441d835a 0x87412d81ec8843 0xaa4383425b8b2a 0x68e0d18bac8867)) (q (w 0x20ca224c187096d 0x7c054445b8d4a 0x11f6126847c890f 0x123623f84cf0951) (w 0xc3a045c0130115 0x6c4508448f8196 0x84421982448363 0x183c32244338072))))))) (q (q (q (q (q (q (w 0x41e08384c48927 0x12fa050c4cd0141 0x28b42b64499899a 0xffc08b44a38a82) (w 0xc421ffca8f0072 0xd6c1d244b386c6 0x12e615c8238874b 0x12f623f86990cf5)) (q (w 0xef41dd81c305b1 0xae40c680a2897f 0x3a444a40a3877a 0x3ee07d832c898b) (w 0xcb61c2819b0761 0x171a1c2c69716e5 0xd6418544eb87f2 0x38452744ef85ee))) (q (q (w 0x13c64e288950446 0xe921bec4db06f9 0xe341d843a582ca 0x149e266885a89ff) (w 0x86c29bc5df0b89 0x2a3419183f10c3a 0x3a4345838d1606 0x151631386c68a77)) (q (w 0x3e2090c04b0241 0x291c1d740f987ee 0x70c3a64547876a 0x110420d45498776) (w 0x7ec0134445888a 0x254459685af0906 0x19f42f2860f0b36 0x15760ea8a8283f7)))) (q (q (q (w 0x306a2b3c4cf0b71 0x7540dc42b98572 0x169630e85ca8373 0x7e411485df1635) (w 0x16c62f48b5883f3 0xb022cbc59715d5 0xc9419e821b04ae 0xddc1dd45d385fa)) (q (w 0x1a04497460b85c6 0x187e1bb83168c37 0x27dc16a462d8d02 0x1a7216ac0930e62) (w 0xdb425f4633872e 0xc440658bd6897f 0xf94256465586ba 0xf9633b8b470a52))) (q (q (w 0x202c15586550289 0x2bd20a2c1b3076e 0x25e2b8856d012e 0x17da32ac2ef1279) (w 0xfdc2e345f78baa 0x112c561469d8d32 0x135e26b87e88d4f 0x1fa20e9c1d30fd1)) (q (w 0x13643f446b78dae 0x1afe36c87e889b3 0x1fa20e8c1d10fd1 0x14943f441cd839a) (w 0x148e29187e88a4b 0x1fa2230c4610fd1 0x15443f445558aaa 0x154e2a987e88aa3))))) (q (q (q (q (w 0x1fa22acc5590fd1 0x15cc3f445578aae 0x15d62ba87e88ae7 0x1fa2233c4670fd1) (w 0x11b43f4446988d2 0x160e2c187e888db 0x1fa22bdc57b0fd1 0x15dc3f4457f8afe)) (q (w 0x15f62be87e88aef 0x1fa226ec4dd0fd1 0x134c3f444d189a2 0x132e26587e889a7) (w 0x1fa22bcc5790fd1 0x14743f441d983b2 0x16062c087e88a3b 0x1fa228fc51f0fd1))) (q (q (w 0x71c3f4454f8a9e 0x7160e287e8838f 0x1fa20e0c1c10fd1 0x75c3f441db83b6) (w 0x163e2c787e883af 0x1fa22c2c5850fd1 0x162c3f445898b12 0x161e2c387e88b17)) (q (w 0x14b22c6c58d0fd1 0x15942af452d8aca 0x15862b285608abf 0x138a237c56508dd) (w 0x159429544e38aca 0x14be2b2852e8a57 0x309a0f0c56503c1 0xd74367456589b6)))) (q (q (q (w 0xcee22f833a8d87 0xdc222dc68f08b5 0x135407c43718d1e 0x19562f4865481f3) (w 0x2f7a196c3550659 0x108c00c46c58d1e 0x108e0bc8be48033 0x60a0c0c6a50301)) (q (w 0x1a440ad41838d4a 0x1b4e1cb89dc82b7 0xe92341c68f0d05 0x7642c746d786b6) (w 0x18a432646d989ba 0x76c36fc0850e9a 0x63e2c2858f031e 0x106420b843f0851))) (q (q (w 0x1bae233864e8dd3 0x2962c480a50b09 0x222a37ac3f70931 0x22237bc5d90b32) (w 0x148c2c246f989ae 0x11fc254470788c2 0x14743a6895a8e23 0x764091858f032a)) (q (w 0x764091471788ce 0x2c743d784128e33 0x119c26b854f07ee 0x1ebc3118b828e37) (w 0x19cc2418481001e 0x255c3d743df87be 0x1c7634c83f7163a 0x1062392c4cd0f36)))))) (q (q (q (q (q (w 0x155c042863108d2 0x1344209446989aa 0x141433d455787ee 0x13f460645038a06) (w 0x14162a9858689fb 0xfe22a4c5490779 0x1c9e128822f11f2 0x36004800d042d)) (q (w 0x1cfa398c4610b1d 0x271444a8a45043a 0x26e04d86488e6b 0x42e24688210215) (w 0x148c39dc51d0851 0xf543a287508e7f 0x1a6423f86f48e87 0x151634985448deb))) (q (q (w 0x19ea249c6230925 0x10c4306474b8d36 0x12642ee871a8eb3 0x126623f869907ee) (w 0x1c6e240851d0fdd 0x110e33e8b2d0885 0x1afc0ed81c70dbd 0x10644a98aee8dbf)) (q (w 0xfdc36f85570b1e 0x1d7623385dd09a2 0x18c44ab81c50a09 0x10641ed82330852) (w 0xfdc2ab88c5161e 0x13742338b1d0d32 0x32ac49042338bba 0x10a22abc6810a0b)))) (q (q (q (w 0xf7438d8b8b1166 0x11a23afc5990cfa 0x23141fb84c1046e 0x8ce11984dd01fe) (w 0x2e4c00681f1004d 0x22cc30786b10c06 0x11a62cc8623165a 0xeea260c7870c41)) (q (w 0x17a4375476186da 0x1d96040846e8dd7 0x2123a9c7530a35 0x192a0edc1c703b6) (w 0xfdc4ab476785b6 0x4c43fd47698d32 0xd8447a476d825e 0x1dd650685708ee3))) (q (q (w 0x15123bcc8f1169d 0x10fc32245458aa2 0xd7458f443f8b5e 0x1e1600d83108f03) (w 0xc923c3c67f1871 0x259424e478b8702 0x8bc58c478f892a 0x8b4435479d8bbe)) (q (w 0x1ec635f8a548f43 0x19222f3c5e710ad 0x13742c745bf8b7e 0x1f1e23387b7839a) (w 0xbd412289770651 0x1fbe4b381288fd3 0x32fa3fcc6e50489 0x126e06983d30936))))) (q (q (q (q (w 0x5061a481410109 0xc94070821d0dc1 0x21523feca7d16ea 0x1afc41c48098196) (w 0xbbc35f83ba901b 0x206e29e8c9c9033 0x1afc40ec1d90781 0x14f440d87ce905f)) (q (w 0x206e4cb840a8f9f 0x12d41f987490981 0x21cc360865b0d42 0x2542b547498a7a) (w 0x1d24585881a812b 0x18741f885c50b9a 0x12d422b856b0436 0x226419282b50cb6))) (q (q (w 0x1b0435087f101da 0x14f434588730d46 0xec00182228e93 0x1c8c21a840b094a) (w 0x1f40ad8ad90dde 0x17342b587490dfa 0xad41f885c508ae 0x187419284b50436)) (q (w 0x3ac32d86a30d42 0x21cc360889901da 0x298c29e868b0fe2 0xee0f288688007) (w 0x4a20f2c8c10fa1 0x12da111c04f09b6 0x171218fc663063e 0xc9610d83211596)))) (q (q (q (w 0x10d642a8beb0615 0x56a04ac0950ad9 0x254239849507fa 0xff63cf87cc82b7) (w 0xa461fe836b0521 0x56a1fec2ef0771 0x14f4001839d0a26 0xe7c4fa44578d16)) (q (w 0xdac18b44a5873a 0x115c3ea87d1106e 0x1f140018397071a 0x12d644287d088af) (w 0x3a40d884a50975 0x2a641f944a58a7a 0xe5c25a45f38be6 0x12d622b87c50006))) (q (q (w 0x47c16187090f59 0x12bc0e58be90fee 0x1f443d187991962 0x2a1c06e83210faa) (w 0x1f141c684570522 0x12d43a08003072e 0x199c2e5411f8a7a 0x115e254886d0523)) (q (w 0x115c60185eb0c41 0x187425283fb09c6 0x196c1f8878d14ae 0x1f8c03e821b08e2) (w 0x6c449484b70976 0x1e6407487410686 0xe741cf853d0962 0x6c608f868b0006))))))))) (q (q (q (q (q (q (q (q (w 0xd0e1f88ad7081d 0x103e35c85f30cc9 0x1d1a22bc3fd0f59 0x103c1f98a571462) (w 0x1a845248a56881f 0x1eb42ea87ce894b 0x103c41884af87fa 0x14f413485110a16)) (q (w 0x72c0ad8473094a 0x2a1c3d1832106de 0x1f543e887e318e2 0xe7c1cb838d0a7a) (w 0xbd43458003073a 0x295a0adc1b1023e 0x146c56c841f0c42 0x6dc39b878d085e))) (q (q (w 0xe743d98a7f00fa 0x9a629e838d073e 0x15945ca8aab00e5 0xa421ecc4db07b2) (w 0x102c1e284ad0cd6 0x295c30e83250b9a 0xc8425b84710cb6 0x1f7422c84af0436)) (q (w 0x21c58583d907f2 0x1f5424584b104d2 0x14240b983970fa2 0x1a2c086814b0f66) (w 0xc1c6839f073a 0x56e0ad81b10a7a 0x56c134c4350f45 0x56e08f82f50a7a)))) (q (q (q (w 0xbd429e81cb04d1 0xe343ea81b1023e 0xd3c18540038006 0xbd4001815b0363) (w 0x3ac25b4003823e 0x119c32240eb88f6 0x23433385c0823f 0x1914233846107f2)) (q (w 0x56e2cc85d70c2a 0x162a134c4dd1315 0x2fcc3ab42918dbe 0xf661cb82e6864b) (w 0x135c207c4670b1d 0x162423384e0886b 0x188c214447b8b16 0x1a720efc1df0a3e))) (q (q (w 0x2a92114c5a10452 0x1b9a257c6af06ea 0x21225ac2cf058e 0x10120ebc1d7038a) (w 0x1362202c4370862 0x10c5b445659402 0x17ce199800e8087 0x10a230ac46d0151)) (q (w 0x4b441846218896 0x22c3f1412d8262 0x1a0433f80068263 0x1abe2e6816e8cb7) (w 0x141a35cc3f90b95 0x76c1e041918322 0xbf41d245078d7e 0x1c6202dc05d00b6))))) (q (q (q (q (w 0x14f4509405d89b2 0x167c11e43a588e6 0x25425181b6847b 0x14e43518a6b1762) (w 0x1b0634d823c836f 0x8a22f3c59d0bcd 0x1e1465042298bc2 0x2c7c57882f905f6)) (q (w 0x30242d947098616 0x1c8e17c830a8e33 0x120452181fb1665 0x2b6a0fdc5e50ce6) (w 0x18941c245e58996 0x10dc218840a870b 0x1bae35f86ea886f 0x2120e3c1c70e99))) (q (q (w 0x28c1dd418d831a 0x137402581288147 0xef40e383ba8e6f 0x175453641c78d7e) (w 0x1d263a683be8e83 0x28a23abca7f0875 0x13742c647858602 0x18c23d478d88ce)) (q (w 0xb0631482c080c7 0x2a60ea82f30151 0x11ee2cc85d70b69 0x12b43ca8bf50635) (w 0x1e7e0cf8a688f2b 0x362003c013000d 0x125c00d80ad1152 0x1c3438987df092a)))) (q (q (q (w 0x4c3858a330dce 0x526004814881b3 0xf5400d80170235 0x1b142a08188802f) (w 0xe2c19343d581ca 0x1c3626b871a8e17 0x1c6e23f84cb0951 0x218a3abc6e10ead)) (q (w 0x157a3e6c3dd0bb2 0x2b423e7c5010326 0x12c3f7481b8d02 0x1fbe54b89e08097) (w 0xc7e53b831f0651 0xca626e81d90251 0xf560cf839f07a9 0xd1a116c22d1279))) (q (q (w 0x9d4394483396fe 0x79e35881e68e53 0x18ca358c357101d 0xd5c367480f8d4a) (w 0x1a6c4b886b886af 0x49241cc5a1046a 0x11ba41ec1231512 0x143c24a40a7814e)) (q (w 0x132c1b9484188ea 0x21765fc87d086e7 0x1bfa42fc50b0929 0x15ba433c1a1036a) (w 0x14e4569486b89ce 0x13b4274856a90db 0x21ae435857089db 0x21ee30386090ec5)))))) (q (q (q (q (q (w 0x12ca442c36d0fa1 0x2a543e84889818e 0xdce23f83729133 0x1ce604a8bb10e71) (w 0x306a0f5c36d03d5 0xdb43dc48a58106 0x235617487b8916f 0x11e393822f008d)) (q (w 0x1c9e5d880950dfd 0x1632130c2a704c1 0x5dc3f842a783ae 0x14fc49a417782f6) (w 0x1fc60f9842882f7 0x3a103c2070f71 0x204c3dc48d78b42 0x3014240862091b3))) (q (q (w 0x7fc3dc48dd8526 0x1d7e26b875e83ff 0x188c34c83f90b89 0x154c3a648df9632) (w 0x1afc36f864f0b16 0x23a6314808491c3 0x45a36cc4670db1 0x1a743f348ed81d2)) (q (w 0x86c2e687dd0b32 0xbcc32448f18baa 0x174447887ea91eb 0x2c441008b8691e3) (w 0x204c66381370636 0x4de1a787c50536 0x21c09b89791539 0xed40e68423098e)))) (q (q (q (w 0xe3404585470f46 0x1d7c3f187d508e6 0x1fb400186bf09ba 0x1a2c11f821f0f32) (w 0x17340b788f10ba2 0x1eda11fc5990436 0x1864607815b03be 0x1f8c23387d50116)) (q (w 0x13d417687f082b7 0x1b7c36c858d0a12 0x1f8c26e84b102b6 0x16320adc4670926) (w 0x137436f86d909ea 0x147c3db41df88ce 0x1f5404583610f46 0x2e2c3dc842903be))) (q (q (w 0x56c3e2829b1026 0x1d7c23387e30926 0x16643cc87ed0006 0x5bc47885d1047e) (w 0x56e2cc821b0b9a 0x1f8c08684b100c5 0x8fe28f87f080c7 0x240c06484c78f46)) (q (w 0x1f5436f80630a12 0x119c3f184930026 0x23c43f680030ebe 0x166410d85cd02de) (w 0x4c3ea406382b6 0x1afc3af87e30a8f 0x56c03187ed0006 0x23c42e6821b02de))))) (q (q (q (q (w 0x18e2ea87dd0b32 0x56e174836d077d 0x5be0748aff0f81 0x18c174c5d10fd5) (w 0x1b14211818880c7 0x6262a0839f1466 0xdb6269847f0aad 0x179a153c467054d)) (q (w 0x120c5f183f9041a 0x1764466420d88fe 0x1a0425e45d9842a 0x18662ee89aa8bcf) (w 0x10fa362c9730f71 0x184e2eb843f8c26 0x1d7e23385dd0dbd 0x16923dbc0d7110d))) (q (q (w 0x16964e286bd0436 0x26ac10d861d0f55 0x171e1fb86990b8e 0x1f1203ec07d0d51) (w 0x1f8a354c29b062e 0x1eae3f387dd0fca 0x1ee234ac6950fd9 0x2523d8c1d90f62)) (q (w 0x1c4c38187730a9a 0x287424b87df0e2a 0x22c4007454d9206 0x3e41fb85e10452) (w 0xadc42847158d32 0x9c41a342b7856a 0x99e13387b884e3 0x70e04181c310a5)))) (q (q (q (w 0xffa3b9c20b118d 0xb437047c1803a 0xfcc0b7874711da 0xcac4a782ff0602) (w 0x2f449c416f81d2 0xc060198a9285ff 0x1ee2195c7f31609 0xdd43dc437786ee)) (q (w 0xdee1bd87b886eb 0x1ee2101c2030f71 0xa543dc42e585ca 0x84e10987b8852b) (w 0x1ee2107c20f0f71 0x8143dc41fd83fa 0xa5e14b87b8840b 0x1ee21f9c6170f71))) (q (q (w 0x9fc1bf46118c22 0xa8e15187b886ff 0x1ee214ec29d0f71 0xa7c3dc407180e2) (w 0x9ee13f827a853f 0x1ca13bc27f04ed 0x9fc10b407384fe 0xb8e17187b8842f)) (q (w 0x1ee2135c26b0f71 0x9bc3dc406d80da 0x1d613f807484df 0x1ee2175c2eb0f71) (w 0x1a43dc406780ce 0x185e44787b880d3 0x1ee23efc93f0f71 0x26143dc47e5930e))))))) (q (q (q (q (q (q (w 0xb6e16d87b88fe3 0x1ee23f9c27f128d 0x26343dc4813937a 0xb6616c87b8911f) (w 0x1ee2458c9b90f71 0x236c3dc48cd94ce 0x23b652c87b891b7 0x1ee2178c27f05e1)) (q (w 0x21fc3dc48f195d2 0x23ee4cc87b890ff 0x1ee23bbc7770f71 0x2e143dc43e787ce) (w 0x21e643c87b8920f 0x1ee2408c8110f71 0x1e9c3dc4815902a 0x21a613f88688f4f))) (q (q (w 0x1ee2058c0b10f71 0x9fc057407980f2 0xc1618287b8815f 0x1ee2132c2650f71) (w 0xb5c3dc45218a42 0x5860b087b885af 0x412430c8610f71 0x9fc10c410584fe)) (q (w 0x57613f815c8433 0x1ee20f5c1eb0f71 0x2e9c3dc486590ca 0x244651e87b89213) (w 0x1ee20fbc1f70f71 0x9fc006491392c2 0x182e30587b8801b 0x1ee230dc61b0f71)))) (q (q (q (w 0x12fc3dc462d8c5a 0x90612087b8897f 0x1ee23c4c7890f71 0x12bc3dc47618ec2) (w 0x1d9e3b387b8895f 0x1ee201dc27f0075 0x10c3dc427f910a 0x22165e187b88087)) (q (w 0x1ee20adc15b0f71 0x86418c461f8c3e 0x245e0fe80268f73 0x2f8a120cba50481) (w 0x2466430831b041e 0x225c30d88fb17c5 0x7f45f1491d8cee 0x69c41341fd841e))) (q (q (w 0x247e48c84ac904f 0x11de23b80c1092d 0x14aa03bc0770f31 0x3b4385446588ca) (w 0x125e1b5854881db 0x76a385c2f50f95 0x153c38885891282 0x1c4635f84cb0a3a)) (q (w 0x2e607180b90229 0x242a071c6231019 0x132c2f2858f078a 0x1d963b286488bcb) (w 0x1f2409c55d1025 0x11643a082110552 0x24ae35f86d89217 0x1d9a39bc7370109))))) (q (q (q (q (w 0x3e4007492d88c2 0x11fc29342298452 0x1df647d877c925f 0x23fa115c6810455) (w 0x44c06d49359812 0x324c124801505f6 0xb2c3918c8d1266 0x80c49040db86ba)) (q (w 0x24ce26d8bc08e47 0xd1a025c0810095 0x19f42db826b04ea 0x76c0ad4275916e) (w 0x13bc3e845b78d7e 0x1f9c62487d09273 0x74c3d1493d8f32 0x135c3af840e83a7))) (q (q (w 0x1b463780b0927f 0x48c02488b48163 0x1e8a024c1d70252 0x22ec10641238a4a) (w 0x9442ed85991712 0x8a634c8228841b 0xf741be84831579 0x444494437d8cfa)) (q (w 0x1e8a088c21d10aa 0x2ec426041cd839a 0xfdc01486e88983 0x13c2f48b1d0d32) (w 0x15143f6402989aa 0x1ba63a6882e8a8b 0x2a0a41ec0f71079 0x1484120404b8096)))) (q (q (q (w 0x9c61388bc88483 0xb5a290c0030fcd 0x99c4424205840a 0x1b3c3e542d786ea) (w 0x22ee35f87d4916b 0x1f2a11fc14b047d 0xc3e549438a42 0x325c1c287ca928f)) (q (w 0x30ec3d187c7047e 0x22c3f6827d0d9e 0xf2c58f43858916 0x2d1412c812c8f8f) (w 0x7641e1412d867a 0xcf610d894c84b3 0x1f4e3e980070fc1 0x6323f0c69907f1))) (q (q (w 0x6361978331046e 0x174a4a8c6290c8d 0xda43cc45d3872e 0x1f524a9c7e30fce) (w 0x76c1de495780ee 0xe5c341495b84ce 0x19f429188be8d07 0xdce3458372917f)) (q (w 0x19cc33c86a50b49 0x25861b581c68b4b 0x19b42428b9d0e3d 0x1a6c1fb80f91156) (w 0x1f8c00987990fba 0x22ac050496b8baa 0x25ac23f870f07ee 0x17443f585cd0476)))))) (q (q (q (q (q (w 0x1a1c2e340a18fce 0x17542e687dd0b32 0x2843e587e7071a 0x37419145c78fda) (w 0x1f4c3ed847f0a4e 0x18c1c687e70b8e 0x17541d180a10f96 0x482050c7ed0ba2)) (q (w 0xc8c0cb813701ba 0xd8426e83b50f46 0x22c48887990596 0xc1c37c87e30026) (w 0x18c2cc85d10b9a 0x486001870f071a 0x18c0908afb0f89 0x1f2c17480a10fda))) (q (q (w 0x104c3ec8c808243 0x37407b894f07e2 0xc8e2848902826f 0x13742338137136d) (w 0x166434d8687074a 0x1e8a09bc0130f32 0x21a440a45278812 0x30c409b869f0a4e)) (q (w 0x1f7404580130f32 0x1f8c0458c311746 0x1f4209bc5d50b9a 0x1f1424088a9187e) (w 0x166434d87cd173a 0x4dc2ea87dd0cfa 0x149e3f680a10242 0x1d2c2e3c4f90959)))) (q (q (q (w 0x2e741008be30fa7 0x1f341ee88bd0bb2 0x19f42cc85270e1e 0x1fb40508121026e) (w 0x4860388aac8143 0x4de48b81fd0955 0x2862e880a10fd5 0x1a72025c4db0095)) (q (w 0x7f633586691066 0x19fc5c581df0851 0x1afc23384930b32 0x1443b4893683bf) (w 0x134411984190b1e 0x119c3af86bf07ee 0xab43a583688467 0x166429a855304e6))) (q (q (w 0x9ce3f382e90cfe 0x13e43a5816f0f95 0x10a4139858b09ee 0x8cc0ef87990fce) (w 0x2e2c3af84670926 0x17542e6823b0bb2 0x19fc2cc87ed0d0e 0x1f7435f87e305d2)) (q (w 0x10342e2416f8baa 0x9ce17082bb0c92 0x502156c46b11e9 0x180c139827706d6) (w 0x12e20a0c623055a 0x1034324874d16b6 0x5043378b191172 0x218c00784290c46))))) (q (q (q (q (w 0x176446c823b0b56 0x2e6c2cc867f1716 0x5062cc867f1716 0x2e02139c69b0749) (w 0x1a7c13987e707ee 0x122434d874b09fa 0x1f2c587852084e7 0x16642ec800f04e6)) (q (w 0x89c58642738cfe 0x1f9c3e88699090a 0x18e0318003138a 0x2304314827b133d) (w 0x18c3e5890f046a 0x8ec3f182730402 0x17342cc88d90cfe 0x5bc3ee8141084e))) (q (q (w 0xba42ea87ed0b9a 0xdec46a8be880c7 0x4861ed81208283 0x10a20b7c8930f45) (w 0x9ce5ce8c070242 0x1ac0378271001d 0x19a4006834902be 0x2e2c1ed80ef089e)) (q (w 0x1ae5ce842908be 0x1f9c49d83f10d19 0x1ac58e862308d2 0x8ec035c16f04e6) (w 0x144c3d185990b9a 0x9c62ea85090fba 0x17ac58e8c5d1881 0x4f408180b684e7)))) (q (q (q (w 0xe9400787cb0fce 0x199c0ff82130c66 0x166443187191486 0x2c4c00241038d4a) (w 0x1214411862909aa 0x310213bc6871356 0x1f9c29e8473094a 0x9cc090842904ee)) (q (w 0x1a9417b88c91812 0x9ce34385990fa2 0x1f74139836f04e1 0x144c288850b0f46) (w 0x9c62ea85cd0a12 0x173411d836f00d5 0x1e8c2ea87dd0b32 0x192429e8b6080d7))) (q (q (w 0x9ce58e86230fce 0x40c13b83c51571 0x302409082730852 0x1f4435288c911aa) (w 0x16642e687a300d6 0x1ae2ea87dd04e2 0x40e4c081410f31 0x1d3432488a711d1)) (q (w 0x2e7422f844d18de 0xdbc0b781cb0a56 0x23244c087d10f32 0x17543ee806b0206) (w 0x173413889550f46 0x1f8c3f6806305d2 0x2352035c0630f8a 0x2e74081c64f0966)))))))) (q (q (q (q (q (q (q (w 0x124c11f87a301aa 0x1f9a090c6bf08ce 0x163426881419206 0x1e8c06a812109ea) (w 0x1d7c2338493047e 0x1afc2e685090e1e 0x3542598c088243 0x1afc23380d50206)) (q (w 0x2ab403782168207 0x2e7457283db01de 0x65447689530852 0x1f42037c5350ac6) (w 0x302444980ef9192 0x40c3d1806f11c2 0x163c249858b09a2 0x8ec3af84670db2))) (q (q (w 0x1f8c09087dd0d7e 0x1754174806300d6 0x1f5403187c50b9a 0x12043e940638142) (w 0x1ae1ee867d0b32 0x1f9c3d584cd0ed1 0x1c3403587cb0006 0x122c2cc888b173a)) (q (w 0xba403187dd0fda 0x180a031c5cd0baa 0x1d9460d406b96fe 0x18e4283406f8572) (w 0x188c599851d11c2 0x28633e88630c52 0x1ee2081c9e90f45 0x1afc49f41218d02)))) (q (q (q (w 0x1674100885684e3 0x13442a7858c84e7 0xab635f875c84ef 0x12a215dc1730f45) (w 0xda624084d90a3a 0xdee34089190951 0x1912206c6811231 0x29fc35e40a7814e)) (q (w 0x11363b182cd140a 0x962227c34f0d9d 0x1fb212cc2ef0d7e 0x11444b444858aaa) (w 0x14d406e856f0232 0x177437a83f710b6 0x22fa244c4cd08fe 0x22cc21480190cf2))) (q (q (w 0x1c3426b83dd0bc6 0x2cd42d444a58cfa 0x10b421885ac89a3 0x84404c8248885b) (w 0x10c65da85a68133 0x10a0bec17d1085 0xc2a021c2e50bbe 0xfe2172c311194e)) (q (w 0x1e8a030c94b00c2 0x1194020452186ea 0x5a404282db027e 0x119640b806d18de) (w 0x9b2293c6871445 0x21d43f685350d2e 0xd7404588b50fa2 0x5ca136c8a90fc6))))) (q (q (q (q (w 0x3c40b806d08ca 0x1fb443a84af0c2e 0x3a0b9c87906ea 0x14f43f387c90162) (w 0xdd443c8173000e 0x1e6459887a304da 0x22a43e887e30026 0xdd4058426d8f8a)) (q (w 0xdd407b8cb08163 0x3c3e487e7128e 0x21e40b980070162 0x4c3cc8b310f46) (w 0x1f1464b80b18fc6 0x1a5c62688e282e7 0x22c3f686c30f96 0x4c3cc817306ba))) (q (q (w 0x22e13687e30f8a 0x6d443382b1050d 0x1bec25a83b7075e 0xc2c17c88810dc2) (w 0x2ad43a8417386ba 0x6d650e830f11d6 0x175c2cd86230b85 0x19f4212801884db)) (q (w 0xcbc05183308033 0x34405f87fa8147 0x5843f289d6850f 0x58433483e482c3) (w 0x58643c8241001e 0xe8c1a8834f00ee 0x9061ae835f0f46 0x4e4007806d1109)))) (q (q (q (w 0x109c13783050f4e 0xd7443c834f084a 0xe8c1a8835f0f46 0x1c416b80848563) (w 0x1f7c13284290272 0x2c411f4265974a 0xd741a7826516da 0xe8c1a8835f0f46)) (q (w 0x582058c2b10482 0x4c3f187d106ea 0x5865c788a90f46 0x15bc2e784010f01) (w 0x2440c386ef007e 0xb3c5c781730dba 0xc341d883b70596 0xbe464680cb0366))) (q (q (w 0x2c40b087eb0616 0x12d45408448807f 0x532048c2cf058e 0x1fb443a853504fa) (w 0x6bc0878a0f096e 0x1f2c1268091076e 0x198c46487d10d86 0x2c4185888105f2)) (q (w 0x58464680cb007e 0xec40ce84b48123 0xc2c4408091075e 0x58464680cb0162) (w 0x173c24c87dc8123 0x132c25383c50b52 0x1f8c29280910fce 0xfc5c787a30026)))))) (q (q (q (q (q (w 0x2c43f5830b0cc2 0x2462a887ec807f 0x1e8a087c9a50fd9 0x8343e5414d971e) (w 0xb2c1a987ad0d86 0x5141db88c90fda 0x1f8c01f80b10366 0x1c6a0a2c1610026)) (q (w 0x1f2a0b9c5250cfa 0x4c3f1820d0a76 0x1eb438780da833b 0x1fb40b987e7033a) (w 0x5840a6814b00c2 0x1f8c01f8145094a 0x2d1c07740618026 0x58401f83e300c2))) (q (q (w 0x36a030c0130fc6 0x7ec2d787ad0b9a 0x12b433c8481173a 0xfc33e88c90fa2) (w 0x51429281610296 0x1840a680130fc6 0xb241c183ac807f 0x94425883f880c3)) (q (w 0x211c1be40db91c6 0x51626c84a681df 0x12a20a6c0e9063d 0x19cc33385730aee) (w 0x5ce12582b882c3 0x3e2003c0070fc5 0x1a6c3ce40f98d32 0x6be340848c833b)))) (q (q (q (w 0x1b3a0fdcbe31721 0x19a4113420d8162 0x8fe2ef87a0844f 0x124a120c68110c1) (w 0x1a44075424b8bae 0x18e357806281d7 0x1762128c2ef0dd5 0x1acc40242658b32)) (q (w 0x96e181825a84fb 0xf7a158c4cd0e39 0x1a2465142b98bc2 0xb5e23a885e858f) (w 0x184a153c4dd054d 0x17443d643058b32 0xc7e340891e861b 0x3b213ac1ff04e9))) (q (q (w 0x1a6c0c640ed8d22 0xab624c82ac831b 0x108a1a8c2fd0f15 0x175c23443538d1e) (w 0x11e06d804686bb 0xa420bbc17902ed 0x2441e41798d7e 0xd7e1ce87b48523)) (q (w 0x5321bac6870d75 0x136c38b414d8d22 0xe0e340879486fb 0x10ca02dc35b00b5) (w 0xec49a439d8baa 0x62634781888077 0x1cda1d6c4a30e4d 0xd6c09643df83ae))))) (q (q (q (q (w 0xd6e34b87ec825b 0x1fb21f2c6ab0fd9 0x1a4c3f644238d5a 0x10ce36a87ec884b) (w 0x1fb2224c6270fd9 0x18ac3f644658c4a 0x11d62ad87ec88d3 0x1fb2246c62f0fd9)) (q (w 0x15643f644938d6e 0x12be36687ec8933 0x1fb2292c6c90fd9 0x1b1c3f6453b8d96) (w 0x154636887ec8a9f 0x15822a9c6b50ac5 0x4ec3d145558d6a 0x4f609e87a28277))) (q (q (w 0x1e8a0afc15f0f45 0x58c3d141398272 0x4fe09f87a282c7 0x1e8a294c5290f45) (w 0xde43d1407180e2 0xdbe1b787a286f3 0x1e8a0e5c1cb0f45 0x73c3d141c98392)) (q (w 0x1b603687a2839f 0x1e8a034c0690f45 0x6f43d141bf837e 0x147e28f87a2837b) (w 0x1e8a0e8c1d10f45 0x5b43d141c18382 0x5c60b887a282db 0x1e8a0b5c16b0f45)))) (q (q (q (w 0x52c0a3416982d2 0x1d60a58074828f 0x772296c14b0a59 0x52c29741dd8296) (w 0x7860a581e08a5f 0x14ea0a5c14b06fd 0x2121bfc6690cce 0x1124325455988d2)) (q (w 0x11a4292455b8aee 0x158e16f881e8ac3 0x153c2e5848507f1 0x15522b9c59f08ca) (w 0x21d42a84577832a 0x166e09184a68b17 0x21222cecb971091 0x122c38445ab8a3a))) (q (q (w 0x47e2ee811e8bb3 0x178e29a80dd00f5 0x11fc26584851361 0x184e22485368c07) (w 0xad615a88a30e9d 0xd221e1c1cb0785 0xbbc1e14625827e 0x2ec40d589d88787)) (q (w 0x10f20d5c68706ea 0x182428a805f0792 0x24bc2bb86f480bf 0x189e2d0867a8aef) (w 0x10662098aef0831 0x15bc21786a11419 0xbc43f985c28c57 0x18ce17089508c5f))))))) (q (q (q (q (q (w 0x50e21481431329 0x14920c8c1950321 0x11242198195884a 0x108c1f284288c73) (w 0xc62348c6390d1b 0x260c0b985250cd2 0x112421984250d22 0x1a4e1bc83be82e7)) (q (w 0x14bc2bfc57f0781 0x1a5e32683bb06f2 0x22f42cc841114a1 0xddc1dd40898112) (w 0x2042378089179a 0x1a0428e86270472 0x13dc213864d0c8e 0xde41dd40898d2e))) (q (q (w 0x19342bf80890a5a 0x1f4426287e68113 0x20ca11cc7990f96 0xd1a208c69b0cde) (w 0x177420d442786d6 0xde40e3441b88ce 0x14b61ad853a88df 0x12ba231c67f08c5)) (q (w 0x1514214469788d2 0x20d234fc6db0d1a 0x1aae2f484670d7e 0x1f52349c1d30d25) (w 0x1c22446ad800e 0xc62357c7d51812 0x1abc34089af052e 0x1abe1bb81c6852f)))) (q (q (q (w 0xd840984297852e 0x122c22487d50d6b 0x20bc2fc84c7052e 0x1cec3f146b78c6a) (w 0x1ade2fc844b0d6e 0x17e435dc44b0e75 0x3c10083188d8f 0x1a6411c46c98cfe)) (q (w 0x19fc2cc8463100a 0x1b2c23485068d97 0x13dc27c8297179a 0x17e431a86b70852) (w 0x127231ac9610896 0x11ec1e287990192 0x8543f1867f0a12 0x10a428f86350d92))) (q (q (w 0xa5c5e686b70d8e 0x1e6214bc5f90896 0xa5c4ab447b8a8e 0x302214bc6b70d8e) (w 0x1276003813106c2 0x22e411b863b0a0d 0x7c20d83f9065e 0x127c41c8319001e)) (q (w 0x1d2c2f384a10906 0x17f434082970d36 0x174a00fc6bb0bf6 0x212c34787d10d4a) (w 0x147404181231576 0x248224fc2970f96 0x177c0b9849f1836 0x17f445c8b4f0c76))))) (q (q (q (q (w 0x7c35d85ff0c22 0x127e2d687ea82e7 0x17742a3c4bd07f1 0x1aec2fd85fd0d02) (w 0x12e404445d382e6 0x22bc655888d0113 0xfe4265847f0c4e 0x14231ac6810d7e)) (q (w 0x189c250841b06fa 0x163404489370016 0x119c3af86ab09ae 0x5cc2e985c30c6a) (w 0x147435f82970896 0x17ec2fe860f0d02 0xc62044c01f0d76 0x19320b9c68103de))) (q (q (w 0xa5c0b984b90afe 0x16b20b9c01f0d7e 0x1eb430287eb00c6 0xdf4028841b078a) (w 0x135c2c689371036 0x17141fc84670ebe 0x147435f829702e6 0x19cc35d85fb0c1e)) (q (w 0x3a028c0890d32 0x18e34081f91582 0x1f443f3899d07b1 0x1f2c30287990fd6) (w 0x13642ab4173884e 0x1442e685dd02e6 0x19cc34c842500c6 0x17fc2fe860f0112)))) (q (q (w 0x48200fc01f0d76 0x7c308860f0bbe 0x183c3dc40518d76 0x1aec00f86810c22) (w 0x16e42bd864c803f 0x14400f82ef0d56 0x15fa00fc6bf052e 0x1382028c6bf0c7a)) (w 0x13e4402858d0d32 0x19fc29886c909ea 0x183c22584c70b32 0xc7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69825498636343),(2,8117522257818525302825),(3,125358553686081),(6,810740302977589293),(9,5704785945),(11,97926090784102505085403161),(12,1044961022799683789),(14,3136275280045185146885),(15,8744752103566918197344),(18,116561655931021),(19,108312969625746),(20,7933005280784667582517),(23,257522057127391598361331253252),(26,3837359656632313913361),(29,9003042522449245085736),(31,4362510361),(32,62870636594534725597626501),(33,92919001292844),(35,1099004216583053481),(36,7969817694243189366880),(37,959377234502017177),(38,972888033719558289),(40,1067474621749010528),(41,1026932878649893001),(45,38385682434772233886081037),(46,959372833770881120),(47,30528955973949992600969245),(48,2398346977998631411744),(49,2854818011149395128595007278196071293908975712),(50,270246217769000985),(51,79724056453164),(52,79724055724060),(53,619041959436878880845826687143),(54,77524495597596),(55,39549320097733549837842482221934747745),(56,112709404557340),(57,918813498284212269),(58,918811848412078109),(59,14228324417),(60,905323042246434860),(61,999917328870744214),(62,2361403943108284235792),(69,116560312934465),(70,604186074354943536047022768328),(71,100059920719931),(72,122610244370528),(74,53332622934033),(75,262472608174219037550970257440),(76,257516011723327590697290416153),(77,8781713156155114659981),(78,1044928031409709095),(79,118209782333584),(80,72242025630137906024161376),(81,1153056757490614455),(82,9445732885817342435424),(83,77380034168492422027870305),(84,7674714813513627435144),(87,131403116503085),(88,4362575925),(89,46732935602201),(92,391830761713639443),(102,29319587252308867337625620),(108,1967621538213512563889532595044375),(109,1031434278112927897),(111,135252212490403),(113,8707921676259642646624),(115,1031423832282701960),(117,51682885427219),(118,391848905400533023),(119,1031441426146467993),(120,26307264583),(121,1031441426146566290),(122,959369535638675603),(124,118210990121107),(125,100616455315609),(128,16376045629),(129,117110941851676),(130,105565599014957),(131,609131789255712101706524459154),(133,73752592536779441575239816),(135,1126035162745782367),(136,3837170494450901999641),(142,19647000130797662296588317),(143,1153052362329890912),(145,121510329843740),(147,574473397570472579474476269700),(150,2474716437905710527022806400737296),(152,116556755902524),(153,292766415063457833),(154,31435797957649000340537348),(155,73752444949298459689762860),(156,102815008776220),(157,102814740275228),(158,120406926319644),(159,120409073868828),(160,117653918883860),(161,1053954473662292115),(162,990909029164458080),(163,981871590588432413),(164,981886983952621701),(165,864795044786577437),(166,423386197419933721),(172,454916894383218741),(173,1153027620029595692),(174,130307430506541),(175,88521089064988),(176,1112511717802909792),(177,121506437898268),(178,4685752250888431706147),(179,117112149811369),(180,846764701211787292),(181,990879889287643164),(182,990895282853199900),(183,120409476784156),(184,990895282450432028),(186,53332018634781),(187,47832447066143),(188,8560289170278747480160),(189,4353868498393568370719),(190,3320801258230648078359),(191,3837377677627759173657),(192,4686004452467564494879),(193,4686004452467564494895),(194,1384502),(196,572010485164466207),(197,1126003273486311583),(198,12282241168),(199,77379812735497147650678880),(200,9224362949183414722711),(202,140754267521150),(204,24483552076573310716084228),(206,15772082345),(209,184663529318694929),(213,314473646127131480486431670301),(215,990910129817165977),(216,12684009522),(218,262474724126489797424685948948),(219,2576158202832879230024796780855320),(220,972883633726759057),(221,29016581061176261829951504),(222,88521357598748),(223,106113677910044),(224,88521357131804),(225,7969961819876625735833),(226,88521357598816),(227,12953550944),(228,88520954880028),(229,106113677860892),(230,88520954478620),(231,106113677795356),(232,88520417607708),(233,106113677393948),(235,95668317397088),(236,106113677860960),(237,106114550341728),(238,7084274890716094791709),(239,70126147051763891229106272),(240,7084274890715557535773),(241,8560226109437931724809),(242,1098984424098529338),(243,129205234262179),(244,436884901204434973),(245,1103488024128643116),(249,121509792972828),(251,102815679930412),(253,8117540287061851127940),(254,606660744880379261779556352168),(255,125905155678252),(257,99517145063468),(258,56826413392393991502209068),(259,125905424130092),(262,4362526773),(263,99516876365868),(264,40135395975193),(265,125905155432492),(267,6641584561993418833965),(268,1026913085091373101),(273,959377232891216025),(274,118780688402291256329445394),(275,138004078862523),(276,968384432145899652),(277,959369537115201580),(278,8560194570495102099609),(281,574473397164594666407801684064),(284,963872587053727871),(286,1108019664524034235),(287,11745435784),(288,959370086870966316),(293,140753260814544),(294,974901),(295,92917255905343),(296,1062960025931423840),(300,869298093518168160),(301,3726508045506934284323),(304,10994736876432382058530),(305,12282282134),(306,1099004216650145925),(307,102816082649132),(308,905316444572688480),(309,102815814148140),(310,135255702675622),(311,129205167022124),(312,990909029500330080),(313,8560320691627378516131),(314,71335072925421716334993452),(315,77379333097628834548940896),(316,257508152672450893484891701252),(317,1053944579064422445),(318,9076897086833690108051),(319,106115556130860),(323,32039854976023651869237269),(324,12282150951),(325,14429905043),(326,468429893161000965),(327,3579060193705750372372),(328,7969894260384589881491),(329,1031443076219551945),(330,103915728445484),(331,1076490617901981792),(332,3726679198787327827993),(333,16442490932),(334,8707709976289287110700),(335,8707709976289286914092),(336,1071986467646546096),(337,8707709976288884260908),(338,1099008066820055204),(339,9445732875369163464800),(342,1026938926030921824),(344,995413729444700357),(345,2393470426779775550215495604109316),(346,33551528871986336673333287),(347,61026586763311),(348,959382732597141673),(349,990895282853085212),(352,96768768688294),(355,572010484829143062),(361,1807988108998335512592),(362,14610042008051426533401),(363,53332421550148),(364,106114751643692),(365,11879563308),(366,106114751733918),(367,11879653534),(369,106114751733804),(370,3099323249499784282116),(371,391847256133091353),(372,15301681193),(373,11879456812),(374,414379000178581533),(376,128654337433645),(383,382836206574133256),(384,468399103009824785),(386,1153055660999221453),(390,11275149413),(394,125906699329699),(399,8117526766917590097964),(401,121501874036756),(402,262470491963635310554046103580),(404,905329638242320480),(405,1967609152768379900019049943400452),(406,35738087579677),(409,1107986124788408467),(411,2211040168855196320757216541032452),(412,122610110759111),(413,1153052361860161737),(414,91818415685673),(416,11145265866102550199589576959313884792795395473424),(417,604181237950562687090078498903),(421,4706034071859358017216322455412756),(424,531460494117494822),(425,69822679621663),(427,32439284441133),(429,16577388670),(430,9003069579789325467816),(431,572022027553480751),(435,14610109570293113913372),(436,1098998719897084000),(438,68916704777362242006098016),(439,106115557187612),(440,69826370822199),(441,7933059288241168408631),(442,69827176546398),(443,106115557138476),(444,106115557138460),(445,8117540287062321045548),(447,140753931845758),(449,586852495510515058780119990453),(450,60754167571713968986095669),(457,1783460091014864912),(462,25994598666127404395864080),(464,19345137664825822487494672),(466,609136625364445089288615026773),(467,125908377051269),(470,118479416344732413582884956),(473,572011034249224245),(481,9445602263832808595484),(486,122608030015634),(490,572010482681241625),(491,454916894383251476),(495,905319193217540192),(496,262472608247996990152738324496),(498,16846250110),(499,1044961021389742124),(501,1099008066819793060),(503,3837359667075728220177),(505,15906480172),(510,106115489931424),(511,2109551354649899800941963736416260),(513,274854727284923246583786840103),(514,490949539156009030),(516,98960409075741),(518,959382731724595244),(519,9445723876418057928800),(520,1112492474604257447),(522,8560226109437932511365),(524,574473094970082798742581878982),(525,972888033585070176),(526,436884901540003869),(528,436895898468065305),(529,16846119038),(530,2023550),(534,57181383303245),(535,53332622811168),(536,3984965149812008083494),(537,17248559230),(538,9445723874768790487136),(539,490949539156008968),(541,292172589650920822259486687236),(543,77380255538428507475165389),(545,8560320698775345209508),(546,8560284664479895593096),(548,1958014),(550,21103969179243074112465428275188310057),(551,12684025909),(555,106115489857576),(557,69825297080375),(560,14027432032),(561,1126025815018365109),(562,16040943742),(563,14027399264),(564,16040452222),(566,14026940512),(567,106115019571228),(570,122610245099646),(571,50583239368723),(573,12886147157),(574,8052418699641302172941567645597700),(578,122609975935072),(579,62870636617056572025176197),(580,7933059328923165523993),(582,131407411535998),(583,29140413784069),(584,59380608049187),(585,141300197212256),(587,1153027620029767833),(588,122606217838688),(589,3837377681477190524933),(590,1067469668442710045),(591,125351574175812),(593,4686022498754461663263),(594,125908377215072),(595,120960776315076),(599,140753462083710),(601,29140078272532),(602,1783461189855322142),(604,819752450236145826),(606,1126034062429577429),(607,1153027620029538348),(608,119688342164347043697213534),(610,572004985391734809),(611,128657692295196),(613,119311441764448),(616,2109620692289491346781998122418180),(617,119311441272928),(619,119311307448416),(620,119311307055200),(622,119310501748832),(623,65289927174386122902151304),(625,977398780306587745),(629,9076843043637826224294),(630,53332421533776),(631,3959857181),(632,314454603663674941288128651268),(638,1108019663920160987),(639,571992890830938144),(641,1108019663920128155),(642,73752887684684622807498933),(643,106114684665952),(652,3911142140323983622172),(654,121510733455456),(655,121510732496924),(656,103916398542876),(657,121510330736736),(658,1153058960071049342),(659,69825297129531),(660,121510330736668),(661,995415378645057633),(662,1153058958459986046),(663,995415378107310109),(664,995415378645057565),(665,1099008066820088009),(667,130855172645030),(669,1153058960070918270),(674,1153058958258192480),(675,9224471039422963974343),(676,140750441906329),(677,8449514079107024347161),(678,2555823798236161842001762878414868),(679,9445859000902036996222),(680,1126035162746568830),(681,1004422578033639551),(682,1004422574275289185),(683,8412688192243150422197),(684,131402243899518),(685,77379960322961083816984672),(686,106115154321561),(687,1004422578033639521),(688,1153058960070533246),(689,9445804936813304160414),(690,65592084716189600811827259),(691,7933059328379047977113),(697,633900867054697155211606081632),(698,122610378874976),(699,8043748807168727441505),(700,122610110439520),(701,121510599204960),(702,141302076940384),(704,141302076547168),(705,119311038685280),(706,9445732885817342951520),(707,8191345279406278180960),(708,9445732885817342558304),(709,1108016365116547198),(710,9445732883617782431840),(711,9445723876418527690848),(715,5638811945018398323523224925822997),(717,972894630654509084),(718,1098998720098902044),(722,63778142467346905971515447),(725,1098998720098902112),(728,905320293467455641),(729,1062977070777794724),(731,869297544097431596),(732,972894630923641001),(733,117110539198492),(735,8707908152267023712423),(738,130857454583974),(739,9261364523722092462276),(740,34088551882774),(748,7858781405291685052469),(753,968389382095233047),(754,42540245317819203847910484853735890952),(755,1126024166086713525),(761,9076622334267246190724),(762,604183655912936430036950655113),(763,360328107062009881),(769,968391027940376672),(773,1153027619627016236),(776,15906725932),(777,108862993907838),(778,6493974569610130817120),(779,1126003273486426156),(780,130857052070089),(781,959369537114906668),(783,134153372082220),(784,130307833176282),(786,1126020315983863836),(787,1126035163149123747),(789,314473948026531477818980958224),(790,117110941851692),(791,74357572027485560155422765),(792,905319193217540233),(793,1153051262549762223),(796,16778797182),(808,292766963879583761),(810,905329639316308121),(811,972865490711093381),(813,1103481423031443480),(824,138003206545613),(833,7969961829219655180343),(834,106115556016156),(838,16845996158),(840,13691789438),(841,9445602259984987193372),(842,16577650814),(843,140752387956862),(846,1044959372793946278),(847,128656551690336),(851,1044961022464073892),(852,12617285684),(853,1071967225186164832),(854,125358554218623),(855,106115019571244),(856,32439150157844),(858,954832944353353757),(860,9076870065235590447270),(863,17248559200),(864,1099007515789058231),(865,35737819324461),(866,1153052360249057324),(871,4026982453),(873,88860733484918383493627944),(875,314455510505631621996639027204),(877,17248010336),(879,1044949475712573536),(880,216056316706820),(881,218255339962372),(882,16624242828372074685399044),(883,217706389553168),(884,106113476534368),(886,224853215133712),(889,14647039075689861029892),(890,122060220833993),(891,129757741752521),(892,1031441426146566240),(894,213858098855952),(895,215507366297616),(896,14757800630218742456338),(897,220455168622608),(898,3186987),(899,9445732883618118344800),(900,3837377677078271852597),(901,12214247475),(903,13422633001),(904,8080642295315610017888),(905,3252503),(906,968391031363281049),(908,1044961020786016300),(909,1098999269787607136),(911,9003074083389691060370),(912,3252519),(913,117110136447020),(914,8375790200495499944117),(916,74357387496987284068671675),(917,490945691871977504),(918,3350827),(919,97311141642300),(920,9445723876418326364256),(921,4686022466316049661978),(922,2576106197865068673442598728384516),(924,21103969179243074370800930443191975966),(925,1053963823135424608),(926,3350845),(927,128657693253728),(928,40134926188569),(929,32039855012065095822385156),(930,3252549),(932,1153027620096704670),(934,12953460894),(935,499957838794817582),(936,217710416576588),(937,3911128627875431415836),(938,3219821),(939,21103887893607287786381126137806979076),(940,1639370194860777516),(943,110513871921248),(944,1153027620029726764),(945,216061149134924),(947,9445804952206936621100),(950,32039338390617948640468996),(951,123314529196757489274961948),(952,292768063659679769),(953,125908377051305),(954,262472608174232548351395758096),(955,15906586668),(956,9076856539036162326569),(958,75565944246598152888549420),(962,4501537032622934777875),(963,15369412741),(964,8707894651364685422636),(966,9445732875368223940704),(967,468429892758446148),(968,1416263397510015110796392331549878651709440004),(969,120409141239955),(973,1022438076189417653),(975,436899747496976409),(978,436884902143959057),(983,1053962173867958469),(984,869294244153262124),(985,240188780772613882345525837848),(987,468429892288421893),(991,1703858592503990330643491647037444),(992,2109581070651377791236862640332820),(993,609140252437497739804618801284),(995,3837377677628094775349),(999,122609909063777),(1008,16577528007),(1012,4381396661447098633526136757624870),(1015,136187308481103552500059021332),(1016,129205234262060),(1018,100617126486152),(1019,99517145063570),(1020,257508152414146930259852853252),(1021,3911115109376611991556),(1022,118781315487992128087465988),(1023,262472608100382515613655293997),(1024,32989040254996),(1025,4027015221),(1026,9224480056518695936147),(1027,436884902144024605),(1028,30240126738437),(1029,436884902144081945),(1030,8781713156154108223584),(1031,9076843043631986597943),(1032,134155787903020),(1033,869297544701878316),(1036,106115489931360),(1038,1153027619291340896),(1040,1098999269854716051),(1042,292766964349378585),(1043,4685909894469454635033),(1044,100065961246871),(1045,436900846606229533),(1046,968391031363395737),(1047,106114684493920),(1048,3911115109377417396240),(1051,16443154516),(1052,130856246501539),(1053,117108324352147),(1055,436895897662758932),(1056,50033483874333),(1058,47834460618772),(1061,102258675392541),(1062,64382199801014222205427859),(1063,490950639540117548),(1064,34088551882790),(1065,7969961809431265280153),(1066,3691421716),(1068,3837359668175508414481),(1070,837705268845797424),(1074,1153052362329628716),(1075,1765464384605634593),(1076,98960409075757),(1077,53332421509152),(1078,572022031244861531),(1079,737830399441419373901708017676),(1080,124801549901892),(1081,572024229395619902),(1082,16845856894),(1083,6936818029511867621431),(1085,1769974583719051309),(1086,688320655740185639014228967432),(1087,1126002723327787052),(1088,218256615301124),(1089,103915996004396),(1091,468429892288151557),(1092,29140078272537),(1095,8154384221869138329644),(1096,1842025578270933025),(1098,69822948237334),(1099,103916399665196),(1100,102258138390553),(1101,4685752250888431747114),(1102,653663775507530689626870317060),(1103,531476438915391510),(1104,14295670845),(1106,819747502366695583),(1108,4362559541),(1110,73752592536779443454714057),(1112,869298093518225452),(1113,1099007517265797316),(1114,12214304821),(1115,106115557187628),(1116,135255702700230),(1117,17247764544),(1118,125908377215140),(1121,46733271146521),(1122,125908511432870),(1123,125908377051300),(1124,3959857197),(1125,67627213717605),(1126,959369537115160620),(1127,328785314464317460),(1128,837739354041720873),(1129,531457195314110505),(1130,12953460780),(1131,15234908292),(1132,1044961022799421484),(1133,125907034873900),(1134,8744810659159710802121),(1135,129208187158694),(1137,12282175574),(1138,328785314934104084),(1139,3578997142212260896793),(1141,468429892288544788),(1143,7969714099902524817449),(1144,125908377051180),(1145,50583374045252),(1147,292768064599203865),(1148,118209782268051),(1149,1126003273486327852),(1150,3579051196402905620505),(1151,134156258156708),(1152,125906699329705),(1153,50583374045204),(1154,436884902009765917),(1155,106115020169260),(1156,125908377215020),(1157,240184851062723858900971667481),(1158,292766964148150304),(1159,130857454461091),(1160,15369412652),(1161,1062975419295539244),(1162,50583239565332),(1164,9002970490701985783852),(1165,454911396825079828),(1166,959382731657486380),(1168,14295670948),(1169,454910297112158237),(1170,3837359656632314044433),(1171,1098999269787607241),(1172,30240126844950),(1173,990902431893364832),(1174,77380034168477575533035564),(1175,118211795820694),(1176,414377898989232157),(1177,7859218299542832488601),(1178,134155787862060),(1180,12482682909),(1182,963872585039724599),(1184,16443105449),(1185,117659959025761),(1186,292766963879616529),(1188,140750441750688),(1190,75323526160422),(1191,531472590490353686),(1195,14228652184),(1196,131407546130650),(1197,77378373745328264827371564),(1198,135252212572329),(1199,824246703007883400),(1200,106115422920800),(1201,9076798002144061104275),(1202,468429892288667669),(1203,106114550341785),(1207,1153027620096835617),(1210,436884902143959069),(1213,125906699329669),(1214,38387305910397901178519568),(1216,50583239565337),(1223,16510279849),(1224,12148047933),(1230,59380608049203),(1233,59380406591561),(1235,4353823444802960932889),(1236,571992890830872617),(1237,1071984269831364809),(1239,14295728309),(1241,134702792401050),(1243,1499286),(1245,12282224793),(1250,69822948237350),(1256,103915995889692),(1257,38385571736285695195611140),(1258,57181383401549),(1260,499957835841650704),(1263,3984766960640668704785),(1265,436871705521192977),(1266,38387305919409498479771664),(1267,3726688208735562776580),(1269,134153372082204),(1270,531457195313979417),(1271,468429892288585748),(1272,454910296507883540),(1273,91816200577032),(1276,1837526928593756245),(1278,125357748953229),(1280,572010484828979259),(1281,436895898602283033),(1283,572010484829003835),(1285,61029875048489),(1286,3911115112128210075664),(1287,1783495275789672464),(1291,571992890763616281),(1292,609138438974449861828635131945),(1294,53332421550100),(1301,572022030372134943),(1302,572024230804463647),(1303,3726571101399275610120),(1306,58830852235309),(1309,292768063391211537),(1311,292766965087723561),(1312,292766965087592473),(1317,292768064196681769),(1318,3984965149814021595204),(1320,74357498213472275128451237),(1321,468400752277266437),(1323,572024230268117079),(1328,572022030372397118),(1335,571992890763747369),(1340,436884902144073757),(1342,216057726263300),(1345,12282175632),(1346,1153027620096704561),(1347,51682885672982),(1351,184663529318678545),(1354,32439150026777),(1355,184665178854596613),(1357,1107986120626798633),(1360,46733204037657),(1361,1783486482649661516),(1363,15369470133),(1368,55531511914569),(1371,119311307055190),(1374,9002970490153102508185),(1379,572010485164728400),(1382,9002970490153102155909),(1383,1499176),(1386,73752408055811411581018258),(1388,4686026979260921790480),(1390,680108420758151238),(1392,102816485244972),(1393,454914145604149289),(1394,12282257558),(1395,2576123541720409793979214482186264),(1398,1098999269653364805),(1400,486445941139144757),(1401,32988905840665),(1403,436884902009708561),(1406,14646867932857311076356),(1415,8449577170191993077922),(1419,896281203341713493),(1420,135255702700198),(1422,15772344521),(1423,468429891147628597),(1424,6644269109),(1425,1499302),(1426,1499305),(1427,1992455546986249306128),(1428,14610258206123582955552),(1429,118757927362696),(1430,1099007517265797284),(1431,436895897126084637),(1433,1053968221517553861),(1435,436893148413927445),(1436,4686004478308705255474),(1437,572010485097168925),(1438,29140413947933),(1439,30240126902301),(1441,3556974611),(1443,16845996219),(1445,105557210341405),(1446,954846687443263509),(1447,135255702421670),(1450,117658147291287),(1451,3578997148809330630676),(1454,1107986125325230224),(1455,3837377671030823256069),(1458,99516876472364),(1461,73752887684684622807498884),(1462,128657693253660),(1463,134152566677650),(1466,14499672300780288917508),(1467,73752887684684622135976068),(1468,32040260867454665727688722),(1471,100067035119783),(1477,1099004218328064201),(1480,990910679573217461),(1482,138003206545595),(1483,121510733455388),(1485,130307497607372),(1486,15906676954),(1488,25993897577256564964868112),(1493,129205234262191),(1495,436871705521209361),(1496,572024230804963375),(1499,1153052362061488304),(1500,468429892288192517),(1501,414377900465627161),(1502,486445941139087380),(1503,218257085079581),(1504,7969952807180618244249),(1506,16510279843),(1507,1499299),(1510,1067481769849749549),(1513,292768063659778077),(1516,436884901003075613),(1517,436884901942714397),(1518,14429905049),(1520,454891052973998115),(1521,117112149655684),(1532,292766965087789104),(1533,292766415063482413),(1535,46732801359897),(1536,100615448084504),(1537,128657692196892),(1539,15772114988),(1540,15906676780),(1541,842273747780182060),(1544,1107986124519972996),(1546,103916399665180),(1549,819750800968704165),(1553,1031443076219551877),(1554,9076622283131834335257),(1556,134152565768220),(1557,9076698904798639161369),(1558,12282306710),(1559,12282355862),(1561,9076622300175875285033),(1565,46733606690845),(1566,135252212392083),(1567,9076897086833690296507),(1575,9076622312822406832213),(1577,200569258611428190019054280734),(1581,135252212441241),(1585,572010484829167638),(1599,12617949268),(1605,16443170966),(1607,117110136447122),(1608,15369412777),(1615,292758717542432797),(1620,292768063391244305),(1621,73752887684684622807498917),(1629,468429892288061445),(1631,468429893161099269),(1634,102258943959085),(1640,468429892422901837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2366294 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8040318143001d 0x1d3436f801f042a 0x183c35f80510c9a 0x19fc18c844b052e) (w 0x1fac4d187dc80a3 0x1f8c302805100c7 0x118c11c4051803e 0x77c21484f909ee)) (q (w 0x166434f89ab12c2 0x177414b844b0c1e 0x574298846e8113 0x177432688d50112) (w 0x1afc14b844b08ce 0x175c0314089803e 0x7c3f1808900a2 0x1a5c0ed401f8c0a))) (q (q (w 0x1492028c6bf0aea 0x1b6c0ca408986b6 0x112c5e685fd0bf2 0x153a090c51d0eee) (w 0x29320a1c4850d2a 0x1fac3f185cf0796 0x142409081738fba 0x13e42a241218c0a)) (q (w 0x183c22584290db6 0x112c5cd41218242 0x8e62ee812083f3 0x1eb42b18499095d) (w 0xdf609084670db6 0x170c10d82e90485 0x193416185fb084a 0xdf409084670db6)))) (q (q (q (w 0x7e60fc86210472 0x7e436d84f5095d 0x2eea11cc95903f3 0x1f9c3e2879908e6) (w 0x14413b87e30a12 0x147414b84670faa 0x48411c84f5054e 0x1dc36d81f908d2)) (q (w 0x8e427a851d054e 0x1b6c09081f908d2 0x76c13b814080a3 0x147c06484670243) (w 0xd343e841418a12 0x1f140a082bd152a 0x147c27d84f9052e 0x193417081208283))) (q (q (w 0x142406481410bba 0x11ec3cc84670a3e 0x24c2090c51d0fc6 0x1f14604814186c6) (w 0x1f8c23d801f02e6 0x147430285090242 0x5043e241218a3e 0x1f546048509003e)) (q (w 0x14240b98c090d6a 0x147c28e80510c0a 0x5040ec878c8283 0x127427a87e30faa) (w 0x484028851d0a3e 0x147428f849d1176 0x8fc0eb412180a2 0x1f2a0a0c04f0446))))) (q (q (q (q (w 0x2c9a0fcc6cf17ba 0x90c5168239871a 0x26a4486894517a6 0x7c3ea83610596) (w 0x198432c8b3d0f8a 0x1a1c3d684910b4e 0x1f742e7877700a2 0x2e740b981230fd6)) (q (w 0x9de28486050242 0x177c29b87e11631 0xaf61c68430852f 0x86c15e819d0f95) (w 0x1f742e787d5052e 0x1f141b18af0852f 0x48c13b8297003e 0x14243ee81730b9e))) (q (q (w 0x1fac3bb80510c0a 0x48421485f9173a 0xfec2ec42778896 0xd8c5ce87eb0ba2) (w 0x1ddc298801f0f8a 0x17e413b86ab0f5a 0xa5e22581210852 0x267400f8bff0f89)) (q (w 0x1aac3d685d10c0a 0x112c21485f904ee 0x1f8c0908b9d0fd6 0x1f9a15ec2970246) (w 0x17741568419162e 0x163429a87e308ce 0x74c15e879909ba 0x1a1c35f82970246)))) (q (q (q (w 0x112c0908b9d00a2 0x8e214bc27708ce 0x26a45e982430922 0xb2c1db81a90336) (w 0x1f2a0cdc3610ba2 0x1eb20d4c7c50d86 0x1c091819b0282 0x2e743f582970faa)) (q (w 0x181402881210eee 0x13fc3e5414184ee 0x5043cc81a5033a 0x48c1b0819b0f5a) (w 0x1fac14b87d5000e 0x4845ce84290eee 0x486302844b00a2 0x484323857d0c91))) (q (q (w 0x1f2c1c6872f0283 0x10a431185df033a 0x4a20cdc5230a3a 0x1e6412484d90056) (w 0xb2c1db8197034a 0x48c0cd87ad061a 0x67636787c48337 0x19cc34d85570f96)) (q (w 0x7e41b687c48473 0x136411c8b4f07f2 0x90c10d82110f32 0x9de2e887dd0b46) (w 0x1e642ab81f90f89 0xfc41fc85f708fe 0x8e20fcc7dd0b46 0x20bc3cc42398b46)))))) (q (q (q (q (q (w 0x8e45a7821b0e82 0x192c228857b03f2 0x47c3ee82770586 0x188c0cd87d50d7e) (w 0x484291851d0852 0x1eb42ef880c83f3 0x4840cd87d503f2 0x148c28e84290c46)) (q (w 0x1f144b087d48337 0x66c1b1884b06c2 0xf94292419b8246 0x188c0cd86db084a) (w 0x66e291851d0852 0x7e608f8ab10fb9 0x1f8c09085090db6 0x1afc0fc42398336))) (q (q (w 0x142411c80070faa 0x66c3f185a30242 0x924015832883f3 0x174448180c90f32) (w 0x193c3f387ad0586 0x119c2ee82ad04a2 0x1afc2638ab10fba 0x112431180070faa)) (q (w 0x14240cd87e303f2 0x1e620cdc5a30242 0x1afc4a441f99112 0x2c4354423983b2) (w 0x1c09885a3069e 0x1f2c1c68bd284a3 0x1eb4100800f0522 0x1dcc46383a711e2)))) (q (q (q (w 0x9de12884d90246 0x23ba14bc00916ed 0x174416583b7032e 0xc643d6834f16ca) (w 0x13643f58c8f135e 0xaf6128810d0cb6 0x188c0cd82950c91 0x1cec09084670bba)) (q (w 0xc5c14b88210a46 0x196c2d182bd0632 0xa5612884d9021a 0xe9c13b820103f5) (w 0xa543f584a5118e 0x5b213bc25109b2 0x88c3cc42958276 0xec2170c197034a))) (q (q (w 0x8ac3e842e9849e 0xb84174835506c2 0x12a415c84a68457 0x1e640d984d70246) (w 0x228417481970446 0x173c3d687dd0456 0x1fac00386810ba2 0x48c0b384a88457)) (q (w 0x88c3cc81b309ae 0x93c1d8819705c2 0xae600388a10d02 0x1f2a170c8a10761) (w 0x2d5460a893d185a 0x12b44fe816b0576 0x69409181670e36 0x65c34087991016))))) (q (q (q (q (w 0x1c15c82e10756 0x159442687d085d3 0x24845e088e30fee 0x30540d684d8861b) (w 0x1b4c3e883170b72 0xd7c1a986e70e42 0x24c174830d0f96 0x1a0417081970756)) (q (w 0xae4343823b000e 0x93c1d742b9849e 0x27f415d42e19142 0x1c15c82e085d3) (w 0x220c5ec8c148573 0x2f743f38a070fa2 0x1412170c681062e 0xc3f384cf08fe))) (q (q (w 0x1eb434082e10f96 0xaf2186c0070572 0x1a0418684d9052e 0xad214bc3fb000e) (w 0xfb43a085430856 0x12b410787e7078a 0x48c18989190e36 0x23dc29386bd13a2)) (q (w 0x1c34083870d4a 0x1e6401c8a2f07f6 0x8ac3d687eb052e 0x26ba107c2b90d0e) (w 0x28bc10782b59106 0x1e6400387eb0072 0x83e15c87ad052e 0x84425882d11741)))) (q (q (q (w 0x186c48e8b6b09c6 0xe441c683870fa2 0x1fac5178681071e 0x4645ab80ad000e) (w 0x1eb401c820f0366 0xfec14b87990572 0xaf4450880a857b 0x1c14b8799041e)) (q (w 0x14f43158872841f 0x1f9a14bc68714c2 0x1f7451d82970912 0x12243ee42978366) (w 0xc363f381b3057b 0x15bc2178c530131 0xe3c1c8830d0a7a 0x183204cc1b3052e))) (q (q (w 0x5c2d685a90bde 0x10a43be887e802f 0x1d5400b842b168e 0x1fc450786ff0e8a) (w 0xb2c16888830c36 0x1f441c8838f0916 0xa241214297870e 0x22b2144c34916aa)) (q (w 0x135c33b8b470a46 0xd3c4128c14861b 0xa5a144c4b10512 0x1f4418682890752) (w 0x1a041c683870f96 0x1f743d687990132 0x2744091837a8513 0xa5c47b82b4852f))))))) (q (q (q (q (q (q (w 0x135c3cc87ad0596 0x5b40c9855286a7 0x694091859d0b0e 0xebc1da834f032e) (w 0x1a04233828906a6 0x1f743d6809909ae 0x249a0c9c7990962 0xad2144c6810246)) (q (w 0xa240d28a17193e 0x1e6404c81930fce 0xae43d687eb000e 0x26610787dd0456) (w 0x64e46680f916c9 0xb2c53781e91851 0x274418b41e98d02 0x64c3e8422b8d02))) (q (q (w 0x7a40018bdb0fce 0x64c17087ca8327 0x26413b81e90456 0xae43d6820f0fba) (w 0x235c27e4099800e 0x15dc37a80f90d32 0x166a0c9c47f159a 0x1b0c16941e985d2)) (q (w 0x1f2c17a80ed06be 0xebc16180930fea 0x13c05886870762 0x173c3ee80290fce) (w 0x1eb41d1803f0f32 0x1eb412787c50ba2 0x2c457340298ba2 0x1f2c2458acf007e)))) (q (q (q (w 0x1f1405880290d9e 0xa600380990fd6 0x612049c8030fa1 0x3b6185809985ea) (w 0xd22107c13b001d 0x23ec007824f8276 0x195213bc68500da 0x49406e89290436)) (q (w 0xca400187e709aa 0x49659287cb009e 0x6e425581eb0109 0x133c0e1847f078a) (w 0x2cec3f38453026a 0x2c943e58003166e 0x1f443f1825902a2 0x2fc59e80d101aa))) (q (q (w 0x215417a834f09de 0x4943ee8b250f96 0x5440e583fc82a3 0x8b44b34151869e) (w 0xd6440987d08373 0xc4a0e1cb4b06c6 0x2a0a116c37716ca 0x60c5df86e7010e)) (q (w 0x70c17b824d0302 0x10cc2ae83c08303 0x204c3e888d50302 0x112421985248303) (w 0x28d43c387ea8307 0x37c07b81ab001e 0x1a6c500839b0662 0x2c943d685d50d4a))))) (q (q (q (q (w 0x1f741bc87e70a7a 0x12c4d7831917ba 0x12e46487c50d02 0x37e17984330781) (w 0xa8a0d5ca8303aa 0x19c2258441090e 0x17040a183f880cf 0xf9403585ca8387)) (q (w 0x1f5212cc42508ca 0xa2649e87d10702 0x1f4215ac4490a49 0x2f6c3e5408f811e) (w 0xb4e04783b08573 0x1fbc21d8afd0725 0xb86469825b0602 0x1f7202fc45300bd))) (q (q (w 0x1f9c49783f5124a 0x37419087fd0e8e 0x2ebc019824501d2 0xc863d685d10067) (w 0x9141ce8b5f0dc9 0xe407080e501d2 0xca610687c481cb 0xd4e06e89f30669)) (q (w 0x16c21b6c7230f89 0x238c3e5437d8586 0xe1e344868b0703 0xd221c7c4a30e71) (w 0xe4e29083918272 0xe4a1cdc8750c2d 0x7240c6439390ea 0x257c11b8630831b)))) (q (q (q (w 0x2bc197439d8666 0xea61ad8330874f 0xef40df82d90775 0x28e1ad80a28757) (w 0x269a1d7cbb70d21 0x4e404243d98d16 0x4ec0b444198692 0x10ae2ee81fc884f)) (q (w 0xaea217c21d0ff5 0xefa218c52900e2 0xe4c16c8085039e 0xba221dc3790736) (w 0xa5c091831f09ae 0x4e40e9874885d3 0xd7e1af807c863f 0x1ba2123c6e5048e))) (q (q (w 0x112e21984af0932 0x10cc1bc81cb0779 0x121e048852c88a7 0x7a609184d903d1) (w 0x223c033826b001d 0x5a409f813b0a56 0xa9a033c0690576 0x316c374426b8932)) (q (w 0xd6c4ae81da854f 0x10cc2ee83ae8943 0x138643a8560894b 0x212271c4230a89) (w 0xe4e4e8839b0726 0x10a2044c8750111 0x301c1c985450d8a 0x13be22486db10ea)))))) (q (q (q (q (q (w 0x48421484650ecd 0x163c24c809103e6 0x5aa27ac4670b1a 0x126404885210292) (w 0x16240f489fd07da 0x73436d84350e62 0x52626c859b0246 0x13de21283e50ae5)) (q (w 0x1f7227cc5d10f8d 0x5243f184f9070a 0x5263f587d50162 0xa5e26c82970f89) (w 0x23cc1f281430fcd 0x165a1c2c509098e 0x2a1c389870504c2 0x1dfc3bd83510486))) (q (q (w 0x1464306821b09ce 0x19642c985950b96 0x10e42d485910cc2 0xfe434488f31346) (w 0x15409484d30fce 0xe1415d806900da 0x109422484ef0fa2 0x17440e6810d11d6)) (q (w 0x1f741e589d10db6 0x137427a40558fd6 0x1f8c36d87c500aa 0x7343ea8149052e) (w 0x1de421440558f5a 0x1cc4242809107f2 0x1a621286db0b12 0x90c10d88710b95)))) (q (q (q (w 0x112403484d307f2 0x1f741e5819b084a 0x66c2c740698ba2 0x1b6c03484dd08ce) (w 0x2427083cc80d3 0x5841f6816b010a 0x1cc44fe846d0932 0x166c21a858f0b12)) (q (w 0x1a43f1812309b2 0x1fac36d87d50596 0x1563d68055039a 0x12640b084e10109) (w 0x1b6c2c7858908da 0xe0c2ac876680d3 0x135c2c181c103a2 0x27441bd82e9081a))) (q (q (w 0x1e620a4c6db0246 0x5240b5c7c5007e 0x1543ea847b0fc6 0x7061618a188293) (w 0x19cc29a8343169d 0x129c25485850f5e 0x86c26b84670b56 0x1a2410882430fba)) (q (w 0x1f1441b871b0fce 0x4c3f181230db6 0x1f541658799007e 0x1543f581490ba2) (w 0x137420740558f5a 0x20e041826a8293 0x156a0e8c59f04b1 0x126404882db0eee))))) (q (q (q (q (w 0xf94232814284b3 0x162405281dc84c3 0x10a4211851d0322 0x11fc265870704c2) (w 0x4da052c4850c06 0xe9c1a641378d02 0x6461ad88750112 0x1543e28c3b0fc5)) (q (w 0x111c5e6426b8faa 0x177420d8b19023e 0x4d214bc4250892 0x246c42080c101a6) (w 0x174423989230796 0x1ddc048858485d3 0x11a41ef409180a2 0x24604887668687))) (q (q (w 0x86c015c02b052d 0x24416582430492 0x137423380830686 0x17443f382e90fba) (w 0x21d429d40918fd6 0x24b214bc4850d2a 0x130c3bb842901fa 0x1a540a186770846)) (q (w 0x3f613084d3090a 0x3f4334814b062d 0x24414b84490286 0x9ac3f187d500aa) (w 0x1f8c00987990db6 0x1cfc3cd40918faa 0x109426c85cb09ee 0x51c0c8414387f2)))) (q (q (q (w 0x26bc19880f70296 0x4da0a3c9bb06b6 0xcc40a3831901ee 0x24a09bc68106b6) (w 0x1f2c22486db0112 0x1543e28409033a 0x74421440898faa 0x192c233846107f2)) (q (w 0x109445c40938db6 0x16341fc84290c86 0x71424c80830e0e 0x1ddc07e809305b6) (w 0xc74340836909b2 0x1a2041c4490db6 0x10940cd84e103ae 0x1a636d84d90fd6))) (q (q (w 0x50c049c5dd0b85 0x208418d802703de 0x10940cd879b028a 0x1a0426c80690296) (w 0x1a63f584490db6 0x121413087070851 0x136436d808300d2 0x244044868106d2)) (q (w 0x1b6c09b406980aa 0x1a041b484d90f96 0x24402a808900d2 0x20e44b89ae80d3) (w 0x148c39886c503b9 0x12bc346849904b2 0x1a404880550a4a 0x26bc1a782d28113)))))))) (q (q (q (q (q (q (q (w 0x20e3cc81a50106 0x47c2ee86051431 0x112410887dd084a 0x1fac3cc82cb0ba2) (w 0x2440b580830db6 0x15602a87d500d2 0x112402a835b0111 0xac12440558db6)) (q (w 0x90c3ee821b09ae 0x1fac2e887990422 0x1a402a86db0596 0xae3d687d50122) (w 0x257202ac22f0c25 0x2744189406986b6 0x219427187768107 0x22601586db0892))) (q (q (w 0x2463e288690d9d 0x11242ef88710b81 0x173c1e583f9084a 0x11a42b140fd87f6) (w 0x2cac0eb86db08ce 0x1f7426e804f04d2 0x4de3f5802b01fa 0x1fdc36d837f0631)) (q (w 0x134c24289630352 0x4dc25888e30d2a 0x2243f187d50056 0x1f543f180130f32) (w 0x4de19487d48113 0x16042ba848d095d 0x12a4094873f03ae 0xac34081670bea)))) (q (q (q (w 0x1220a1c08909b2 0x2243e584d900d2 0x1e640158143026e 0x1c6c2dd82888093) (w 0xfc3e281230d02 0x1f540448049021a 0xa2443a819480d3 0x29436d810d0892)) (q (w 0x43404480690db6 0xae01581850092 0x28a024c1db077d 0x148c398406986ee) (w 0x29606a88548113 0xac3cc84490895 0x74c34283be826f 0x12630b80488287))) (q (q (w 0x1d020a3c4930ec1 0x2a5c159414b8436 0x51c0d181970fa2 0x3a407581430782) (w 0x126424282d90fce 0x1a2c3d684930a6a 0x112425741478f96 0xac249814702d7)) (q (w 0x21d40244147826e 0x50c54a889904fe 0x1f1409b849905b2 0xac249814700d2) (w 0xd640e984308093 0x2ffc3f1830b069e 0xf943e8842905ee 0x12429688750846))))) (q (q (q (q (w 0x124c0a380690f8a 0x3c2024c1370056 0x169c2d4887b16f2 0x12dc10e865f08f2) (w 0x3a4075814d0976 0x3ae2e88689146a 0xd6c078c8750305 0x12143f380eb0f96)) (q (w 0x12409b87ad0a6a 0x1f8a0a3c02b0fd6 0x15e444f800903f6 0xf0411880dd0212) (w 0x1f1419783310a0e 0x1d340a387d11192 0x3ac3e5835b0336 0x126424287e70d12))) (q (q (w 0x43401584930a6a 0x12409b87ad0fd6 0x24249816a8013 0x113c1df40098056) (w 0x1f14177849303a6 0x76444c87988093 0x50c3b083c10f8a 0x2424982e30c16)) (q (w 0xde402441098056 0x1f2c24981d3077a 0x124c0ec89488093 0x20dc23884a8826f) (w 0x15e444f84b70fc6 0x126416e83c10aea 0x25220a3c4930a6a 0x11a40ed414d8926)))) (q (q (q (w 0x51c0b5c4af029a 0x2cfc3e2868b01d2 0x12140b541478926 0x4dc3cc81470fce) (w 0x124c3e581090092 0x532024c02b0012 0xac00480490942 0xae04587d48013)) (q (w 0xbac03340498012 0xd1a084c9d10726 0x66209bc875182a 0x51e526849107a2) (w 0x1f740a386050541 0x32a41da82c315c6 0x144c24d8477035a 0x10942a8414788a2))) (q (q (w 0x21d4084882b0a6a 0x27ba084c0090892 0x5361e58135015a 0x164c018884f0815) (w 0xf2c4d185a9029a 0x536288850b0ba2 0x10a42d0813d001d 0x1f742ee85c31632)) (q (w 0x5b4038806d029a 0x86c06c85090576 0x234c4e88327084a 0x1f445ed82fd06a2) (w 0x11243458109011e 0x1b63f580090f96 0x27e45ba80ad0a99 0x68444888670dca)))))) (q (q (q (q (q (w 0xb2c34587a5076a 0x2ac401e40ad843e 0x1bf437686ef13f2 0xe2c2a8853510b2) (w 0x87c43a8cbb015a 0x92412184250fa2 0x1b41658133146a 0x243e585d10892)) (q (w 0x1f543d687eb0fc6 0xcf4199403d8092 0x25a024cb6512be 0xc0c5f08cd10be2) (w 0x1b843f3821b0922 0x2bdc37f8bdd065e 0xd541968061076e 0x126c23b8ae10fa2))) (q (q (w 0x1240418513035a 0x255c61985d106b6 0x243f5808b0ba2 0xf43ea835b0fc6) (w 0x62c0f0403d8f5a 0x12643a88970726 0x95c53e8be10dc1 0xe241a386ff0dca)) (q (w 0x126c2b88147030e 0x72428984771056 0x21d444b8049010e 0x12622485d1032e) (w 0x16443f38cbf0655 0x17742e285c307ee 0x86c06c814d0fba 0x234c1688327084a)))) (q (q (q (w 0xed45ed82fd06a2 0x1124024808f0fa2 0x17440cb808b12ae 0x1263f187cb0d16) (w 0x154429a885907c1 0x10941c4838b10ea 0x28d422483b5198a 0x174402482cb121a)) (q (w 0x1f8c00487d50f96 0x12601e81970fd6 0x2d92030c08b0011 0xd6c041806d987a) (w 0x2f8412f8758812f 0x1d5410d84910606 0x2ca437f832f0dc6 0xcb42b88905147e))) (q (q (w 0x29e423b849b128a 0x1f4404b851306aa 0x255c1ad81971816 0x63204bc5d10fc6) (w 0x255c0308097193e 0xf40cb80090fd6 0xf63d680490faa 0x1262c884250cf5)) (q (w 0x225c120861b001d 0x5ec55b84a680c3 0xb24594811d0a12 0xf140d6841d100e) (w 0x2c7c17286631102 0x2c84384828d0616 0x1f1412680b10ba2 0x1e6424580090fd6))))) (q (q (q (q (w 0x19e423f86b8812f 0x300c57685a8815b 0x1094245823d0092 0x24c05640d990ea) (w 0x86c22480d90cf2 0x2fec12184250fa2 0x1f2c340822b0596 0x1fe2049c7eb0ba2)) (q (w 0x1f9c1e7853f0802 0x1f74284856d0ae2 0x12ac55e84ad099e 0x2142d48087078a) (w 0xe6c02480ab01ea 0x220c43a891d00c2 0x6b45ed8c9f0fa2 0x2434087cb0126))) (q (q (w 0x1b2030c7eb0ba2 0xd6c18c8a9b0596 0x25c34085d100c2 0x1f5401e87eb0f32) (w 0x39408c403d8f5a 0xd02030c5d10072 0x1b6329865f025e 0x1f14086822b12ad)) (q (w 0xeda043c7d5007e 0x6cc04382cb0202 0x1f1400988370012 0x21e01e87d5007e) (w 0x1f2c4d78bdb1105 0x1f3a049c7d512ae 0x1d042c587dd125e 0x2d419a821b0b7a)))) (q (q (q (w 0x19ec1a488fb001e 0x2443a861b123a 0x1b4370409786b6 0x232c4ce84910b4e) (w 0xd5451f832d0dfe 0x1454395406d8ba2 0x5e0368c25002e 0x1b9c37687450f06)) (q (w 0xd541968651147e 0x4c41b80970fa2 0x1fac2e881b3152e 0xd6c01f87c50012) (w 0x2a5c009801680db 0x1d143c185d10366 0x290451f86e70dda 0x1b41a788830ca2))) (q (q (w 0x255c3f5809306b6 0xfc3e28009021a 0x2f64043803d0faa 0x1eb400487d5010e) (w 0xf628684f2802f 0x1dd2036c4250569 0x69c5478a1d146a 0x23ac1e8851311fa)) (q (w 0xae2043c5d10192 0xc4c479888311c6 0x144c03c87dd0796 0x1f8c04582030106) (w 0x1e643ea80090fd6 0x8341b64079802e 0x8bc02185f28107 0x12c41ad84491072))))))) (q (q (q (q (q (q (w 0x1e404187cb11c6 0x10e3ea80170f32 0xfc009836d0fc5 0x10e00b87d50086) (w 0x21203cc3d11499 0x93a041c1c9037a 0x2b7405b408b90ea 0x2440c2409387e2)) (q (w 0x101c00a889c8123 0x1d1c37883f511d6 0xb5c25889a310f6 0x8ec2e783cb01fa) (w 0x24c3f34015821a 0x8a409d84490b82 0x1fdc33586670cda 0x33144c883170412))) (q (q (w 0x1f742f48387069e 0x305442e4093802a 0x2da04bc31306fa 0xd4406e87d10276) (w 0x170c1f8821b129e 0x2b6335866d0b82 0x1f445fc809d06a1 0x1f9c0568317182a)) (q (w 0x1fdc11484250892 0x17a404980970412 0xe1c00a87dd009e 0x24e1ad898e802b) (w 0x1f8c00a80978f96 0x2402187d50122 0xd4200ac0170fd6 0x159c1fc86130436)))) (q (q (q (w 0x542dd87d1070e 0x1f5400b80430122 0x88c11f8082813b 0x1543e54083809e) (w 0x20c2b3809d07f2 0x5c0218091002a 0x1c9425540158faa 0x1a0423f84cd0c32)) (q (w 0x21dc09d87f680ab 0xc740478c150636 0xc6c04587f68107 0x20c1d8834f198a) (w 0x1f1400988370366 0x543cc8097007e 0x10c00b80090faa 0x10c0488016802b))) (q (q (w 0x20ac43a810e8107 0x11244c78975011e 0x5742df408b884a 0x14bc129846b009a) (w 0x42c22282df03c2 0x88c49984db1656 0x13602785e90d02 0x20c026808b0fc5)) (q (w 0x2400b8043002a 0x46406286f2809b 0xe2c074828f096a 0xb3c4ba8b250f96) (w 0x1543cc87e7104a 0x8ec23d87e30892 0x1341fd8361035a 0x20c00a8043002e))))) (q (q (q (q (w 0x122c0b9804d8012 0x15600a80090a26 0x23c43a80490b4d 0x1a043ee85cf12ea) (w 0x13402a87e302ce 0x5c02180150106 0x21aa024c7eb0012 0xb0c32487ff08a2)) (q (w 0x182430387cb076e 0x112404980490c0a 0xd840d680170bbe 0x243f580150086) (w 0x32ac12a40158faa 0x144c55840178bea 0x12659f87ca8087 0xb82026c3910e99))) (q (q (w 0xb740dc405585fa 0x19c403640839656 0xd3c1e187ac80db 0x136c03686908117) (w 0x21d4292406d8866 0x232407887d08123 0x1f1421280150127 0x17840418128812f)) (q (w 0xbbc1d74083809e 0x5421984490bbe 0x704252409d8f5a 0x109403180ad8bba) (w 0x112400a87eb0ba2 0x14d401e40b5813a 0x4b41ca84af1062 0xf3c32c865f0eda)))) (q (q (q (w 0x277c2d68a350b4e 0x1f7412d805f11a6 0x174405a87e300da 0x1a2c229884b0fd6) (w 0x6ac3e582fd013a 0x2443e88009012e 0x5421284330892 0x191422f8690807b)) (q (w 0x17e22484330bba 0xce42af88a50b95 0x108c18c8cab099e 0x60c25786750cee) (w 0x1f7402188370fc6 0x6ac01e860500be 0x109400487eb08a6 0x10cc04e823b012e))) (q (q (w 0x2b201ec0150892 0x1b622485d1084a 0xb0c166896f00c1 0x28e05187cb0422) (w 0x1e6403687dd0866 0x543f5809d007a 0x127c1e78054815b 0x1e643f585d10d16)) (q (w 0x52c19740b58fba 0x69c05a80b78f96 0x1b43ee80ad06f2 0x2443e887eb012e) (w 0x2421284330892 0x27400a803d0f32 0x1a2c54b805480db 0xde40d380b70ba2)))))) (q (q (q (q (q (w 0x181402f87dd0146 0x1f4401e879900da 0x2421984490122 0x27404b8425002a) (w 0x1a141d5403d8fd6 0x112446a84a480ab 0x1eb417183ba80bf 0xbdc440836680db)) (q (w 0x5fc4618bff07a6 0x5421980548123 0xbe419b4055807a 0xc3c54b88e70cc2) (w 0x1f8a04bcb43177a 0x1543e280a382ea 0x1efc2e440ad8012 0x11942e140b590a2))) (q (q (w 0x24e205bc4250b3e 0xf421980c5897e 0x1e643e2801500aa 0x22dc219806c81b3) (w 0xf400a80d91132 0x1f12036c0550f8a 0x3162198799018a 0x3140d380c7012d)) (q (w 0x1f1402a806d0ba2 0x243f580ad0916 0x152202ac03d002a 0x154219879906ee) (w 0x1f72036c015007a 0x31614c80ad80be 0x1f420583cf0641 0x1f7401c82111216)))) (q (q (q (w 0x174411d83a300be 0x1f8c34589ed11a6 0x1f2c21d87d1018a 0x23f4056405f8866) (w 0x17e18e805e80fb 0xddc02f807d18fd 0x1f2c219806880bf 0x15404e806d00be)) (q (w 0xf400a80090fd6 0x560af83448013 0x5b201ec7030e01 0xefa02acb970a02) (w 0x1304436404d809a 0x16544f387910dc6 0x17e00487eb0b26 0x1a600480290fa9))) (q (q (w 0x1fac0ac81250fb9 0x250400b406d8012 0x88c23f84cf10a6 0x177c3f3806d0fc6) (w 0x1f2c3d6800305de 0x2403481cb159e 0x1f2c04586ce802f 0x5c3ea8acf0d7e)) (q (w 0x6d200bc0090052 0x1e4c083407d819e 0x1a641fb84cd0aee 0xf2402f408b88fe) (w 0x1a1c46585a70b5a 0x2763f585cf0012 0xfd4110803515b1 0x279c3a3847d03da))))) (q (q (q (q (w 0x2443d87510ff6 0xd63f5860905ea 0x1994324845109d9 0x1a8c436805f0c3a) (w 0x18143048281006a 0x1f742e78a35013a 0xd3c3e880bb0116 0x232442a848f0fc6)) (q (w 0x177c1ea80b30616 0x1eb43cc87e705de 0xc7417a800300d2 0xd600487eb0d0e) (w 0x5c01a8acf0f95 0x2640d88818802f 0xa400b87d50f5a 0x86c07d40178012))) (q (q (w 0xee4161874d0486 0xd60e587d106de 0x13541e8842f0fd1 0xbc3ee81b7092a) (w 0x5643db80c312ca 0x1a1c3f585d10052 0x2400187e7021a 0x15dc02a86f48117)) (q (w 0x1064020800e80ab 0x1340b186410c7e 0xd2458c8bab03ce 0x129c02f8c030156) (w 0x232c1e283c90036 0x2e5434c85a70b5a 0x1f7426787e90436 0x28d404587e300aa)))) (q (q (q (w 0xc3c3e580030fce 0xdbc2e880350e16 0x1a1c3f588c90fa2 0x6e00480690396) (w 0x2b64376876f06e9 0x279405a839f0f66 0xa0c12480370062 0x1543ee801b0c12)) (q (w 0x1f8c26787e9043e 0xc1b787e70116 0x1f2c3e8830b061e 0x232401480350e16) (w 0x17440048687146a 0x1a40e5810d0fd6 0x44440487568037 0x1f2018c68705ea))) (q (q (w 0x134201ac0cf07ae 0xa0c33082f914a6 0x2d0c5de830f0c12 0x17a020c5d10e12) (w 0x174434385a71196 0x18ba02ac0090fd6 0xd241a28675178e 0x98c58c848916aa)) (q (w 0x90c124821b0226 0x23243e8869b06de 0x1043ee85dd0fc6 0x1e642e88a35006a) (w 0x275425186fe80fb 0x124446580550dc2 0xc2403e82c50506 0x1f2c38480410196))))))))) (q (q (q (q (q (q (q (q (w 0xd45a183010062 0x28d400d80690f32 0x1fac2e880090d0e 0x1244530887a806b) (w 0x67c59383a10dfe 0x8443a08c25058a 0xc43e5869b006a 0xa43cc8b430602)) (q (w 0x1a1c3f588c90ba2 0x71a00dc01b0012 0x1f5446487d106de 0x2401480170036) (w 0x14443048078802f 0x5e00b87c48037 0x1b8429c850d0759 0x1f8c26d8082806b))) (q (q (w 0x173c2e887dd0f5a 0xd414340418fd6 0xbe417d860901a2 0xc4451a8af10cba) (w 0x1fac34380410616 0x1a41b18009165e 0x2bcc3cc4035802e 0x5c1b180350083)) (q (w 0xa9c02440358f8a 0x13642c7858902c2 0x24ac3ee84f90fc6 0x1fac35f819b0f5a) (w 0x5c11c81d906c6 0xd400480290faa 0xd40fc8016806b 0x11ac04f40178f8a)))) (q (q (q (w 0xdc4530874e806b 0x115a024c39711a6 0x10aa02ac3790396 0xabc4374079863a) (w 0xd9422682850486 0x1cf432c859500b2 0x27e42d482bb0e5a 0x2ac41e585090a16)) (q (w 0x1243e880790fba 0xa418380030fce 0x20dc51a801b0396 0xde4343823b13d6) (w 0x5c03480550ba2 0x300202ac7eb0012 0xcc402cc0dd18c6 0x20dc02a87cb00fb))) (q (q (w 0x1a400489eb0cce 0x178a02ac799002e 0xe5c22d88950b4a 0x203c12787d08107) (w 0x1fdc18b866b0cd2 0xde43d683130bbe 0x4fc2aa807a8133 0x19e41a488290272)) (q (w 0x1e418d8a510cea 0x274c2ee83f70fa2 0xa645dc83010fba 0x1a6404c823b0ba2) (w 0x1fac18e80030fce 0x1e60048379021a 0x186420a86290069 0x2f143f3800f07ee))))) (q (q (q (q (w 0xd62ee869b074a 0xcc41788b1d16a9 0x1f441a38b230692 0xa643ee80350d4a) (w 0x19a459287ad0432 0xc5c34d83130cd6 0x4343f580790f96 0x1a400b837900aa)) (q (w 0x1a41bc8c7f0012 0xfdc0414035802e 0x3240d380cc80ab 0x2424586ac80f3) (w 0x16c426a84de80f7 0xc3ee87e7009e 0x243f587cb0086 0x26aa027cb2505de))) (q (q (w 0x125c022863711ae 0xfdc3e884170826 0x177402484d501f2 0x2434380030fce) (w 0x2543518a0c808b 0x1f9c29e8ac7071e 0xf1402287cb17ba 0x1f7400d8a350f1e)) (q (w 0x13c3d680430ba2 0x2434387eb002e 0x1e6403d80350a26 0x10e11d80788037) (w 0x6c02180870f59 0x79200dc7eb006a 0x12ac15886831956 0x1f9c23f81af099e)))) (q (q (q (w 0x1e6400480030fc6 0xdac3e84043906e 0x1f2c0258045862e 0x1a43cc80430fc6) (w 0x5c00d88370012 0x1261b589ae8087 0x374095883b16dd 0xbf41cb8895067e)) (q (w 0x12442587d10d4a 0x61441b80090fc6 0x5c00d803500d2 0x14543a181348093) (w 0x1f9a027c8270172 0x1fac0018061057a 0x13c3f340798012 0x174454b83fb0912))) (q (q (w 0x240d387eb1676 0x1e43e5869b1856 0x1eb42e88301146a 0x10c0d380490fc6) (w 0x6e00d80350fd6 0x34c060850f0269 0x18c4758ab10c12 0x1f741e587ad0ba2)) (q (w 0x66c237892b0fd6 0x5c3cc87eb0472 0x2400d80290faa 0x24ac0298144806b) (w 0x136404481290336 0x1e640ec80350fc6 0xa43ea86bf0fd6 0xf0201ac01b0012)))))) (q (q (q (q (q (w 0x10e17786bf0ebe 0xf2c2e780c911d5 0x10c024c7eb0fba 0x1afc1778693006a) (w 0x5c00480290faa 0x11fc5c8404f8036 0x66c17387e70996 0x1f4401a82fd072e)) (q (w 0x1fac02787e312c2 0x6c00480290faa 0x26da027c185002e 0x3ac54387cb01ba) (w 0x17740bc87e70a6a 0x1f540cd8467055a 0x13c3d680090052 0x14e01a87eb0036))) (q (q (w 0x11742ca82250eb5 0x16a405e89650c12 0xf2c4f889a30816 0xc0402987dd0072) (w 0x13c3d685d1006a 0x10f2029c7eb0036 0x54c43d83c9085a 0x6ec2a1897d029e)) (q (w 0x1f9c0bb80eb0dfe 0x3940cb81170bca 0xb1401c802900c2 0x2451a8211059a) (w 0x1f2a030c7eb0ba2 0x91410d80611646 0x1f8c13887dd0072 0x1eb42e88053106e)))) (q (q (q (w 0x1afc01a804f0336 0x6c01487d5002e 0x10d200bc0090fd6 0x6e35f81d30246) (w 0x1f441cb83731279 0x13e3568008806b 0x2ffc3cc405380da 0xee2029c05305ea)) (q (w 0xc92030c6850396 0x5c00486a10d4a 0x1eb4029818480c7 0x1f5448387c480a7) (w 0x1c02987ad002e 0x2152029c7e30012 0x194342406d818e 0x1c442144065869e))) (q (q (w 0x148c230818e80f3 0x1ddc071407b8d7e 0x132c03d871100f2 0xb0203cc5df002e) (w 0x86c3e885b712b6 0x1e43f383d9098a 0x2c943e582f500ca 0x1afc46a80090f32)) (q (w 0x207400b862d0f8a 0x1f543d688d50d7e 0x19600b80090052 0x5c34281cd03d1) (w 0x1ee5a3827680f3 0x172041c2bb0862 0x13143e8405d81ee 0xaa444082d4810f))))) (q (q (q (q (w 0x8443a088e5051a 0x1fac2e88661002e 0x1afc0a14089861e 0x8441618089018e) (w 0x1e6403280170fba 0x7ac186861680cb 0x5c49c88b70b6e 0x6e032801b00ca)) (q (w 0x1f12032c0170c59 0x5c00d80898c5a 0x233c07082468037 0x5c1af8a530072) (w 0x1fac2e880090d0e 0x6c0ec815a812b 0x22449c80170d7e 0x24ac03c4099802e))) (q (q (w 0x1a404c801b0246 0x221a027c04f0037 0x22c43d6407981a6 0x3540ec8801069e) (w 0x5c0278acf0f96 0x24ac3ee40998f8a 0x174402780d513de 0x2941c0409d8fd6)) (q (w 0x1f1404e850905da 0x13c00b87b10132 0x26402487988133 0x27640c804e8093) (w 0x1eb404e8a9504fd 0x13c04c87990f8a 0x19bc19a409d802e 0x192c2db8617057e)))) (q (q (q (w 0x37446a86bf08ce 0x9fc0aa81150f96 0x2a5444c88c30c0a 0x1243e28bbd10aa) (w 0x1744064804f002e 0x2643cc809d0fd6 0x12448a87c48093 0x12604c87990192)) (q (w 0x12402780170d5d 0x12400d87e28093 0x23540e983be8093 0x5c02486850d7e) (w 0x2400d80070faa 0x126038807a8037 0x1240b4813b0459 0x242027c6850f8a))) (q (q (w 0x1ee3f585d1002e 0x27141b884030e65 0x1062048c0170012 0x266342866903d6) (w 0xc3a04ec35f04f1 0x6a04fc2fb0186 0x164c59c40ad82ea 0x1c2c42a89650116)) (q (w 0x1fac00d80530ba2 0x2424587cb0d0e 0x164c048408b8396 0x1cd4530817d197e) (w 0x234c1cb88950156 0x1f4411686a51456 0x72c04587c5009e 0x1fac2e880170f32))))))) (q (q (q (q (q (q (w 0x243e580030d0e 0x13e00d848b00a6 0x5c01783ef0139 0xf542e88bb9000e) (w 0x14c00486870fd6 0xbe05e801b0916 0x1a7456c85910f09 0x90c10d821f0dca)) (q (w 0x2541af87dd0bba 0x1f9c01783d713c6 0x17445dc80170006 0x14c34387eb07aa) (w 0x2424580070036 0xee2017c7cb009e 0x187c3e881eb12ce 0x1e423b87990e6a))) (q (q (w 0x24289818911aa 0x174405687c506ee 0x1fac00d848b00a6 0x17740f1404f802e) (w 0x46c41f845107ee 0x69c06484210fba 0xc3f3804f11fa 0x14c01780090f96)) (q (w 0x182017c48b0036 0x6a027c01711aa 0x8b2030c009189e 0x1a6c03087e70516) (w 0x1e6403d87c5002e 0x14c017804f000e 0x186004801b0916 0x5c02c8c8b0c3d)))) (q (q (q (w 0x18405687c50012 0x1f9a017c02f0036 0x15b408a84710bc6 0x32450188270fba) (w 0x144c01788fd034e 0x6c245805300c2 0x122c00387d50012 0xbe3f180078012)) (q (w 0xa7a027c04f0f31 0xb640428267002a 0x5634281bf039e 0x2140fb8205001d) (w 0x5c40df81cf0276 0x14e34280490106 0x1eb40298c0716d9 0x10145514053802e))) (q (q (w 0x16541f885a708fa 0x1f7427884c90b9e 0xadc06e80e10a6a 0x225422d805514c2) (w 0x1f44352839706e2 0x1a1c003869900a6 0x123c00187e708fe 0x1f14004801b05ea)) (q (w 0x1fac01787cb00ca 0xcc0184053809e 0x123c02985d11686 0x1f2c03287c505ea) (w 0x243f58687005e 0x21f2019c04f0036 0xca000c001005a 0x5415d402d959e))))) (q (q (q (q (w 0x17a00ac6850092 0x2417b83b3091e 0x1265a180070036 0x1243e887770029) (w 0x1a1c27286a309d2 0xb42e889d50a12 0x1c3f1862d0f8a 0x1fac004804f002e)) (q (w 0x15a4000847c8093 0x17b41ba8a570a82 0x164c35087130b4e 0x1c28d87530ed6) (w 0x6c2e889d51686 0xc7402487eb0012 0x18b43e2802d009e 0x5c01980070fc6))) (q (q (w 0xaac10887dc8003 0x282c3f386bd0dea 0xeb441885350a7a 0x1c3f186870946) (w 0x1fac2e8800907de 0xc2a019c7630036 0xf2024c65d00c6 0x543e883b30732)) (q (w 0x18142f686bd14ae 0x17ac2c98c030b4e 0xe8c02484a30066 0x41f78b430d0e) (w 0x1f8c31687c50012 0x17440278017000e 0x5600d87eb005a 0x1f7401c83c90815)))) (q (q (q (w 0x2b1c29a87e70dea 0x6c004842d0ad6 0x1fac2e880070fc6 0x1e7c5d889d88067) (w 0x107c351853910da 0xfbc3438033002a 0x174402780090002 0x1a400d87eb005a)) (q (w 0x28ac485840a8003 0x1f8c04487d4802b 0x222016c007002e 0x1b40004033802e) (w 0xf601687990f96 0x2c943d685d1012d 0x1c3cc81a7018e 0xf400d87eb0002))) (q (q (w 0x64c0044007805a 0xcc034402d8036 0x173c0a880ec807b 0x243f587150fba) (w 0x2400d80030fce 0xf400387cb0f5a 0xb428089b28093 0x6c00485770dea)) (q (w 0x62422c809c805b 0x1fac2e88017166e 0x55c00486870036 0xb43ee404f8002) (w 0x2400d80030fce 0x1b3c06880bf009e 0x24e445b800710aa 0x401e8049002e)))))) (q (q (q (q (q (w 0x2b5200dc7d50f96 0x20b407f829115ca 0x602016cb25099e 0x6c0198001002e) (w 0x60178069000e 0x600080290011 0x6434840078b46 0x2600085990bae)) (q (w 0x302446a80a10c8d 0x5e00086bf0bae 0x175c00c88b90d3d 0x6e00084250b32) (w 0x644078b470fa1 0x2014c5e70bae 0x1a64014402f8ee6 0x1f2c2cc80030fce))) (q (q (w 0xdac04340298002 0x19f438d87e70636 0x175c59640338002 0x148c214803d8002) (w 0x1f2c33e80330a3a 0x237a019c0290002 0x1e4c33d84290822 0x42eb8599168e)) (q (w 0x18cc60d8b188093 0x1c6c2d5801f0852 0x1afc33e86990996 0x42eb85990032) (w 0x21c1b58048803f 0x175c00c801f0fce 0x854100800f17c6 0x19f401486f90066)))) (q (q (q (w 0x401787cb0b32 0x200fc7c50012 0x41440540339222 0xc3f385e7168e) (w 0x16d41f187d5071a 0x82c33e85990bb6 0x305449e40498002 0xe3408689af0e36)) (q (w 0x1f2c02481210faa 0x4105867d07d6 0x1f2c3ea838d0ee2 0xd45e985ba8093) (w 0xe3402487ad0052 0xcc3ea87cb021a 0xfe424180f28053 0x1a342e084bd0cf6))) (q (q (w 0x19f42eb84490032 0xd600084250b32 0x7e3e2801f0052 0x170a014c9090001) (w 0x112449a801900de 0x166433e85d71812 0x2024c001084a 0x12e40a0404f954e)) (q (w 0x7ec39f88df0c46 0x175c22182150402 0x1be426c802f0b32 0x14e000867d06d2) (w 0xdac02ac80f0fa1 0xc3f3804f0d32 0x16642eb800900a6 0x1663e280010f96))))) (q (q (q (q (w 0x12ac2ce87290fa1 0x11fc26786990d06 0xd40018bd90fce 0x1f2c33e891100a6) (w 0x1f54000802f0f5a 0x7c3e2879900b2 0xbe2408c3e803f 0x121a029c0010cfa)) (q (w 0x10a202cc4930846 0x22e407b883b0a06 0x242460483f90e3e 0x166433e85d70032) (w 0x237202fc0010d36 0xf7437b84db1166 0x18600085d70cfa 0x2031c62904f5))) (q (q (w 0xf7400040658cfa 0x1b61ed800080d3 0x2037c67f0001 0x302400040798416) (w 0x20e46c800080f7 0x2043c5b30001 0xfa400040898b5e 0x24610080008117)) (q (w 0x204ac2150001 0x240400040978b6a 0x2ae38c8000813b 0x2056c54b0001) (w 0xc5400040b59716 0x2ee5ce80008173 0x205ec3e70001 0x308c00040bf9666)))) (q (q (q (w 0x30e11380008183 0x2046c08d0001 0x1c14d40c58676 0x31e0738000800f) (w 0x2065cc910001 0x23fc00040cd8a66 0x34e2eb800081a3 0x206cc8c50001)) (q (w 0x22f400040e1961e 0x396152800081c7 0x2073c5990001 0x1a9c00040e987d6) (w 0x3b63c3800081d7 0x2078c97b0001 0x92c00040f386ba 0x3e6221800081eb))) (q (q (w 0x207dc43f0001 0x1bdc000403b8076 0x406408800081fb 0x2082c2650001) (w 0xa4c0004047808e 0x42646d8000820f 0x2085c1ff0001 0x1e24000410f860a)) (q (w 0x44e48980008223 0x208ac2070001 0x3bc000411b8426 0x47613a800081df) (w 0x2090c2730001 0x36c000412383be 0x496136800081b7 0x2094c2330001)))))))) (q (q (q (q (q (w 0x6400040a18142 0x4ae23180008033 0x2012000c1270001 0x2ec0078be30b8e) (w 0x1a407e8121020a 0x1a606980e700ca 0x17540d383530231 0x23e427541198072)) (q (w 0x1852090c69b01ce 0x8dc0ed8b5d05e6 0x3c02b80750242 0x25a02bc0d30d36) (w 0x1d6032808b012a 0x243c0fa803d00c5 0x258402b8091046a 0x1a6c07387990232))) (q (q (w 0x1f740698109164a 0x3c025805c80af 0xc641b580910fa2 0x1a403a8057135e) (w 0x39c03280d30032 0x1eb408181090d36 0x7c3e28035164a 0x18a4017827a80af)) (q (w 0x243c0fa803d01f2 0x39c0328091046a 0xbe01980d30d36 0x1eb40958b4711a1) (w 0xbc03a804717c6 0x34c019801900d2 0x1f5434d80e700ca 0x7c3e28057006a)))) (q (q (q (w 0xbe3598626803f 0x203c3e88b470979 0x19400187e70d32 0xe06980e70032) (w 0xd645a834f038d 0xe00f87cb0006 0x1ec603811d0f85 0x39c03280d30032)) (q (w 0x1e6401f87d4807b 0x1f52023c01f0006 0x7c00187cb041a 0x119403580b68007) (w 0x1ddc04480bf07ca 0x15e08a80e700ca 0x6c34f826107f1 0x6e07380190db6))) (q (q (w 0x1f5405d84230c71 0x18e07e8799007e 0x170405d847507f1 0x43c34680a70a9e) (w 0x39c219844901a6 0x18e0318069884a 0x7c01f80090fa9 0x2ea023c0470f32)) (q (w 0x39c46487d100a6 0x11c01480fd0d36 0x1f441e2801480d7 0x194069803d0112) (w 0x39c08885d50072 0x11c59287ad0d36 0x1ac126807b0fba 0x10a200ac01f007e))))) (q (q (q (w 0x64029803d81e6 0x1ae46487d101a6 0x1940738b25002a 0x7c18380470d36) (w 0x1e6400f803f0faa 0x5400b87d4802b 0x9a00ac01f007e 0x36044890f001a)) (q (w 0xc1c34d80e700d5 0x11c00a8065164a 0x34200ac799003e 0x39c06980a1001a) (w 0x3f4034400d80ca 0x108c33d402780ca 0x42c08d8be30852 0x1a6c03280e701c6))) (w 0x9c034861107e6 0x5c0328047002a 0x5e00f803f0faa 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,70126036420842893163659396),(1,14295679103),(2,8117522257818525302825),(3,2007092),(4,14295769214),(6,584372080963861438906957037613),(9,5704785945),(10,14295433343),(11,117108189265945),(12,127558517170381),(13,1044952224961118304),(14,3136275280045185146885),(15,1744948),(18,116561655931021),(20,14295834668),(21,116561118920801),(22,1098996520874074265),(23,9076897082984795431075),(24,314468204079177131612887466000),(25,1482796),(26,106115086680117),(29,1098968473394454568),(30,9002993004851764822184),(31,4362510361),(32,83566910677021),(33,110513871986784),(34,134153372082234),(35,14295679128),(36,64382679411855986988425260),(37,527420794158565854510888476717),(38,77380476696671216683188252),(39,1540277),(40,130306959982688),(41,1108009767845667003),(42,9076843043635946577975),(43,70125741277431416759500844),(44,986394433548173408),(45,38385682434772233886081037),(46,7859182270743934296160),(47,963887430527819820),(48,14295834777),(49,73752334178746079348793397),(50,2007253),(51,4300336357952701474413700505239580),(52,1098988273194221665),(54,13758963909),(55,2007221),(56,112709404557340),(57,918813498284212269),(59,14228324417),(60,12148088997),(61,1941548),(62,9076622312822406815768),(65,127558516908076),(67,129757942939812),(68,1099008067021586628),(69,14295801989),(70,73753182904654543158083784),(71,102266795728959),(72,12148056227),(73,1107991619661373485),(74,12148056197),(75,1099005867595432100),(76,9039773893659764031516),(77,8781713156155114659981),(78,12617949353),(79,5704687635),(81,116554742538269),(82,46732935602205),(84,7674714813513627435144),(85,127556503502892),(86,905293348049707033),(87,131403116503085),(88,4362575925),(89,46732935602201),(90,134155586871497),(92,12617949347),(93,1941722),(94,127557107228716),(96,118761551708293),(97,16845971643),(98,140753461944521),(99,99517614858376),(101,1482921),(102,134156257960137),(105,233),(108,14430052518),(109,109963445084313),(111,106113610686590),(112,968384433018437794),(113,14295834788),(114,134156257927332),(115,227),(116,134156257665188),(117,127558181560484),(118,1482885),(119,117111478624409),(120,12617949317),(122,17181794512),(124,1044959372995371172),(125,9445831974905823641805),(128,16375947308),(130,134153908953221),(131,118761551708361),(132,12953493548),(133,11074297900),(137,129755526799404),(138,11342749740),(143,1153052362329890912),(145,8560194579841353457760),(146,16510705830),(148,70125630542929826489073760),(152,116556755902524),(155,842272647530135580),(156,102815008776220),(157,102814740275228),(164,9445723868168969199712),(165,91814120202265),(178,4685752250888431706147),(180,846764701211787292),(183,120409476784156),(186,53332018634781),(192,7121267455299892379677),(193,137455463833726),(196,572010485164466207),(225,5192915902912189920106097669029984),(229,106113677860892),(230,88520954478620),(233,106113677393948),(236,106113677860960),(249,121509792972828),(254,606660744880379261779556352168),(263,842262201163087900),(264,40135395975193),(267,6641584561993418833965),(296,14228119617),(311,129205167022124),(317,1053944579064422445),(318,9076897086833690108051),(330,8117414171977224183836),(334,8707709976289287110700),(337,8707709976288884260908),(349,990895282853085212),(355,572010484829143062),(369,106114751733804),(383,382836206574133256),(399,77378373745328263753629724),(401,121501874036756),(412,122610110759111),(421,4706034071859358017216322455412756),(424,531460494117494822),(427,32439284441133),(439,106115557187612),(444,106115557138460),(462,74356354321664028827656339),(466,609136625364445089288615026773),(468,12282151038),(510,106115489931424),(511,2109551354649899800941963736416260),(530,2023550),(531,6936818032815906062364),(537,17248559230),(539,490949539156008968),(548,1958014),(563,14027399264),(566,14026940512),(567,106115019571228),(590,1067469668442710045),(601,29140078272532),(611,128657692295196),(620,119311307055200),(638,1108019663920160987),(660,121510330736668),(661,995415378645057633),(675,9224471039422963974343),(680,1126035162746568830),(731,869297544097431596),(783,134153372082220),(786,1126020315983863836),(811,972865490711093381),(834,106115556016156),(838,16845996158),(840,13691789438),(847,128656551690336),(856,32439150157844),(858,954832944353353757),(863,17248559200),(864,1099007515789058231),(875,314455510505631621996639027204),(877,17248010336),(882,16624242828372074685399044),(884,106113476534368),(903,13422633001),(934,12953460894),(943,110513871921248),(950,32039338390617948640468996),(955,15906586668),(969,120409141239955),(992,2109581070651377791236862640332820),(1016,129205234262060),(1028,30240126738437),(1031,9076843043631986597943),(1058,47834460618772),(1061,102258675392541),(1066,3691421716),(1082,16845856894),(1092,29140078272537),(1101,4685752250888431747114),(1108,4362559541),(1115,106115557187628),(1127,328785314464317460),(1130,12953460780),(1149,1126003273486327852),(1150,3579051196402905620505),(1153,50583374045204),(1159,130857454461091),(1170,3837359656632314044433),(1185,117659959025761),(1190,75323526160422),(1195,14228652184),(1200,106115422920800),(1216,50583239565337),(1237,1071984269831364809),(1241,134702792401050),(1243,1499286),(1257,38385571736285695195611140),(1265,436871705521192977),(1269,134153372082204),(1317,292768064196681769),(1320,74357498213472275128451237),(1345,12282175632),(1346,1153027620096704561),(1354,32439150026777),(1360,46733204037657),(1426,1499305),(1431,436895897126084637),(1443,16845996219),(1446,954846687443263509),(1471,100067035119783),(1506,16510279843),(1516,436884901003075613),(1544,1107986124519972996),(1559,12282355862),(1634,102258943959085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2366294 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x19400f801500c5 0x2c94183800c804f 0x11c01380590176 0x1f5400b801f002a) (w 0x363cc801f007e 0x34032802d00bd 0x14a200bc003002b 0xc2c256842906c6)) (q (w 0x11c4331808b0d82 0x37407b82c7001e 0x14c1978331046a 0x1a6c073804b0fa2) (w 0x34032802d0fce 0x2f140074027803e 0x9c26c805d0cae 0x1a6c54181d5002e))) (q (q (w 0x36a00bc00d0006 0x492013c00d01de 0x3e42148217046a 0x11fc26180c109fa) (w 0x1a6c006806501fe 0x34c0738019004e 0x34c00c803c805b 0x14c01ec06501ce)) (q (w 0x9c3ea88a90fa2 0x1a6c00b801f060e 0x41a001c0e70006 0x177407180570902) (w 0x12200bc00d09b6 0x9e03281010052 0x3a00dc0d30035 0x120413e802f0182)))) (q (q (q (w 0xc013402980ca 0x9c00b801a804f 0xc00440178006 0x19407785468013) (w 0x6e07385c1001a 0xa426d83390aa1 0x34c2e0801b007a 0x109400680e70892)) (q (w 0x1a342a3401b90ea 0x112406980190b82 0x66212806501ce 0x6200dc3070035) (w 0x23c52587ad01de 0x2400f87d50036 0x2600b8003001a 0x133c0164015802a))) (q (q (w 0x1841fc4017801a 0x112406985c1002e 0xc1c212800d01ce 0xc0048015003e) (w 0x2608a80e88007 0x17741fb8a5101c9 0x1a006c69901ce 0x1e1a786850082)) (q (w 0x29445bf88d50539 0x39c2ee83f701b2 0x5e01282a2802b 0x2cc3e540198156) (w 0xc3e287e30f32 0x23403380988037 0x1f2a00fc0d311aa 0x26043cc402780aa))))) (q (q (q (q (w 0xc05186248053 0xb63e288b70d66 0x1a6407380d3101d 0x9a017c7bd0f76) (w 0x9e34c80e701a6 0x22dc00180e7003d 0x250c0168026803f 0xf61b18b2e805b)) (q (w 0xc3e287e302de 0x1f2c1ab87d0807f 0x250c01f8041805e 0x24006402d805a) (w 0x1b41378428807f 0x4541718113053a 0xfc33488fb01c2 0x5c0894047916e))) (q (q (w 0x5e001811505c6 0x17544f182ff0061 0x1f743d680cf0072 0x1f8c3cc87cb0f8a) (w 0xb445b8047002e 0x180421440318006 0xb8c089829d00da 0xfc0038015022a)) (q (w 0xb407385dd1356 0x1c00b40158d32 0x278c4e940078012 0x1f443d68809019e) (w 0xbc3f187990f96 0xc0188015000e 0x3a003c02d0eee 0x64038810b084e)))) (q (q (q (w 0x34c46a801f017a 0x5d40e588b70006 0xc02387e30f8a 0x250c0138007005a) (w 0x32003c02d0eee 0xd1a004c5dd03fa 0x19a4011821703e2 0x39c0128089010e)) (q (w 0x2a2006c36f0006 0x249404286e5129a 0x294432483f10c52 0x4e40c480eb0e9a) (w 0x5a4284852b0882 0xc073800d0576 0x1eb41b781cb0f96 0x1f742ea80d30fba))) (q (q (w 0x215404f80d70012 0x72c1b783fd0f5a 0x1f8c3e587c5007a 0x1a64003802d0006) (w 0x2ec00380410036 0x3a2003c943005a 0x112004c06f00f2 0x1bc07380d3101e)) (q (w 0x250c34c80070f96 0x36001802a800f 0x1c00ac2510fa9 0xc3f140078006) (w 0x1ec46a8646802f 0x6622480d30866 0x112421980c50d21 0x1f1404980188037)))))) (q (q (q (q (q (w 0x1a200cc007084a 0x64003801b00de 0x32c00fc00d0033 0x96019801e8047) (w 0x2dfc1a881370fa1 0x170a013c68b0436 0x1094073844901a6 0x1f5400f8007004e)) (q (w 0x1e3e580230032 0x943d68bd90fa9 0x1e00380230032 0x1f143ea80b10261) (w 0x112436d81c28033 0x1a3200fc42501ce 0x39c22486db01f6 0x193a00fc01f0cd2))) (q (q (w 0x1afc23388d500f6 0x38400581288047 0x1c01a87c48017 0x9e0018019004b) (w 0x47a016c0d3003d 0x112436d814900a2 0x1f8c3ea80130f32 0x1e640e6802d0006)) (q (w 0x943f187d50026 0x4e0018007004e 0x1f2a005c5dd0015 0x4c00187e3014a) (w 0x3d434f40138f8a 0x1b6c00f8467018a 0x27200fc44901a6 0x84063402586f2)))) (q (q (q (w 0xc02182ef0002 0x1e407385df012e 0xec098402180de 0x1e411d80250faa) (w 0x1f52012c00300de 0x240128021093a 0x2600980070006 0x1f9a010c0d30245)) (q (w 0xc3f1800b108a 0x400883fe8017 0xf1400587dd0e1e 0x1f2c3d6806f012e) (w 0x1e6400187e30192 0x2e06980e70106 0x2b43e8836b0f25 0x2d423380f50852))) (q (q (w 0x1afc07387cb00de 0x1f7438787c08023 0x24404a800f0022 0x39c06980830016) (w 0x11bc06487cb0f5a 0x2e3cc80030fc6 0x10f2008c06f13d5 0xf1c28b843708aa)) (q (w 0x1b5c12e876d006e 0x226c19f805b02ca 0xbf41cb86a5003a 0x1f7438787d11096) (w 0xc3f1802112c2 0x1bc30f87cb0f5a 0x26a005c00b0022 0x131c039862308da))))) (q (q (q (q (w 0xa540b480bb03e6 0x3c4007813b0f26 0x1ad466281cd0172 0x4c41a780d30106) (w 0x2400587d512ae 0x4c003800301ce 0x1f42003c007003e 0x1f8c3e287991542)) (q (w 0x2e001816f0013 0x1f8c28980290f89 0x34001800b0027 0x26cc085820e8017) (w 0x1b405e80cd010e 0x17743bb87f10852 0x2bc0618346803b 0xe943f389ab01b2))) (q (q (w 0x33c00e830f0cba 0xdbc00b87c50f32 0x342ee869b01ce 0xc003800b0012) (w 0xcd2005c0030026 0x3646780dd0296 0x1e643ee87ad019e 0x2c9400b80138f8a)) (q (w 0x2e00580070d36 0x1344d980b5168d 0x74c07386bf063e 0x1ac4011401d86de) (w 0x1e6406787d10bba 0x2c00e80170f8a 0x1afc5428210802f 0x74c3eb87970f52)))) (q (q (q (w 0xc592801306de 0x1c00b80090d36 0x1dc3ea800b0006 0x222401140098006) (w 0x2c3e287990bba 0x30bc2db40138012 0x1f44444811701ba 0x1eb45a68039152a)) (q (w 0x2c943e287990fba 0x2c00180070026 0xc03b87d50012 0x1a433481828013) (w 0x2400f869b0036 0x260018957000e 0x1a6c001807d0fc5 0x2e0048007021a))) (q (q (w 0x2c541807f0dd1 0x2a0a005c009000e 0x240e5800b01be 0xf43f1400b800e) (w 0x4e00187c50302 0x76435f88d50781 0x1f143f180d50966 0x2400380030026)) (q (w 0xc00c40098016 0xac00f400b8012 0x2600580030012 0x24001801112ad) (w 0x3c07b89b68017 0x2c18c809101da 0x2e004806f000e 0x11442ee83f70695))))))) (q (q (q (w 0x240c2b887dd0fce 0x32428981a711fa 0x1f9a008c0030fc6 0x1d7c09480050646) (w 0x1eb400187e312c2 0x32403781050bba 0x1eb400880030fc6 0x1f72002c7990196)) (q (w 0x1eb40648005001a 0x1a6c00187e30f32 0x2400189570196 0x9ea002c00b000e) (w 0x8d448781f50c02 0x17741ce800f0122 0x424076869b01ce 0x2a0c0ea807f0102))) (q (q (w 0x3042005c04f06d6 0x2c06980010122 0x3b434d800301ce 0x400180148003) (w 0xe07b83a88003 0x1124069890f001d 0x1400080ed0006 0x70012)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h28 h44 h51 h56 h58 h60 h62 h64 h74 h89 h92 h95 h126 h188
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u115 := (R (R (R Z4160 u51 51) u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z899,Z1831,(R u101 Z2742 101)⟩,⟨(R u71 Z321 71),Z1085,(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨Z531,(R u57 Z1251 57),(R u101 Z2317 101),Z3385⟩,⟨(R u7 Z720 7),Z1554,Z2477,Z3816⟩⟩,⟨⟨(R u65 Z65 65),Z928,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z2829 u39 39) u51 51) u56 56)⟩,⟨(R u71 Z367 71),Z1127,Z2148,(R u57 Z3116 57)⟩,⟨(R Z594 u74 74),Z1358,Z2362,Z3501⟩,⟨Z768,Z1574,(R u121 (R u115 Z2529 115) 121),Z3965⟩⟩,⟨⟨Z178,(R (R (R Z991 u18 18) u28 28) u148 148),(R u101 Z1933 101),(R u120 Z2903 120)⟩,⟨Z447,(R Z1177 u95 95),Z2218,(R (R Z3235 u64 64) u191 191)⟩,⟨Z637,(R Z1472 u157 157),Z2392,Z3613⟩,⟨Z788,(R (R Z1657 u92 92) u95 95),(R u115 Z2641 115),Z4025⟩⟩,⟨⟨(R Z269 u5 5),(R Z1046 u5 5),(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨Z496,(R u120 Z1217 120),(R Z2273 u124 124),Z3319⟩,⟨Z682,Z1514,(R Z2432 u103 103),Z3696⟩,⟨Z808,Z1754,(R u115 Z2683 115),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z904,(R (R Z1843 u44 44) u164 164),Z2772⟩,⟨(R u7 Z335 7),(R (R Z1099 u18 18) u150 150),(R u121 Z2109 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z541 u67 67),Z1294,Z2329,Z3412⟩,⟨(R Z728 u143 143),Z1558,Z2484,Z3822⟩⟩,⟨⟨(R Z87 u74 74),(R u115 Z947 115),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 (R u115 Z2839 115) 120)⟩,⟨Z386,(R u7 Z1135 7),(R Z2166 u74 74),(R u57 Z3124 57)⟩,⟨(R (R Z598 u74 74) u92 92),(R (R Z1365 u28 28) u155 155),Z2373,Z3521⟩,⟨Z772,Z1614,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3990⟩⟩,⟨⟨Z184,(R (R (R Z996 u18 18) u28 28) u148 148),(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨Z453,Z1187,Z2222,(R Z3259 u95 95)⟩,⟨(R Z651 u69 69),(R (R Z1496 u89 89) u95 95),(R Z2404 u39 39),Z3645⟩,⟨Z795,Z1724,(R u115 Z2645 115),Z4041⟩⟩,⟨⟨Z287,Z1053,Z2055,(R u121 Z2931 121)⟩,⟨Z503,(R u120 Z1223 120),(R u37 Z2281 37),Z3324⟩,⟨(R Z699 u74 74),(R Z1525 u62 62),Z2439,Z3743⟩,⟨(R u1 Z823 1),Z1758,(R u120 Z2692 120),(R (R Z4151 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z908,Z1849,(R u120 Z2783 120)⟩,⟨(R u7 Z341 7),Z1108,Z2126,(R u57 Z3015 57)⟩,⟨Z548,(R (R (R (R Z1314 u18 18) u28 28) u58 58) u154 154),Z2340,Z3424⟩,⟨(R u71 Z742 71),Z1563,Z2488,Z3854⟩⟩,⟨⟨Z157,Z954,(R u37 Z1908 37),(R u115 Z2850 115)⟩,⟨(R u1 Z401 1),(R u7 Z1143 7),Z2170,(R u121 Z3149 121)⟩,⟨Z609,(R (R (R Z1390 u89 89) u92 92) u95 95),(R Z2380 u126 126),Z3547⟩,⟨Z776,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2589,Z4001⟩⟩,⟨⟨(R Z188 u67 67),(R Z1020 u92 92),Z2011,(R u57 Z2919 57)⟩,⟨Z457,Z1199,Z2254,(R Z3263 u95 95)⟩,⟨Z664,Z1501,Z2411,Z3665⟩,⟨Z799,Z1729,(R u60 Z2662 60),(R (R Z4063 u62 62) u126 126)⟩⟩,⟨⟨Z293,Z1060,Z2064,(R u121 Z2936 121)⟩,⟨(R Z515 u3 3),(R u120 Z1227 120),(R u37 Z2294 37),Z3352⟩,⟨(R Z703 u74 74),Z1531,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u65 Z843 65),Z1765,(R u37 Z2710 37),(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z913,Z1869,Z2798⟩,⟨(R u71 Z362 71),Z1121,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 (R u115 Z3039 115) 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1338 u74 74) u89 89) u92 92),(R Z2353 u62 62),Z3446⟩,⟨Z759,Z1568,(R u121 (R u115 Z2516 115) 121),(R (R Z3958 u62 62) u126 126)⟩⟩,⟨⟨Z161,(R Z964 u67 67),(R u37 Z1913 37),(R u120 Z2895 120)⟩,⟨Z441,(R u71 Z1161 71),(R (R Z2194 u44 44) u171 171),Z3226⟩,⟨Z628,Z1449,Z2385,Z3601⟩,⟨Z780,(R (R Z1653 u92 92) u95 95),Z2593,(R (R Z4015 u62 62) u126 126)⟩⟩,⟨⟨Z247,Z1025,Z2029,(R u57 Z2923 57)⟩,⟨Z461,Z1210,Z2262,(R u120 Z3310 120)⟩,⟨(R Z673 u142 142),Z1506,Z2418,Z3689⟩,⟨Z803,Z1749,(R u115 Z2676 115),Z4106⟩⟩,⟨⟨(R u7 Z305 7),(R Z1072 u69 69),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z523,(R u57 Z1244 57),(R u101 Z2310 101),Z3373⟩,⟨(R u7 Z713 7),Z1538,Z2468,Z3757⟩,⟨Z892,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2729 101),Z892⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z901,Z1837,Z2748⟩,⟨(R u71 Z330 71),Z1091,(R u121 Z2100 121),(R (R Z2998 u124 124) u126 126)⟩,⟨Z535,(R u57 Z1253 57),(R u101 Z2320 101),Z3386⟩,⟨(R u7 Z722 7),Z1555,Z2479,Z3817⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z940 u3 3) u51 51),(R u101 Z1891 101),(R u120 (R u115 Z2833 115) 120)⟩,⟨(R u71 Z368 71),Z1128,Z2155,(R u57 Z3117 57)⟩,⟨(R (R Z595 u74 74) u92 92),(R (R Z1362 u28 28) u155 155),Z2366,Z3505⟩,⟨Z769,Z1606,Z2541,(R (R Z3978 u62 62) u126 126)⟩⟩,⟨⟨Z181,(R (R (R Z992 u18 18) u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2904 120)⟩,⟨Z450,Z1182,Z2219,(R (R Z3236 u64 64) u191 191)⟩,⟨Z638,(R Z1473 u157 157),Z2394,Z3632⟩,⟨Z790,(R Z1658 u92 92),(R u115 Z2642 115),Z4026⟩⟩,⟨⟨(R Z270 u5 5),(R Z1047 u5 5),Z2052,(R u57 Z2928 57)⟩,⟨Z497,Z1219,(R Z2274 u124 124),Z3321⟩,⟨Z687,Z1517,(R Z2434 u103 103),Z3701⟩,⟨Z809,Z1755,(R u120 Z2685 120),(R (R Z4138 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z905,(R (R Z1844 u44 44) u164 164),(R (R Z2774 u56 56) u62 62)⟩,⟨(R u7 Z336 7),(R (R Z1102 u18 18) u150 150),Z2117,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z545 u67 67),(R (R (R (R Z1310 u18 18) u28 28) u58 58) u154 154),Z2330,Z3413⟩,⟨(R u71 Z733 71),Z1559,Z2485,Z3823⟩⟩,⟨⟨Z141,Z948,Z1905,(R u120 Z2841 120)⟩,⟨Z387,(R u7 Z1137 7),(R Z2167 u74 74),(R u121 Z3142 121)⟩,⟨Z599,(R (R Z1366 u28 28) u155 155),(R Z2376 u126 126),Z3524⟩,⟨Z773,Z1620,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3991⟩⟩,⟨⟨Z185,Z997,(R u101 Z1939 101),(R u120 Z2909 120)⟩,⟨Z454,Z1193,Z2250,(R Z3260 u95 95)⟩,⟨Z652,(R Z1498 u89 89),(R Z2406 u39 39),Z3651⟩,⟨Z796,Z1726,(R u115 Z2646 115),(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨Z288,Z1054,(R u120 Z2056 120),(R u121 Z2932 121)⟩,⟨Z509,(R u120 Z1224 120),(R u37 Z2285 37),Z3327⟩,⟨(R Z700 u74 74),Z1527,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨(R u1 Z825 1),(R Z1760 u97 97),Z2700,(R (R Z4156 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z909,Z1865,(R u120 Z2791 120)⟩,⟨(R u7 Z342 7),Z1109,Z2135,(R u121 (R u115 Z3036 115) 121)⟩,⟨Z557,(R (R (R Z1335 u74 74) u89 89) u92 92),Z2342,Z3425⟩,⟨(R u71 Z746 71),Z1564,(R u57 Z2493 57),Z3866⟩⟩,⟨⟨Z158,(R u115 Z956 115),(R u37 Z1909 37),(R u120 Z2887 120)⟩,⟨(R Z410 u137 137),(R u7 Z1145 7),Z2188,(R u121 Z3150 121)⟩,⟨(R Z621 u5 5),(R (R Z1391 u89 89) u92 92),(R Z2381 u126 126),Z3550⟩,⟨Z777,(R (R Z1630 u64 64) u160 160),Z2590,Z4005⟩⟩,⟨⟨(R Z189 u67 67),(R Z1021 u92 92),Z2022,(R u57 Z2920 57)⟩,⟨Z458,(R Z1205 u56 56),Z2256,(R u120 Z3298 120)⟩,⟨Z665,Z1502,Z2412,Z3666⟩,⟨Z800,Z1732,Z2663,Z4073⟩⟩,⟨⟨(R Z296 u69 69),Z1064,(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨(R Z519 u3 3),(R u120 Z1228 120),(R Z2299 u173 173),Z3353⟩,⟨(R Z704 u74 74),Z1532,Z2463,Z3753⟩,⟨(R u65 Z849 65),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R u37 Z2712 37),(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z917,Z1870,(R Z2804 u126 126)⟩,⟨(R u71 Z363 71),Z1123,(R (R Z2142 u58 58) u170 170),(R u121 (R u115 Z3040 115) 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1339 u74 74) u89 89),(R Z2354 u62 62),Z3469⟩,⟨Z761,Z1569,(R u121 Z2519 121),Z3961⟩⟩,⟨⟨(R Z162 u3 3),Z970,(R u37 Z1915 37),(R u120 Z2898 120)⟩,⟨Z443,(R u71 Z1167 71),(R (R Z2195 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z631,Z1451,Z2386,Z3602⟩,⟨Z782,(R (R Z1654 u92 92) u95 95),(R u115 Z2627 115),Z4017⟩⟩,⟨⟨Z261,Z1028,(R (R Z2034 u39 39) u56 56),(R u57 Z2924 57)⟩,⟨Z462,(R u120 Z1212 120),Z2264,(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z675 u142 142),Z1508,Z2420,Z3690⟩,⟨Z804,Z1750,(R u115 Z2677 115),Z4108⟩⟩,⟨⟨(R u7 Z314 7),(R Z1073 u69 69),(R u57 Z2080 57),(R u121 (R Z2945 u89 89) 121)⟩,⟨Z525,(R u57 Z1245 57),(R u101 Z2311 101),Z3375⟩,⟨(R u7 Z714 7),Z1540,Z2472,Z3810⟩,⟨Z894,Z1818,(R u101 Z2732 101),Z894⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z902,(R (R Z1839 u44 44) u164 164),Z2753⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1097 u18 18) u150 150),(R u121 Z2102 121),Z2999⟩,⟨Z538,(R u57 Z1254 57),(R u101 Z2322 101),Z3388⟩,⟨(R u7 Z723 7),Z1556,Z2482,Z3820⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z943 u3 3) u51 51),(R u101 Z1892 101),(R u120 Z2834 120)⟩,⟨(R u71 Z369 71),Z1129,Z2164,(R u57 Z3118 57)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z1363 u28 28) u155 155),Z2368,Z3517⟩,⟨Z770,Z1608,(R (R Z2562 u58 58) u178 178),Z3981⟩⟩,⟨⟨Z182,(R (R (R Z994 u18 18) u28 28) u148 148),(R u101 Z1936 101),(R u120 Z2906 120)⟩,⟨Z451,Z1183,Z2220,Z3245⟩,⟨Z644,(R (R Z1494 u89 89) u95 95),Z2398,Z3635⟩,⟨Z791,Z1712,(R u115 Z2643 115),(R (R Z4032 u62 62) u126 126)⟩⟩,⟨⟨Z284,(R Z1049 u5 5),(R u120 Z2053 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z499,(R u120 Z1221 120),Z2276,Z3322⟩,⟨Z688,(R Z1523 u62 62),Z2435,Z3703⟩,⟨Z810,Z1756,(R u120 Z2686 120),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z906,Z1845,(R (R Z2777 u56 56) u62 62)⟩,⟨(R u7 Z339 7),Z1103,Z2122,(R u57 Z3011 57)⟩,⟨Z546,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2333,Z3415⟩,⟨(R u71 Z736 71),Z1560,Z2486,Z3824⟩⟩,⟨⟨Z155,(R u115 Z950 115),(R u37 Z1906 37),(R u115 Z2843 115)⟩,⟨(R u1 Z389 1),(R u7 Z1139 7),(R Z2168 u74 74),(R u121 Z3143 121)⟩,⟨Z602,(R (R (R Z1388 u89 89) u92 92) u95 95),(R Z2378 u126 126),Z3525⟩,⟨Z774,(R (R Z1627 u28 28) u160 160),(R (R (R Z2567 u18 18) u58 58) u178 178),(R (R Z3997 u62 62) u126 126)⟩⟩,⟨⟨Z186,(R Z1018 u92 92),(R u101 Z1940 101),(R u120 Z2910 120)⟩,⟨Z455,Z1194,Z2251,(R Z3261 u95 95)⟩,⟨Z654,(R (R Z1499 u89 89) u95 95),(R Z2408 u39 39),Z3661⟩,⟨Z797,Z1727,Z2647,Z4050⟩⟩,⟨⟨Z290,Z1056,(R u120 Z2057 120),(R u121 Z2933 121)⟩,⟨Z512,Z1225,(R u37 Z2287 37),Z3328⟩,⟨(R Z701 u74 74),Z1528,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨(R (R Z833 u18 18) u145 145),(R Z1761 u97 97),(R u37 Z2703 37),(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z910,Z1867,(R u120 Z2792 120)⟩,⟨(R u7 Z343 7),Z1113,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1336 u89 89) u92 92),Z2344,Z3427⟩,⟨(R u71 Z749 71),Z1565,(R u57 Z2497 57),Z3868⟩⟩,⟨⟨Z159,(R u115 Z958 115),(R u37 Z1910 37),(R u120 Z2889 120)⟩,⟨(R u65 Z424 65),(R u7 Z1148 7),(R (R Z2191 u44 44) u171 171),Z3211⟩,⟨(R Z625 u5 5),(R (R Z1393 u89 89) u95 95),Z2382,Z3598⟩,⟨Z778,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2591,Z4008⟩⟩,⟨⟨(R Z190 u67 67),(R Z1022 u92 92),Z2024,(R u57 Z2921 57)⟩,⟨Z459,(R Z1206 u56 56),Z2258,(R u120 Z3299 120)⟩,⟨Z668,Z1503,Z2414,Z3668⟩,⟨Z801,(R Z1734 u33 33),(R u60 Z2667 60),(R (R Z4077 u62 62) u126 126)⟩⟩,⟨⟨(R Z298 u69 69),Z1067,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨Z520,(R u57 Z1239 57),(R u101 Z2304 101),Z3359⟩,⟨Z705,Z1534,Z2465,Z3754⟩,⟨(R Z859 u89 89),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R u37 Z2716 37),(R Z859 u89 89)⟩⟩⟩,⟨⟨⟨(R (R Z61 u18 18) u130 130),Z919,(R u37 Z1876 37),Z2806⟩,⟨(R u71 Z365 71),Z1124,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z579,Z1341,Z2356,Z3472⟩,⟨Z764,Z1571,(R u121 Z2523 121),Z3962⟩⟩,⟨⟨(R Z163 u3 3),Z976,(R Z1931 u166 166),(R u120 Z2901 120)⟩,⟨Z444,(R u71 Z1171 71),Z2201,(R (R Z3233 u64 64) u191 191)⟩,⟨Z632,(R Z1469 u157 157),Z2388,Z3604⟩,⟨Z785,(R (R Z1655 u92 92) u95 95),(R u115 Z2633 115),Z4018⟩⟩,⟨⟨Z264,Z1032,(R (R Z2035 u39 39) u56 56),(R u57 Z2925 57)⟩,⟨Z493,Z1213,Z2267,Z3317⟩,⟨(R Z678 u142 142),Z1511,Z2427,Z3691⟩,⟨Z805,Z1752,(R u120 (R u115 Z2679 115) 120),(R (R Z4112 u62 62) u126 126)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1075 u69 69),(R Z2086 u33 33),(R u121 Z2980 121)⟩,⟨Z526,(R u57 Z1248 57),(R u101 Z2313 101),Z3382⟩,⟨(R u7 Z716 7),Z1543,Z2475,Z3811⟩,⟨Z895,Z1819,(R u101 Z2734 101),Z895⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z903,(R (R Z1842 u44 44) u164 164),Z2760⟩,⟨Z334,(R (R Z1098 u18 18) u150 150),(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z540 u67 67),Z1288,Z2325,Z3390⟩,⟨(R u7 Z725 7),Z1557,Z2483,Z3821⟩⟩,⟨⟨(R u65 Z71 65),Z945,(R u101 Z1901 101),(R u120 (R u115 Z2837 115) 120)⟩,⟨(R u71 Z370 71),(R u7 Z1132 7),(R Z2165 u74 74),(R u57 Z3123 57)⟩,⟨(R Z597 u92 92),(R (R Z1364 u28 28) u155 155),Z2370,Z3519⟩,⟨Z771,Z1609,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3982⟩⟩,⟨⟨Z183,(R (R Z995 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2907 120)⟩,⟨Z452,Z1184,Z2221,Z3258⟩,⟨(R Z647 u69 69),(R (R Z1495 u89 89) u95 95),Z2401,Z3644⟩,⟨Z794,Z1723,(R u115 Z2644 115),Z4033⟩⟩,⟨⟨Z285,Z1051,(R u120 Z2054 120),(R u121 Z2930 121)⟩,⟨Z500,Z1222,(R u37 Z2278 37),Z3323⟩,⟨Z694,(R Z1524 u62 62),Z2437,Z3742⟩,⟨Z811,Z1757,Z2689,(R (R Z4145 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z907,Z1846,(R u120 Z2780 120)⟩,⟨(R u7 Z340 7),Z1107,Z2124,(R u57 Z3012 57)⟩,⟨Z547,(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),Z2336,Z3417⟩,⟨(R u71 Z740 71),Z1562,Z2487,Z3825⟩⟩,⟨⟨Z156,(R u115 Z952 115),(R u37 Z1907 37),Z2847⟩,⟨(R u1 Z398 1),(R u7 Z1141 7),(R Z2169 u74 74),(R u121 Z3144 121)⟩,⟨Z605,(R (R (R Z1389 u89 89) u92 92) u95 95),(R Z2379 u126 126),Z3545⟩,⟨Z775,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2588,Z3999⟩⟩,⟨⟨Z187,Z1019,Z1957,(R u120 Z2911 120)⟩,⟨Z456,Z1196,Z2253,(R Z3262 u95 95)⟩,⟨Z663,Z1500,Z2409,Z3663⟩,⟨Z798,Z1728,(R u60 Z2661 60),Z4056⟩⟩,⟨⟨Z291,Z1058,(R Z2059 u103 103),(R u121 Z2935 121)⟩,⟨(R Z514 u3 3),(R u120 Z1226 120),(R u37 Z2291 37),Z3351⟩,⟨Z702,Z1529,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3749⟩,⟨(R u65 Z840 65),(R Z1763 u97 97),(R u37 Z2706 37),(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z911,Z1868,(R u120 Z2795 120)⟩,⟨(R u7 Z344 7),Z1120,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1337 u74 74) u89 89) u92 92),Z2347,Z3443⟩,⟨Z758,Z1566,(R u57 Z2506 57),Z3951⟩⟩,⟨⟨Z160,(R u115 Z961 115),(R u37 Z1911 37),(R u120 Z2893 120)⟩,⟨(R (R Z436 u74 74) u89 89),(R u7 Z1149 7),(R (R Z2193 u44 44) u171 171),Z3225⟩,⟨Z626,Z1447,Z2383,Z3599⟩,⟨Z779,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2592,Z4011⟩⟩,⟨⟨(R Z191 u67 67),Z1023,Z2026,(R u57 Z2922 57)⟩,⟨Z460,Z1209,Z2260,Z3300⟩,⟨Z671,Z1505,Z2415,Z3670⟩,⟨Z802,(R Z1735 u33 33),(R u120 (R u115 Z2674 115) 120),Z4105⟩⟩,⟨⟨(R u7 Z304 7),(R Z1070 u69 69),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨Z522,(R u57 Z1242 57),(R u101 Z2307 101),Z3372⟩,⟨(R u7 Z710 7),Z1537,Z2466,Z3756⟩,⟨Z891,(R u115 Z1799 115),(R u37 Z2719 37),Z891⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z922,(R u37 Z1885 37),Z2821⟩,⟨(R u71 Z366 71),Z1126,Z2144,Z3105⟩,⟨(R (R Z593 u74 74) u92 92),Z1353,Z2359,Z3500⟩,⟨Z765,Z1572,(R u121 (R u115 Z2525 115) 121),Z3964⟩⟩,⟨⟨(R Z164 u3 3),Z977,(R u101 Z1932 101),(R u120 Z2902 120)⟩,⟨Z446,(R u71 Z1174 71),Z2217,(R (R Z3234 u64 64) u191 191)⟩,⟨Z635,(R Z1470 u157 157),Z2389,Z3610⟩,⟨Z787,(R Z1656 u95 95),(R u115 Z2639 115),Z4022⟩⟩,⟨⟨Z267,Z1041,(R u120 Z2049 120),(R u57 Z2926 57)⟩,⟨Z494,(R u120 Z1215 120),(R Z2270 u124 124),Z3318⟩,⟨Z680,Z1512,(R Z2430 u103 103),Z3692⟩,⟨Z807,Z1753,(R u120 (R u115 Z2680 115) 120),Z4132⟩⟩,⟨⟨(R u71 Z320 71),Z1076,(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨Z529,(R u57 Z1250 57),(R u101 Z2316 101),Z3384⟩,⟨(R u7 Z719 7),(R Z1550 u126 126),Z2476,Z3813⟩,⟨Z897,Z1822,(R u101 Z2736 101),Z897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
