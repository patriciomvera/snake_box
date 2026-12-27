import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2374476 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125359358771296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1581229) (lf 7181475939) (lf 3473751)) (node (lf 1253523) (lf 125907571875973) (lf 16040943787) (lf 12483354682)) (node (lf 123708011454623) (lf 12396644407632502292496) (lf 8389615707) (lf 109962437656616)) (node (lf 4228259887) (lf 1794139) (lf 3490073) (lf 16107700288))) (node (node (node (lf 188423) (lf 16913399932) (lf 188423) (lf 188423)) (lf 69823350956079) (lf 127558718603460) (lf 3391845)) (node (lf 47830836387863) (lf 57729796874309) (lf 130307497500845) (lf 2031751)) (node (lf 55528088969221) (lf 14430134419) (lf 208915598770268) (lf 13892943916)) (node (lf 35737416622121) (lf 139103322218715) (lf 3375405) (lf 2031811))) (node (node (lf 7379382255801213173892) (lf 140200551866527) (lf 1071984270166769830) (lf 3342703)) (node (lf 88520954929289) (lf 1695949) (lf 9372022478413690945710) (lf 116558433779736)) (node (lf 8486285992611741450374) (lf 12617996332616565440534) (lf 140203706269886) (lf 13893025846)) (node (lf 7084346957107568115856) (lf 105785658228184424664121374) (lf 3375425) (lf 14228774996))) (node (node (lf 927837191354318982) (lf 680003) (lf 136904835899593) (lf 3506557)) (node (lf 12819112095) (lf 15906480325) (lf 811091) (lf 13423050824)) (node (lf 32438613270563) (lf 136904298930391) (lf 3178765) (lf 116560715481146)) (node (lf 12282282134) (lf 1585320401457348688) (lf 3195211) (lf 17047347326)))) (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 2072749) (lf 15772459235) (lf 3244383)) (node (lf 1286297) (lf 8412670172895966150788) (lf 68726792478765) (lf 13422878792)) (node (lf 123708011454609) (lf 123709085524113) (lf 8255266875) (lf 117659019165736)) (node (lf 7449600047) (lf 6376087579) (lf 3277083) (lf 13422362691))) (node (node (node (lf 1237127) (lf 139654889193596) (lf 1237127) (lf 1237127)) (lf 69823216705591) (lf 61029808136231) (lf 3539301)) (node (lf 100615985504407) (lf 12101532530700077023240) (lf 61030076833839) (lf 17046757502)) (node (lf 30239724216359) (lf 186923151433810) (lf 69826438225983) (lf 125355869110316)) (node (lf 11215841098488869093392) (lf 123709890863261) (lf 3359023) (lf 13422420040))) (node (node (lf 112710479126669) (lf 9371810785588751483038) (lf 57731273269289) (lf 3424627)) (node (lf 1270064574955216914) (lf 1925339) (lf 132507192074417) (lf 126454038577176)) (node (lf 10920688686960707141640) (lf 122610110882003) (lf 3219847) (lf 125356540198966)) (node (lf 3959840803) (lf 140202833862871) (lf 3522881) (lf 15034081376))) (node (node (lf 5436088337) (lf 1728707) (lf 132506789159081) (lf 3408255)) (node (lf 12819095703) (lf 663631) (lf 2056419) (lf 14362574934)) (node (lf 837765199746654370) (lf 136904298930389) (lf 3211535) (lf 126456320278586)) (node (lf 11585104751532957909034) (lf 123710025179297) (lf 3342667) (lf 126458065109076)))) (node (node (node (node (lf 1597603) (lf 16644866148) (lf 1597603) (lf 1597603)) (lf 1564735) (lf 1876069) (lf 3375457)) (node (lf 1286277) (lf 98531217785703672605851654) (lf 13429720636300764741676) (lf 14362402902)) (node (lf 11476983971) (lf 1728595) (lf 17114816731) (lf 16107503656)) (node (lf 16040468655) (lf 1810525) (lf 3326247) (lf 14362894422))) (node (node (lf 22541666230281) (lf 106115691372719) (lf 13208364209916567142438) (lf 3457383)) (node (lf 7895918115861830975622) (lf 8560262142083443769540) (lf 13503584176538449985582) (lf 100065759117336)) (node (lf 88859811084653856798556166) (lf 119311307530437) (lf 1720444884026638398) (lf 138550008840236)) (node (lf 132504104607919) (lf 69825498701915) (lf 3424567) (lf 123158724870216))) (node (node (lf 647215) (lf 175926223028272) (lf 136905372803303) (lf 3449251)) (node (lf 2214846487) (lf 6241787981) (lf 1085498367919587536) (lf 139648178307096)) (node (lf 10920940892388331929608) (lf 999917878962176198) (lf 3326211) (lf 138550679928886)) (node (lf 1396149973036711974) (lf 140202699579551) (lf 3342663) (lf 15436734566))) (node (node (lf 14026940553) (lf 55530505183301) (lf 7449976939) (lf 3539327)) (node (lf 35736342749209) (lf 1712335) (lf 16712007896) (lf 1966236)) (node (lf 59926403964965) (lf 136903762026649) (lf 3326223) (lf 139650460008506)) (node (lf 12819325099) (lf 1013431976714764496) (lf 3375445) (lf 139652204838996)))) (node (node (node (node (lf 1122437) (lf 16644882534) (lf 1122437) (lf 1122437)) (lf 69823350956091) (lf 13134568224772871192612) (lf 3490145)) (node (lf 1237015) (lf 8486430125394151096454) (lf 132507057823949) (lf 15435874311)) (node (lf 55528088969251) (lf 6107619411) (lf 1711436586065690716) (lf 100067101294636)) (node (lf 16040452263) (lf 53332555767885) (lf 3506473) (lf 15435874371))) (node (node (lf 92919001391241) (lf 140200686117023) (lf 131407143526567) (lf 3309933)) (node (lf 153933305790472) (lf 745551) (lf 140203907735727) (lf 13087473688)) (node (lf 127005875314855) (lf 990910679573217476) (lf 140203773386943) (lf 12214362166)) (node (lf 106114751733905) (lf 69825498701855) (lf 3359035) (lf 16644636744))) (node (node (lf 1695889) (lf 12953575601) (lf 136904835915945) (lf 3391869)) (node (lf 4228112407) (lf 5167947789) (lf 1085497268139327664) (lf 12483526714)) (node (lf 127554691580040) (lf 999917328870719638) (lf 3482023) (lf 13087752250)) (node (lf 105015642742935) (lf 1843297) (lf 3457353) (lf 2031823))) (node (node (lf 3422740499) (lf 55531042021381) (lf 7449960491) (lf 1278087)) (node (lf 53330676293649) (lf 1712209) (lf 16712007896) (lf 94569274638376)) (node (lf 11879686285) (lf 136903761928345) (lf 3375385) (lf 117660629778496)) (node (lf 1532061) (lf 1013431976446263456) (lf 3539285) (lf 16107880534))))) (node (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 1581213) (lf 6778806307) (lf 3490135)) (node (lf 1286291) (lf 125908377247941) (lf 9224444023324234498218) (lf 12886007872)) (node (lf 123705863938193) (lf 132506252353741) (lf 8389615675) (lf 11274936360)) (node (lf 7449485359) (lf 6376104027) (lf 3522841) (lf 16644571200))) (node (node (node (lf 319495) (lf 17047617662) (lf 319495) (lf 319495)) (lf 69823350956063) (lf 129757741859012) (lf 3424613)) (node (lf 47832447000599) (lf 44535120437257) (lf 9298226494919463764140) (lf 16912449543)) (node (lf 1368103) (lf 8043744303020015894674) (lf 16980599021) (lf 116559775957036)) (node (lf 35737416605737) (lf 123709890977949) (lf 3391789) (lf 16912449603))) (node (node (lf 7379454313395251101828) (lf 140200551833775) (lf 1908841) (lf 3482023)) (node (lf 119307817394327) (lf 1925325) (lf 132507192107241) (lf 117657945423896)) (node (lf 1384489) (lf 1540282755446358038) (lf 1148555359906676926) (lf 116560447045686)) (node (lf 3959873587) (lf 105785658223678075989245982) (lf 3408193) (lf 14362001487))) (node (node (lf 1187857) (lf 811075) (lf 136904835899561) (lf 3539325)) (node (lf 14966595743) (lf 15906611405) (lf 811059) (lf 1278031)) (node (lf 58827831877675) (lf 136903762043081) (lf 3195149) (lf 117660227125306)) (node (lf 104465886920854) (lf 1585320401457348640) (lf 3244363) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 139653010145376) (lf 1335431) (lf 1335431)) (lf 2072733) (lf 15369789603) (lf 3277151)) (node (lf 14295474329) (lf 1630279) (lf 68726792429645) (lf 1695879)) (node (lf 1335331) (lf 132505178546321) (lf 17114833147) (lf 123156577386536)) (node (lf 91277957943850287122169894) (lf 14967087323) (lf 3326235) (lf 13423370312))) (node (node (lf 1368199) (lf 69823216705567) (lf 13208364209916567371846) (lf 3359079)) (node (lf 118209782145171) (lf 12101532530700077006856) (lf 69826438324271) (lf 10470227992)) (node (lf 56628003282983) (lf 186922681647172) (lf 1720444884832075870) (lf 126455380754476)) (node (lf 132503030849709) (lf 9298154428528259072156) (lf 3178801) (lf 13893173320))) (node (node (lf 112711552868493) (lf 1581121) (lf 57731139051561) (lf 3473779)) (node (lf 1319069) (lf 1053962173398220994) (lf 132507057856721) (lf 16107372568)) (node (lf 10920940892388331929636) (lf 119311441748119) (lf 3227907) (lf 126456051843126)) (node (lf 3959840787) (lf 123710025162911) (lf 3547567) (lf 15301640271))) (node (node (lf 5436219409) (lf 1859779) (lf 136904835670185) (lf 3441023)) (node (lf 14966579351) (lf 647239) (lf 2056403) (lf 15033663584)) (node (lf 1053937981860438178) (lf 123709622493337) (lf 3244303) (lf 16107651130)) (node (lf 11585104751532957909018) (lf 123710025113761) (lf 3178833) (lf 16107864148)))) (node (node (node (node (lf 873787397950718084) (lf 138553766936676) (lf 873787397950718084) (lf 873787397950718084)) (lf 35738356244535) (lf 13134568226422340206660) (lf 3408225)) (node (lf 1745053) (lf 98531217821735768159698950) (lf 132507057873125) (lf 15033171975)) (node (lf 15235080355) (lf 5839167571) (lf 17114816699) (lf 16644374568)) (node (lf 11745452199) (lf 53332555817045) (lf 3375401) (lf 15033172035))) (node (node (lf 40133852274697) (lf 106115691372703) (lf 13208364209366475784230) (lf 3506535)) (node (lf 1253401) (lf 8560262142083443769480) (lf 13503584176538181550126) (lf 102264782405656)) (node (lf 88859811120685952352403462) (lf 14564368595) (lf 140204578824415) (lf 139649520484396)) (node (lf 132503030833321) (lf 53332690034719) (lf 3473719) (lf 125357748158536))) (node (node (lf 9961593105864873607174) (lf 175926223028256) (lf 132506789404873) (lf 3187075)) (node (lf 6375612447) (lf 7315529805) (lf 1085498367919587504) (lf 11275567144)) (node (lf 10920940892388331913224) (lf 999917878962176150) (lf 3350935) (lf 139650191573046)) (node (lf 1396149973036711958) (lf 8265145767599913156766) (lf 3375433) (lf 1966159))) (node (node (lf 11879587985) (lf 55531042054213) (lf 7315742819) (lf 10200743943)) (node (lf 53330676293663) (lf 1695943) (lf 2040040) (lf 2031772)) (node (lf 11068532859376786292772) (lf 136904298930377) (lf 3211543) (lf 109964048269376)) (node (lf 1126004372998013082) (lf 8302034753247350751392) (lf 3391829) (lf 123159664394326)))) (node (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 35738356211759) (lf 13134568226422339960868) (lf 3514795)) (node (lf 30238247673875) (lf 8486466157489704943750) (lf 132507057823917) (lf 1966087)) (node (lf 55528357404707) (lf 14430150867) (lf 208915598884972) (lf 102266124582956)) (node (lf 16040583343) (lf 68725987057749) (lf 3522857) (lf 1966147))) (node (node (lf 110512261177481) (lf 105015911309487) (lf 1071984270166999238) (lf 3211631)) (node (lf 1261025489527685128) (lf 876623) (lf 140203773452463) (lf 109961363914776)) (node (lf 127005875298467) (lf 1761367) (lf 140204511707358) (lf 13087719478)) (node (lf 132504104607913) (lf 69825364451415) (lf 3391803) (lf 138551887888456))) (node (node (lf 1433759) (lf 106115624206496) (lf 136905372803301) (lf 3416479)) (node (lf 6375596055) (lf 7315628109) (lf 1007715) (lf 12886179904)) (node (lf 1044931881915957384) (lf 123709622509781) (lf 3514795) (lf 109963645616186)) (node (lf 104465886920854) (lf 53332690051153) (lf 3490121) (lf 16912449615))) (node (node (lf 1237139) (lf 97926681079912863791333380) (lf 7181459499) (lf 12214255623)) (node (lf 10625756950164884619280) (lf 53331750395977) (lf 2056315) (lf 100066832859176)) (node (lf 1062946280693907596) (lf 9150593986187843240136) (lf 3408153) (lf 123158187999296)) (node (lf 2072763) (lf 1013430876934635680) (lf 3359063) (lf 16644751446))))) (node (node (node (node (node (lf 1335429) (lf 16107962464) (lf 1335429) (lf 1335429)) (lf 2072769) (lf 7181492323) (lf 3539287)) (node (lf 1745043) (lf 125908377182341) (lf 1941613) (lf 1597575)) (node (lf 106113677861009) (lf 132505178579089) (lf 8523833451) (lf 13892911144)) (node (lf 7449468971) (lf 6241869851) (lf 3195163) (lf 138551351017536))) (node (node (node (lf 581639) (lf 16913465468) (lf 581639) (lf 581639)) (lf 34638576148527) (lf 129757943210180) (lf 3457381)) (node (lf 84023517438318590189256710) (lf 12101532530700077023300) (lf 1957999) (lf 16912539772)) (node (lf 30239321546787) (lf 1744981) (lf 139105000063196) (lf 117659287601196)) (node (lf 35737416605713) (lf 139103322218709) (lf 3440941) (lf 16913031292))) (node (node (lf 7379454317793297612932) (lf 140200551833759) (lf 57731273498697) (lf 3359091)) (node (lf 119307817394313) (lf 1794255) (lf 132507192107217) (lf 123155503644696)) (node (lf 26940786663461) (lf 1540278906820018198) (lf 3187075) (lf 117659958689846)) (node (lf 3691405347) (lf 123710025195735) (lf 3440961) (lf 14362992726))) (node (node (lf 5435957257) (lf 1614019) (lf 136905372803273) (lf 3359103)) (node (lf 10671579287) (lf 15906480269) (lf 679987) (lf 1695900)) (node (lf 10994736874783114616866) (lf 119311441666201) (lf 3244301) (lf 123157785346106)) (node (lf 104465886920854) (lf 1585320401457250336) (lf 3260747) (lf 123159530176596)))) (node (node (node (node (lf 1335443) (lf 126459138850916) (lf 1335443) (lf 1335443)) (lf 16979959965) (lf 15772475619) (lf 3318163)) (node (lf 1253509) (lf 56630687899719) (lf 68726792429613) (lf 14228185172)) (node (lf 2617548835) (lf 132506252353681) (lf 16980598971) (lf 125355600674856)) (node (lf 11879702695) (lf 16846151899) (lf 3178785) (lf 14228676692))) (node (node (lf 1630343) (lf 106115691405495) (lf 13208364209916567371814) (lf 3408231)) (node (lf 118209782210711) (lf 119311039013063) (lf 69826438291503) (lf 92369177608216)) (node (lf 56628540153895) (lf 1531274456545771588) (lf 1720444884832075838) (lf 16107536428)) (node (lf 106114751783081) (lf 1826911) (lf 3359031) (lf 116561655005256))) (node (node (lf 647185) (lf 35738356162593) (lf 132506789404901) (lf 3539315)) (node (lf 1286285) (lf 1679437) (lf 132507057856689) (lf 16644243480)) (node (lf 89464347790445215167578120) (lf 122610110881991) (lf 3252619) (lf 16107618358)) (node (lf 1499191) (lf 140202833862815) (lf 3227973) (lf 15302516836))) (node (node (lf 10805715081) (lf 1613893) (lf 8855486620552901755048) (lf 3473791)) (node (lf 14966841503) (lf 778319) (lf 1859795) (lf 15302099044)) (node (lf 1417261) (lf 136903762026697) (lf 3260687) (lf 16644522042)) (node (lf 11585104751532957843482) (lf 123709890961569) (lf 3211601) (lf 16644735060)))) (node (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (lf 35738356244527) (lf 13134568226422340206628) (lf 3440993)) (node (lf 1745029) (lf 127008023060679) (lf 132507057873069) (lf 15033491552)) (node (lf 124256223805603) (lf 6107603027) (lf 16846119099) (lf 138549740404776)) (node (lf 12819226795) (lf 68725987057755) (lf 3408169) (lf 15033983072))) (node (node (lf 40134926016521) (lf 140200686117047) (lf 131407277777095) (lf 3539303)) (node (lf 18143619768329) (lf 647245) (lf 140203907735787) (lf 105563317338136)) (node (lf 100616656707747) (lf 14832836821) (lf 140204578824383) (lf 102266795671606)) (node (lf 132504104607917) (lf 69825498701911) (lf 3506487) (lf 126457259802696))) (node (node (lf 1302673) (lf 1441187619047604256) (lf 132506789404841) (lf 3219847)) (node (lf 2080595991) (lf 6241755205) (lf 1085498367919390896) (lf 11544002604)) (node (lf 96768366002312) (lf 972895731106496662) (lf 3416479) (lf 105565599039546)) (node (lf 1396146124410372118) (lf 9371954918371161129118) (lf 3408201) (lf 1966287))) (node (node (lf 7674638256168252833928) (lf 46734143692805) (lf 7315742763) (lf 10201653272)) (node (lf 35736342700049) (lf 1827023) (lf 2040024) (lf 16912711804)) (node (lf 11068532859376786292748) (lf 123709622395033) (lf 3227927) (lf 13893107776)) (node (lf 1581243) (lf 1013431976714764448) (lf 3424597) (lf 125358687682646)))) (node (node (node (node (lf 1613957) (lf 139653412798566) (lf 1613957) (lf 1613957)) (lf 35738356211743) (lf 1062977070778040516) (lf 3539297)) (node (lf 47830433718291) (lf 1646665) (lf 132507057627309) (lf 1966215)) (node (lf 24741763391493) (lf 14698586323) (lf 208915598884956) (lf 105564659515436)) (node (lf 1450033) (lf 68725987057741) (lf 3195179) (lf 1966275))) (node (node (lf 110512261243017) (lf 140200551866551) (lf 1071984270166999206) (lf 3285391)) (node (lf 153933775577096) (lf 876635) (lf 8855513644349823500462) (lf 10201194520)) (node (lf 127005875364007) (lf 52232641372183) (lf 140204511707326) (lf 109963377180726)) (node (lf 132503030800529) (lf 69825364418591) (lf 3440955) (lf 139651399532616))) (node (node (lf 1695903) (lf 565315) (lf 132506789388489) (lf 3441021)) (node (lf 6375858207) (lf 14832771277) (lf 1007699) (lf 1278019)) (node (lf 127555161366664) (lf 136903762043093) (lf 3547567) (lf 12482895930)) (node (lf 12752183462) (lf 53332690051105) (lf 3539273) (lf 16913129596))) (node (node (lf 10403111059) (lf 125907840344261) (lf 109412288176133265261609002) (lf 12214919222)) (node (lf 123705863954589) (lf 53331750363153) (lf 8523849851) (lf 102265856147496)) (node (lf 1433647) (lf 8265118743802991411352) (lf 3424537) (lf 125357211287616)) (node (lf 12550774941) (lf 1859683) (lf 3408215) (lf 138552827412566))))) (node (node (node (node (node (lf 1597573) (lf 16644833376) (lf 1597573) (lf 1597573)) (lf 1417373) (lf 15504023779) (lf 3211615)) (node (lf 10537345157) (lf 7822338331541218279556) (lf 68726792478821) (lf 13422362631)) (node (lf 123708011454617) (lf 132506252353737) (lf 8523833403) (lf 116559507521576)) (node (lf 7449468967) (lf 6376087635) (lf 3244315) (lf 139650862661696))) (node (node (node (lf 1122439) (lf 17047683198) (lf 1122439) (lf 1122439)) (lf 34638576148511) (lf 1892455) (lf 3506533)) (node (lf 84023517546408279781031942) (lf 12101532526851584983048) (lf 69826438324327) (lf 17046683655)) (node (lf 56627600613411) (lf 1531274456545771588) (lf 2089087) (lf 123156845821996)) (node (lf 35737416572945) (lf 139103322218701) (lf 3522861) (lf 17046683715))) (node (node (lf 1207006482650996740) (lf 7084410014100092207262) (lf 57731273498665) (lf 3391859)) (node (lf 972865490711134344) (lf 1925327) (lf 132507192074449) (lf 125354526933016)) (node (lf 22542605918217) (lf 1540282755446259734) (lf 3195139) (lf 123157516910646)) (node (lf 3691405331) (lf 140202833862875) (lf 3506497) (lf 15033172047))) (node (node (lf 3288604689) (lf 1630403) (lf 136905372803241) (lf 3383707)) (node (lf 12819095707) (lf 8707854109071898083468) (lf 1666398938913718322) (lf 14228357204)) (node (lf 10994736881380318601250) (lf 136903762043033) (lf 3162383) (lf 125356808634426)) (node (lf 1531963) (lf 1585320401323032608) (lf 3293515) (lf 125358553464916)))) (node (node (node (node (lf 1597587) (lf 16107995236) (lf 1597587) (lf 1597587)) (lf 1135012671697289372) (lf 15504007331) (lf 3342687)) (node (lf 1745049) (lf 98530627489893313900199942) (lf 68726792233005) (lf 14362001415)) (node (lf 2886000675) (lf 8265082710607389065360) (lf 17114816747) (lf 126455112319016)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3227943) (lf 14362001475))) (node (node (lf 22541666164741) (lf 140200686117051) (lf 13208337187768711561254) (lf 3424615)) (node (lf 6715326495144419672198) (lf 128107132035271) (lf 13503516619794991923246) (lf 94568200896536)) (node (lf 88858040197222780681601030) (lf 186923151433796) (lf 1720444884831944766) (lf 16644407340)) (node (lf 132503030849705) (lf 53332690034775) (lf 3408183) (lf 117661166649416))) (node (node (lf 647199) (lf 1441187619047604256) (lf 136904835916005) (lf 3252619)) (node (lf 2214846491) (lf 5436448837) (lf 132506789224625) (lf 138548666662936)) (node (lf 10920940888539839889416) (lf 122610110881943) (lf 3285391) (lf 16644489270)) (node (lf 34638307581975) (lf 140202699612375) (lf 3227975) (lf 15435874383))) (node (node (lf 11879456905) (lf 46734412161093) (lf 1925227) (lf 3506559)) (node (lf 1318945) (lf 909391) (lf 16779067602) (lf 15436316774)) (node (lf 59926672416811) (lf 119311307448473) (lf 3293455) (lf 138550948364346)) (node (lf 94905178124557991190806554) (lf 123709622460577) (lf 3342673) (lf 138552693194836)))) (node (node (node (node (lf 2483134469) (lf 16108011622) (lf 2483134469) (lf 2483134469)) (lf 35738356244511) (lf 13134550210374361710628) (lf 3473761)) (node (lf 954848893111255172) (lf 7896134315035445444742) (lf 139104396091621) (lf 15301640199)) (node (lf 24741763391523) (lf 5704933395) (lf 2072701) (lf 139649252048936)) (node (lf 12819226791) (lf 68725718605909) (lf 3424553) (lf 15301640259))) (node (node (lf 40134926082057) (lf 140200686117039) (lf 131407277777063) (lf 3359083)) (node (lf 153933775577110) (lf 745549) (lf 140203907735783) (lf 10201096216)) (node (lf 100617059377319) (lf 14564368581) (lf 140204578693311) (lf 105565330604086)) (node (lf 132503030833297) (lf 53332690001951) (lf 3522871) (lf 16107765832))) (node (node (lf 1433745) (lf 175926222913568) (lf 136904835915977) (lf 3375485)) (node (lf 6375596059) (lf 7315497029) (lf 1085498367650955440) (lf 12215091254)) (node (lf 127555161366694) (lf 999917878962077846) (lf 3449251) (lf 12482797626)) (node (lf 1396149973036613654) (lf 9371950412022486253726) (lf 3424585) (lf 2031695))) (node (node (lf 1812127763) (lf 55530236715013) (lf 7449960547) (lf 1277959)) (node (lf 53330676293657) (lf 1958095) (lf 16712007896) (lf 17046929534)) (node (lf 11068532859376786243596) (lf 136904298930329) (lf 3277079) (lf 116561118134336)) (node (lf 1532077) (lf 1013431976714698912) (lf 3473749) (lf 126458199326806)))) (node (node (node (node (lf 73735) (lf 2031856) (lf 73735) (lf 73735)) (lf 69823350956087) (lf 129757943210210) (lf 3375461)) (node (lf 30238650343447) (lf 44535120453701) (lf 139104127590573) (lf 2031623)) (node (lf 55528357437477) (lf 14698602707) (lf 1711436586065690716) (lf 109962706092076)) (node (lf 35737416622125) (lf 68725718556749) (lf 3309867) (lf 2031683))) (node (node (lf 6198790635083801870468) (lf 140200551866543) (lf 1044962122311188646) (lf 3309935)) (node (lf 14563877015) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 13892780056)) (node (lf 6715398561535624495238) (lf 1540282755446358086) (lf 140204511576254) (lf 12214460470)) (node (lf 132504104607889) (lf 105784551419033653416149022) (lf 3350935) (lf 14227767375))) (node (node (lf 1695919) (lf 581699) (lf 132506789388457) (lf 3473789)) (node (lf 10805829783) (lf 15906513101) (lf 1007667) (lf 1597596)) (node (lf 32438747504683) (lf 123709622509769) (lf 3383707) (lf 13893058618)) (node (lf 12752183446) (lf 53332689952801) (lf 3162443) (lf 17046683727))) (node (node (lf 10537345171) (lf 112713432342661) (lf 16040960235) (lf 12482723847)) (node (lf 106113677910169) (lf 12396576851988690042896) (lf 8389615723) (lf 105564391079976)) (node (lf 3288719399) (lf 9150562459341049888920) (lf 3473689) (lf 126456722931776)) (node (lf 16980074653) (lf 6913040483) (lf 3424599) (lf 139652339056726))))))
set_option maxRecDepth 524288 in
private def p2374476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c3ac8830928f02641d68352875f0c641d7833e928b13f429745cd8c9e17324a1c0990689250625b843a927f0a9419f893d8bf6174a2ffc3e30aaf155c2ff493b88ce13e22f4c5e9057d210648d884104a524e605d88e304ad24de1ff844711be23ec20a493585fa0aa2463c933118e1472499c39b065124c610981c3049e24be420891a925b1194495c37309f124a626e8328924f027c04d88388be717cc153865b0ba9249609181e091ef09cc47b4923918e0ca2490c36109e9247e093842e923b04d443b491b8146074a448c28d085d189628c8583912218922bec6510af915762ae85828ad315a402949198fe2245e04986f6922b115c278491380a617ac3298566922304e40ee490f9076054a2cbc6510b2d2436226841e9217070c109812d11c221fc0a8490984aa20ee41d8596920f20ec2eb4905882e222c19549038a1623e2480c0ab03c1178e2f182be91ff022437b48fd817a15c62b885f291f718842ca48f984161bda47bc3ff082523d607b80b691e7105c270832a91e309cc44348ef84e60cba476c36709e923ae1b9846188c213c2474c0370179239e1bb84f4818303040aa48e588d213622f2c13503b9160608e81528a9f0afc2a785e48a4b186c2c043a189d210241d0852491c720ec2be48e1825a0742453c8a70a35237e223812d029523760968449029d236e22d84f28bf7199c2fd48d9820a06e412d43c5878a0c7c1a848d78152018246ac08f0dcd234e10f82508bbf20fc32b41af835e01820dfc4e90a7906c60df81b100c115162a285df057d234627e851a919f11c423b8412919b0c4c1a14065854e019415248cb87fe10b2464c50703d1064626f852e82b706640c8815a918f19742fac6510be9231611481d29187137c28e48c181121b4a196c315072e0cb245fc2030d5522f636088bb81261aaa45cc40b083d22de2f082be916b08fc120806091670f2429f48b189d60d4a457c3b50a5d22b611e81de915711ac45048a988ca13c2453c52f10d6195a452c23704720182451c13700c122861bc84f8913f101c20e449f893e107a44ec24503bd226e28585249133144c0f94897852a0d5244ac4fd091a146a449c4dd0a392246321865e911f04d40f0488d846a14f2445c6250c8617da0c7c137111503860c780e100c1222e11881da911306b403046218cb618822abc5570c29221e189832a8b0b19542c245a38cb6168a2cec6550b391e363c680128c47194431148858eb21a04009436586f20d943fd4883889e13c2421c21310852206435861090ff20fc2c9487d86ba13d22d6c5ad0cce15e243dc053057e15a443cc6550bc121de0ee81e101d202c2198c4ed0662108243ac45b09e121ce22784f290e3214412b486f8b8e186630d861890db080c370465987c6196432d8612909b0c6c1aa4665909a1992317c6510c5d16de2ae85b690d7199c33248698c5e194433548678a1a13ba315c62b085916c633586510b61103609c81dd087e1104206819b097d219633588638ca217fa18ec31d09dd215607b8254909b199c2e0464586360d422b8c65b0af5157e273851d0c8a199c32b45498a92110c27987b88ab3191427345498a921ee22aac5d10aa7014c2a985708a93152439e88470f7614ec25b87b50d121eac3c58299096a12e4252853f042215543b9822f0eb6070c41e84f30e02116c09687b307fe10b431885590b6607422aac2110d121eac42686bb107a1c0409688630abe17c442a845b0f660ffc21686310ab216cc0e881d709ca070c04c80a30eb61ebc120835706ba155242ac211109a1aec41e870110c6157c32b85f10b8204b427888550b661564318842d07fa13841ff87b310be1ec41b484210f5a09b41954855842213c434487ab0f1607440eb84df03860264051875b0f5e09041ac835d06c2018418f87ad0f62215416580f7060a146412a8485033a1362431c5ad0c5620b2426c84d09e5214e24d841e909b084434487ab08b6119c3d9870107fe04b4216862b0c62157c2ac85f10b66074427281c30eb60904427855580c21eb442a83288a93211c3dd853b096e1ed434487ab096a12e4252853f042208d411e82450ee61d6c03085030f72152442987b10a3a19642aa85c310be2132430c3670f5d217e07b825290a71a243d588530f561e2c42f82cb07461b8242fc3a90dc1217641e870090b303dc42c485b90a2094a42cc25310af1474428c5c30ab7196c32c454990a221543d680630a06094c2e085c30b8e157c2aa855b0c56196430c87a90f121a1c279883d09ea116c380836906ba1ecc3d887af07fe0e541ce851b085a121c09582bf0bbe17842a285490bd615a417f8053076e0f9242ac3910d121eac1cd87b110a71b8407e884a90a30e44077884b0f6203dc1cd86bb0f5a213e1b884f4909b1aec04486e090970c341fb484981261b82423c20b0dc12116333862a9087068c096824f03a221062e0883f8cce16b241ec46709e520ee32885c49073000402985470caa15a22a6c0010a9715342a548378c8618922e4c55d0b9120d604c81d2874f196c2f943a187420e9c165483380aa015c12345ab80020afc2a5864f0bc50eae16483aa8aa300042a985508353014c0d485670ca616aa418c50f0a220b2a07ec10301fa0182417c75b0ece1d841398326905b04b421684e303a120ae1a184e503a5) (ReplayFast.packedGroup 6 0xaac12b8253062e046409082fd0342085c41c49ad88ca13ca332c9890cca094a4d5c037130924561b9891493530e9c3108966934f080c37a499193221e724d2c2f907c9268e18a8393065108ae115852e929309f44a449a18f161bca4c8c991133f082c373454582ee05cc02381630a8a15824cec1230132079234ac0070d29266e010801f01710f561ea835493330884111856a932308344c88666932b0a9c20b86210ba9264634e897d09ea13cc4c88209041626641b989950de2114422d84430daa1b8437686ef006e09cc1ff811f131a18a420b499986fa265e23286f0932313d4279836106c60824105897f132226560d186d493270e9c47749918886095c2e2857d0b2e26144c7c0370dc126362cd855d1309262e07b82569313141c10c88ae930f047c20a498582a2048c0f080990171260e0ee81e101d2260603d80b092ff03dc375497d84161b5a4bdc7410022001c007863692f3082c378497784161b621eac0ad07aa0d424bac197028125ce203844f083d25c60068005012d0f5e21d843f03320f5a4b7c52b10ca0cfa1ccc393073217a2462c3ad05f20fda34ec20b0d55083610688c50d3925b62b585cf052125ae096896987fe10ba4b3c44b04e623ca34ec78504061a723c6c0070f191cee003873a92a30ec41dc887a918b08344624937805e053a493c3170651199e1058666918b082c34e420d841a22de412879d84161bca3c5c0910106190a106c20d0ede1e2c39886cf0426070c3ca85c1107e246c3fe85c50afa22dc1b183610f761e7440448b78426070c3ca85c1107e238440d84f108a2208222bc45711330d8c278478b840e1bd2342c5d90afd0836342820d0f15210e041864c8b73112c2dc478b8f161a123d2c8e90dc11a1610586848f431144279479d81ee23a23cac1a304a11a160e686848f230d8c370478d8022003c442478b84121bd234ac011001e1832342c6d30daa1b5c34a86ab0d0a1a7236fc1290dbd199e10286da844b089433346858de6068c342837306c61b6437586e901ee24c2342c1a30db2070c10982510b8220fc48d86e906c21bac07b86848d2b1a5434e473b8022003c32146df824a178235cc11f126d1a7636d82050de91a5636b86d50db21bcc36981a30386084c12885c1107e238437786790de11a4622784070d1b108420f804385c2010a342c68504261c6c3ad81a30d1700dc12b868991c602f2342c2530b82171441f857d016e02f4017803700621e243d4875b0cce070c2f0812503a119e622884f08ceb047c0a94667838604a40e8465b861a0fea32ac40909dd194e11e88988ca30ed44a2464f8386210a009c69d0025192e34a864a8c931a9432446478cea191a321c6a10c8518de33e86368c9b1a343c6461b8d22186a306c6790c1916fe34485be85971a2c165426785e6099a14bc2f3052d0a66179829885270bac149429185d60a42147c2eb051d0a4e12f82928523097c148428f84be0a3a165c6850595004600882ca800f001c165400f801e0b2a009c79d0025192e3ca80128c931e9400946478d72004a321c7a1002518de39d80128c371e44009460d8dbe004a2dfc78b002509a6134801284cb0994009426b84d6004a2c8c5bf0b21162e2df858a857f183415f40538c1a014a2c7c64f0b1d15d632785748b9f193c2e745cb8caa22da000c6550001158e32a85628acf194c2b3459b8b96166a2d3c5cb0b4d16a632885a88baf19442eb456f8cb615ba2ddc65b0b75180e30d86028bb7186c2ed46318c8618c22ecc6430bb111f6333847c8317199c0c544e78c96139a2f3c64d09cd16a632484e68adf191c273447d8c6e11f215fc5e7057d062e2d4818a80a715bc02945678ace014a2b5c56b00a508ce4a882328bc30084493454385de17821d0c26b074112fe0e188c489670bbc2594133804604ca097c023025d04c6011813089630bbc25842ff85d20bfa13dc25d04f512be17784ae87870bb41e143bf85da0efa1e0c2ed07810a4e012829285230094148428f804a0a3a180c2e90601029e01080a6814b00840524287847a150a021c265050d009e0138042807f009c01f4041804e0102187c2f1061d02c601480b0815f00a405741418056050225ec2f7097904fe015813e87ab0bd41ea432384d20c8a1ebc2f7097d0f4e17a83d685370bd41e9426784ce0a6a14bc267052d130617b84c08533099c14c4045804e01124b2c23504b5258e1e483f490f30c4c05183428adb15b402945438a26150a2a3c3bf057e21e430340018a8e00022dcc273054d038633385b880e701cc070496189d210f22c3c0ab03bd1566183835f07e106de3338558835706dc0d580608a970324000854b0b0d178615f84af0bc2195431d495f815a077a491c9230a392576014802b03b50b7616e82e309a9256e1de83bb10f516362c68052853f0f8414f833e8b1b159c329858c8c7b13f428e456d8c7a15b20dfc4b7037e25024aac7650ee20ed43b1423392aa08ca144c2650511256622984b709ad18ae333862a91630f241af88b10a7d255e18983289147077c0ee80a9114508ce26b84d905c611fc1654231846608c4030495584ca099c158488983722222122c243048a01824a9c03900e90eae16183aa92a30bdc17884d6929f147426e8326929b0c4c1a2494b891a203a4a4c45d083920c620389408eb3)) (q (ReplayFast.packedGroup 6 0xe6c47785f7106e27ea1eec3ff0eb60a341ee842f0c5a18844fd41538ed613d44178761109e0da4359815313f10f7609183dd01320782417c9770ede1dac46d876709e611443b483ff08ca1d6c41e86fd09ea110c1398a810d660d9c1bb87630eca0c4c146839b105e051c5148a6f0be20cfc27d8845145b0eb45164a818ed6236c3b384f308ca1d6c13984f5150217e453c4a818ed620f437e84f308ca1d6c01b8443131a068c4fc4a7f8afe1da253ec36d1151227611a81b109921504075889c94f7118c2794a7992ee1dbc443832f0ec60e6c1b0876494ef0884111887a8cb3196428e4a7590d62512471c25311c602ea539c36308d529c62ad88d0886321a421848c786260e6c4634a6f8ec60c4c3b2839b0ee2255427e851d0cae197433085fb0bea186414f832694db1da4228876a8aaf155c19f482f909e13cc22d882e94cb236c3b3884f14c90f7e537894487bb1db401b8449051a25dc3b783df0552174c2ee85d50bf615742ad8345068e02ec26e83dd0a390f7e095857f0eaa00dc224828d0ed6236c3b383ff14e202ec1ef834714da17f2538c12b0afe1d543b588db0ece0ffc224857b14db1884536457f806e1124146867f0eae1d7407b80bb0af215ec2bf85fb108a156c2ec83af068a0d1c15484dd09c20edc1ed82fb05fa10ac43d897708e214643b74a6f90ca0d1a42dc8d1043e216a536c97713f61dba535c27301261d8251cca39068d29a61aa835101d601ec057486f90de0f92133c26706c60a62533c5670ac2011a532c2730ec1298e189833e94c30a942158a5f908a174a52ec0f904ad296e18d833894b302641ab4a57923613941a141538eca21f43b180f709ea20f4279836d0dfa110c22d875b006e068c3b3811f02a52956270841894a70ffc422842a94a3119444c4a4f88ca22820a3c44507fe051a526c45909e5292e1d38956828f17f430086210bb218c420b82a7028e10ba524c42b0c6618bc301866b067e13742954a47874e17f2522c313064a20ba521c36909e929061468762947f142c2774a3d8ec228ee04986d894630a345184a398c0618ca4bac97503bd054e0a985990b2e14942e280bb049e0264051821103be1cd230bc5d90c2d28b6516853a907720ec0a8490f921e095a51bc21d01e6094a235c46b09ed19161ae86449117065c0cc853c832709cc22588ef1116106a0b5c19302d506f648d8a1710f105ae088816a835f06f40d74a3589e211442328298918b0c4c146895705520cfc1c888c48aab10b4215812b0aaa0a3a2d9c6310b65235e26f852c827b08c40ee81df027a235a050c0a1013a20e2519c1c5038e0002518c4491462138c27088e1142e0cfa518c12d085e18d431985b70c062384272833e90e321c42904a0994121d52517c0a30ae1197e41b865f0a4127ee4c389fa927b24f4154441d88920a3415382a904da0be420e84d107fa28b6252842a9457261c24688370cbe146a295c3b50a5528a61cd851d0cba289e2fa88ee930f12344c34a25887e10ec0cc813e94470d842784571865615c405c4a19896e28641a685409443104c270832690a7102c4294a1f860e0dcc1fd407783d601dc50ec1e903d611d4064858b0bd1286e18a8397141e147250cc44f0085258e1b08962942f180c2da4043880e10fc21d84bb027e00144b98043084118de36b80910c6d225e0558321112d28562ec85f69427175c32e485987362162508c3a7110d283e32e85f5064d27b63e389ec941b101c4294a0b81ee0e6c1f38327059e0bfa504c2030db1281e1d6894481a3034406d83e2819f085c06782529087024442144038392100c2b74a0583960c5c2b740cf819e07aa501c1830a85089e0e1809f044d2806270842e93ff178c201854c93fb19dc36e887a93f7080438d49f98e36081c36c49f78346262a4fac1a1044209422cec59d0ad127ce01b827a91e718841d38279024223ca4f8c2030dcd18e63918491840e1b9a15fc491057e18e24f7c4ab0a5927b6349879310f527ae0d380f504ad27a639982070ded279e37882070e59279637582070e4d278e10182010da9278606a81ea93bf1bac04180910c95277638e82070db5276e17482ed07c126d6130825d064d266e4cd89b510f527663e587970d2e21ea4ebc2050e29274e4e989d58a9a1606017858093a7045c092814a93a3074436f81d2939f03d42b549cd85aa17a2324c0910c9104360a9810d02a126764ce8150939705cc0ba811d008d089e11381d2939308d40ee400f846a077a003c7dd0022001c0078648938f0c0c1fb48858106024444249c5806203d405e4015829600540a849c38106024432349c184321e524dfc39307c5007e010801f017526f616882cf065d09ae104820b0da909a6134826b09dd26ee17482ed07c926e62e582d586520b5419549b780ee029c2b98585019126d6130825d065526ce078821704a526c60d380f504a902de07880db016d26be18a83830651264617782ed0a5508ae28383b90455083610686a30e29259e252843c8b5b16b447a46a384161b4a106c20d13221d443f786cf0ede209441089a70f0a26b43dd803709e613d4221845b08a2204c40d827307fe1a8c40483610ffa0a3415385d30bba1754422898d0c4210bc0a284168d471f6c3d186a301ee09cc01b80bd0af615fc29283a70c4217642e3832b12ce) (ReplayFast.packedGroup 6 0xd1427284e103aa16cc21740af8c0a18042db863103aa138c217406d88a206fa021c3c906a20d5c2758321015e03a429f4031947a19fc3ae81530e6a01b410e821b0062154c2e8875712ee1dbc1ee814f00861d6c495876501ee15a413382ad07360edc05181d5025a0a444a68a4712ad10e64d183c280630f7401889770ede054c0a780430eb61cd44958765073603dc27883630ec6028c05d8a4b0af50ab61ee8153029e010c3ad873500da24ac3b280f7043a086c4bb876f0cfe1d742da8525055a00c405d80a3076f22643b142ad8aa617bc07b839b0b6a18641f385af0ab60e9c50582ff09ba0b4c28c406d80861d6c0a783dd12ee1dbc51d876100da1dc427e892b1141099e2728a33005e23f4499406d8ed628ec3b0868100da0a2c021875b029e0f740a9873512561d94278836304ce0ab43b18959014606744a688550b921812119c0f7046501b60368763029e010c44c875a84670e6c1f1406d80861d6c0a783dd02a61cd44bb876f0cfe1d7403685af0b6a20fc1d386030c3217044d8892b0eca21540d0876b14fa1d84189887914160edc489406d80da1dc40a9873507ba028c0a781d7024604b43b48441096e1daa036c3dd00861d6c0a78143016610e43b5803f86e60c1c15882b3003600fc036806f143e0fe41c58232887325dc3b784fd0a4e054c39a83dd01460cec3b28955115e19c433785b70c06295a0a2c0f7115e02ec2ae8670808725dc3b7814f008606843b586df0ec60a743408297106222043b884fd02a61cd41ee80a309e215fc3b48145087610fc2528123039d05160a983dd029e1cd414e80430ed61b7c0d087630d020a5c41884f10afe1da430e8767089625dc3b788810ee213f405183fd08721104252852d0ce219a42db862103ae051436c8a6b082d10e60ce81230872075c26985af090a29c2440c14302a613c42bf8769037f12dc0df89410882103c0cb813e8aff0f740a98735014604b42bf81d70eca16d41b48603134a1d82418c3dd02a61cd4051876b006e084410f824d0ee202ec2bc81bf107e17ec3b4812d051a075427283448dbf28ec36f47598a5e22041f1471b86360d7453446df8086068c38d876b029e0f74511876501ee1b643ac86df10a622123acc0370af602f236fc9770ede1d841cd89930ecd1a2624381190b55010e1ee8037053a053c0a180430892112c3b587690ece1874511876501ee1b7c34481530e6a084410f8771143213c236fc14f053a010c3b584490ed2112c3b38a410c3b101c1ee81530e6a25dc3b786810ec60a5c0518831087e10ec3b88123094a13f410f81cf8a5a16c40eb4043853a053c1ee81530e6a1a043b586df0422086c10f877109e2010c1ae83690ec60a5c3b280a3037e29fa021c14302a61cd436f821f0ee2053c1ee876b09e2084401b829d12ee1dbc3408761039e1774302861d0eb21d9c0218769053204b40a885990a4a26943b18a230eca03dc1cd80bb07c602641d6835909d614fa4d2c0a3051a2532021c04314320a5a3acc1530e6a087c3b8814f07ba084401b875904e61da4153828b037d1b7e3b583dd006e0a740a781530e6a25dc3b786810dbe1d8c14b80a310fe048c09687690882129425b877109fa14b450a86708dbf0f7401b814f02a61cd44bb876f0eae1d74520876114461d9407b839b10aa170c2e285c7074e15f42cb85d70c32269405d815107ce0bf436f4a41829e0d7427846898d12215250ac55d017121fe0a8887f03ad26961ee827501720a9c1958a79110e0264145831106aa1d8a0a7c14f14d9073e2ae859b02a2073c05c4495872e21ea0a7c44307ba054c39a867f0eae1d74096876b08ca116c3ad8767006e1d6424a85c90b6e166c4d881d103ae053c0a881c5038e027c09081a110711256221876b08ca1d6c22d87670eb20ffc1ee8037084e1a0414c81530e6a04b44bb876f0eae1d742ee861d0c5218d43388987085a10bc38d84a5051a1d8c24a8771128a12b41d686450ec209cc47b841705561214090811905f226940a8819d09a926962c98597107e17140eb89b10bc112561ee89770ede125429d864509d613ec3b0835106c2228642c8764892b1d7c1e788a1092a12743c6475987fe0f7401b81530e6a04b44bb876f0ebe19fc3ab875d0422087c3b886b30c3a18a431a8987085a10bc38d84a50a7a15043ac849d148222861d6875f0d020f241e88765035603dc4d284d48d67087410d85b70b36053c0a881210232069c2f08569146607521eec3dd0eb61acc232876a8d671acc1ee88a10eb50f761ee8a150df920be28083af105e147250ac83d0ed5118e23184f693f7119c3b549f988b213da49fc62d074e0c9a1eec6b307ba23b43b143dd87ba1da43d0876a91df069c52e475584e624fa1eec4f506ee1d941b8876112ee1dbc224829d02a61cd4096828d07360f743aa8766905f156c2fe45578aae0f823aac8db0ed50f7620883ff148a10bc31885f682a713cc27a876b107a119446d84510dfa1d6c3b3876902a61d541ee86b3109e0d9c1bb8a650ec21d8c189828d028e253419f8099001e25521eec4f30ed611443b488db0ece11943ad883d0dfa13d4221803707ba1d9449083690ec61d841468273054e285453c43dd82a61d543b588db0ece13cc228876907fe11943ad883d0dfa110c27a89770ede0f743b1835d0ec2))) (q (q (ReplayFast.packedGroup 6 0x16409e41af80b206ba008c059002108c602c823080e70164039424580b20912206c05911690e8602c88a48697016445141ab80b206aa0d8c05903610bde02c83a085eb0164206406180b2018207ec05901f90bce00e833885e3116c51142d191f6105a160c82510120d843fe4287851a0cfa124c0910a49054e0a981d4845b0b4443d41b58126083a0a6c0830a4901760fa868480b31f543ec82f705e2092402c877509a2119c38284d30f9a13540da8721023e11443e883ff08ca1eac0ce844305e60bd416086bf006e01743e286450f8209cc20b861f0c52189c435859b0bb605341538123025a10a43a08517045a1f840ee875f0422141c296405d85821afc3ea80590eea0bc412482f70fb213540da872109a211943d584510fa2119c382844309a61f3450f80af0e820ffc1438a2a80b31f6412487d505e20bdc02c846709a10166125805d00b21f7202fc27306260ed41468147067d017635c87410e0a1f6412487d505e20bdc268845108ca1f443d5805d0f92239c49086bf015e1f1202ec7d90e821f5417b82f10492134423287ab08a21f4412584d30f9a13d402e87e109fa017c51487c080bf0bcc17a864506961f1202ec05f00ba0bd417b85410dca144c123434781320d1a35cc7d904921f5417882f70d72114426846b989a61f3438287d1088e0ffc1438a2b0eda1c8202cc2490faa017c02c82f105ee135410481c089a71f543ec82f705e2092422d84d0858f04b40eb42c58386134a160c2c5058e0b0450a424984921f62291c48511a1145e17a82f7146909263ea824911b61f321a5c37106da1afc05787aa8493145c0a184850faa0b1402f805d058e0b04208876d094628f42288a210d7213d40fd82050a4609240ef81dd0282003408984ef06960ccc19146b988a21f4439086b9034608143ba46b98e821ae43904a3d88220b1c16084a30286017c02c82f105ee135c10281c09477189447b45178a2e1db616282c70582081c2924287858a0b1c17a82c105ee140c27e876d050e1f8251ac2350a81145e38287d90a2e287e50f87dc8a2f0b1c160851714f6128a510c50b0dc9287e16082c5058e082c2924a1b91a621444684a19838e026c0ea4a15811214921f8c39107e128361b98361052d282e1cd8870941309444288894940319a429649ff81460efa1efc70b0e021c2438a86fb0e1e1ab41da828d01460f7a4fec711101e111c40b4935901e112c3db4035806a24d2269c22903a10ab613982cf091a0ab42ca42df89ae0b7c26949fb85320d624e1c0530c7d259e24682731255255e249841e915f205410f87488ecf217c53a85c08b1b13f427888d10a3a122c1ca887a832b255c0ee8115032a09220c0c441087613a4207888d030204fa07dc58d01f51ace0a788128ceb07e437a462f87fe04b4223842f0c6a18bc2db866b0a57064447042cf889619d214fc12d006e1acc09680370b6e166c47081d711ba05440e28121034e06842f041898bf20caa081c12312cd036602b810280d30e6c27e851d0cae21ac29585fb06260ed432e85f5064e198430c829f115e062446680d905de00841f183e100d20b3c2b38766820700b408146df8dca1b7a06ec9bb01b9228622288a082a7008c0a940a1804202824adc2ed12b52546176895093631b8c4fe420d828608320f7c1c903dd2476005891c807f119401f49a3805a28d24a4c501143523de22288f6921b101c486490589322522421c09310851e3604489c28edb1d7c3c6473b8fb21cea14cc02d05311a16018876c83df140c0b081ee8bcf246c2db85e687570c4c1ff844504e624120a5c59b02950c2634280ba8513140c1098288815f04b422480ae820712f414c830907f20fc408183aa882b0ffc222841493270ed40de422d845a077243bc02b10ed0f5e203843b07ae11fc4b94297805a0a5a11dc1370476077230ec61d0cd125a62228968923b003448e404180de01024b7c2fd01f20f9a448c44507fe22424aac6670f0905661468273088a0ffc4aa4041808205624aac955085d255e0f080e903b92556508862c929f144c11e853c906307e4418494181d62602495c51f0cba17d43118a2092270d3429d48fd87460e3a450c39b0cbe23da44cc3a70ab6253a418c8310a3500ae014802b03c1224e04986ec8ca701f43294885826e090c0ee488181261bc242aca010689039609c81e080fb01f40724839844212b429648318a0600c23b4c0910db5192632486f48ecf17ac17f4761890e122c2f4475d8ef6080c375475b846e12e429e4757826a277a372c2f705ea14ea36fc061114a096c071853e8d2b11fc26046818eee19fe04986da8c3b156c44a45ef84061bb22dac0930dad16ce01d815c8a1315b42c4887b019214240f540e581ca02c22bfc3c70a2214fa144c1c311c2177c28e4027804e031a00cc019018d006e00d828880df055c03781588a4b1b9434a44db851a0ed452484db09c225ba278c4ff090e146a25dc40113fd10b60dc81ad046201840f1c0a903c5060625d82370a7903760c083e707c601ac06e856a87bb060c0bf842c876f11345064357879214ea156c55b074e0c9c26e851e852313fc244851a806300c4279404180320102018c03113f61bf2133c55b074e0e6c4498932843b129c43d41538252049441c414f84e615c2018c031141102be051828d015e) (ReplayFast.packedGroup 6 0xa8c38585270496192439383990b86156c44a8801022a277a1ccc18505461c2c1158251033a2014233875702ad0a8e0c28807030a0a8c05fc0bf10110a8e0c282a30c921c9c0d186eb04a228242e188010ab60e6441847a381ea15a2324c2070dd516c63ca85c1020720fc43582c5020614b21dcc5c1107e038403b84be87331214402845b1172277a1c9c1fd0e4d0a8e0c2822b84321d94106c1f90dd506160c288b7030a22943e88031041a092c29380a512020ee428387a30fb61c5432487510b62070c11587fd14e61eec42f82a30b820e4c41f80e110d612fc46481eb0a5a026c1cc46498dea020c324885f111e171404c857d11e908363e881850496149c05283250419240634e86ce8fa306143e848a5830a229448049298c3226ea480c21912021e743b7490183f62092452c21900621f460fd86748aeb1c64197c1fd0dad06160c284fd065d06160c2824b0a4e0294366418589fa0614197c57510b106161cd85270496029433986b700d218f4361865711aa21ac35d87d1006208644a2839b0c7a195c43584fd043214b41d886610c3225bc32e85f501c224cc19784e504de2324452818508f2150a151c21910be171c30c896f0545214610387308c2719d43b74575873613f407b861307ce15d403588508aeb08cc1da839b01ee26ec111821f09fa1474331865d0aba17d400f89270ae923561b184f48c270e6c510861290a31474428898a839f1bb40fe8728830705fc0c181ce90cb116c3a445b1876a264c43c8865032108ae11385b104551f460fc86aa86430c8405583528eb31d6439747918bca26823acc1fd0de51b66379872f03fa1a1207cc27301f214622dec0b502910ee610581fb0062086407b82530b8221ac36c81fb0062086412985c50afa082c1dc8531907a1bc21dcc20b0da602f401b879109e90a8e2e3861901ee0ee415143e383fa1cb21dcc3b907c61d6430983a712510a8e1f385bd0b82170c2e2886b074e15f400f8531017a0cbc4de825d054517b651989d08aeb26642ba87d085470a8c2f647d1814e23d22f6c2ff0bda17ac2e585670a0a27ba39ac1a3059d199e03d897512010e660648479073100be01780bc814b029447f458b891a216a1a3c17d0a5902fe10586ea814b227c052832511aa022c052c89d068e1f74052878500d223b43bc40a58fba0d1c05980bf014a23b43e887fc8733162c1cc40bf817e1d4403488ed0e8903e6333865c814b0e6c31e86610c320f8c32e85f5043e195c43586630b9220fc39a80f9014a139449946678c4617d452a83268c07022436a43478cce27843ce8347127625e21a3c36706f2082c0fd86e90db219bc30189bf068d02960e880a503a50f8e1dc83e281f303e412a806b07cd0296298832909ba02942968577030e15b2298c2ef05da14c2140c281084902961898317014928962f8832693c31f744f084f49443156c31e4a1f8a0e0b142d8852e88830a5c22048cb825a232a50ac2090da914ae090852a941f022436b4a01825a22424f0c0890dd6022436d80890da6022405f87dd06f20d9c36b86e90dc2087c1da8a310dde26fe3d086f08e6b008401181d68d23068c5044441889e11022b9c81908921ee200ac845107e087c09688e103e20b1c41681c5038e036c25680a50ae615dc00a80008883101c51280050d2105f62528123088104fe2a1817d027d14ae13c841683e320fc435852a832b087c10c8734802b15b40d38014822b04d42f2840b032a07c408a40bf8fba02fc27a49b783be077404c812312c1261e3fe84fd0ffa1c243fb87f50e4a25b61ff8a2a91130224378434791121b9a0edc5fb068e076a4b0c891051a28e247dc3ff088e261a2dec3b1137d16a62d485bc916b297c15341db90d6076a30dc081011a186a0edc5fb108a0cfc26e84e10a5e076c21748a58a5a20e42538950817f23fc05f88a381121b6a05fc0bf113f022437540bf817e1f741b8889d1146227c3e8c0890fa1228e1bc808903f61a1444f89890cde180c444c59d1111227e04483670dd1227604486e68adf02243744405880a129c2b78a0087c309cc0a340f389fa0ed431e8659105e198407980f90c3221ec17d83e084c3097c130878f076a0cfa2cec6ef051a1b820b2c59d02c922261da8a6290df0bac4b647e1804200944a6868e8db31ba44c486d887c703cc1f147dd81121bca3ecc081011a190a3eac0930fd91f4603486f4817f0224040808d017e078409d860c8b07160c20d47cd80d21eea21fc70900d21c1a1ebc44f07ad01de4f08076881f103c21f46bf801a1afa3e4c085012a09a200ec01d08411f162878511002110b609c842c8a8b0e5c2a247c1820a03fc03047ab8852096a3bac53b069a10ea3b6c511079e14ea21fc13b087d1d7e030824512bd00ae01582450695192e242864a8e83283c31e45878b0e190a390c4b708aa25841ab40d581aa26da382c14d00250d6e1ad828314b5192e136889e850b053412480110c950a0e14282830596053400882648dcb12d439d46bf827621da35cc4b708a613422dfc0110b7d0d56014802d06a90f46122853f0a7a0f4425c806081b303640304525846a14fc1a781de88eb084429f41db824608440ed42bf88ea0afa28bc5170e02111438745178896111c3da44d381ee21bc129405980b22222216c059085910a602c889c827b)) (q (ReplayFast.packedGroup 6 0xd4400a84330822211a238c14d049216fa208c0a508220052220c9a90b2910460fd8031082211040e1821904e6112c01b820b04d6068c16882cf0dde164c33c883f06c2246c37444118882112c10582090dae1b5449084110dd1110610586ec886725e400a441184e600dc0d1898d0bf2221a1a8c35108210bde22d849705ee107a208c69d00290b461ff81a3023e0b4446f42bf88820d84441403f815e206a00ac0a5057e0054160831306760d443678715064a00fc3dd803708061d4405780a310361104359440389e6100c22d881285830f6416084f4880709cc225803707b21e8440d84f50dea0b04103828d0e620a9c0d1898d0bb90d4647380a4868f03d40d4433d8bf2198c443864b11a1005615f80a5002a230419e803f86e6268c01f433d867a1c02098c0a3043e13f450488950306069432b856b107e163c48d81d7038a04c2033c21f09fa269430285fd10c617242ad866b04a2094c468863d128a14b441c806708e21d5a19ec7a109e61c3c22d870d0fa21be200ac2bf0f420052197c5dd0ce20a9c19e89448623181443185b70cd60d1c0eb425f8916121c501422b8aa21d820fec1870a85005605282bf125a0afc46d801483c3028c01b81a30f2a286c43f80330b82123c2448129107e17ec4ad882a832b081c38c40fb8b36068c2c085c90aba166c4f5810d014202e200ac01501f602940ca81e11446110c0fe87cb0d2e1e5c40681f10e9107f614c822b04e6160c4a4825f0d321f3c3cc874b0ad2122c24381fd00620896112822c84bf09cc2c180a506c20cbc12f873f0cf61ce421983110061097e139803706a2009412f82eb03e10d4645a896a865f1b5c33b86e30dba07c20f0c1e1101a1ecc3fa80af0e91078628b81e083fb1bbc0fe872a83c30784115c7b50f521cf43c4868703e107860f08313006e09cc1158a2f0e9508ae1398583006e0c4c27e80af051a1cfc39c871907c20a9c197894d0ba617742ea803110d617244798403107208aa0f0c7f70f861d14347878f03e10656293821f032a22bc3a5873d0fa215d207dc01501f60782188c273129200dc223822d10d625141d68a59062108b601b85c10ba6195c4f589b313ea0aac31e84f104590c464358945075a0d441888570845727ac05041e1814a13cc22189210822078427984430456034a208c7b30cda00dc39481a3068b1e54151c3d70b8908ae279844309fa08ac3da83ff1456081c38f422b89e6110c01b82730b06081c395828d07c20a9c115894c81a71bbc37086ed0b3a034c01b8273054e08ae04c87650ba507864c382070dd103ee10c8031042202940ef8921013207e437686e901a70c4c37786e10b3a0f841a24015857e236c15f87a1057e029449682bf03c21044052892101f60ddc27c84430ade022436b86ed014a0f6437786770dc61b742ce801501a503ee05283d90d9219cc35b86bd0d621b1c35d86c3088e005414680d384a2094c4fa862f034e034c07d41e1814a239c36482a3013208ac0f04411843e10443d08211014a239c0ef86c901320a8a2f6c0f1139d0afe15f882087af15f42cb8984857f0afc38883d7014915a610f84fd0a36216c50d86570cba03c407a81a1107e21ac31185530ad217b4296864104f20484257847708310f5e29383d7122a203c3db893504e6160c4f34225838613f441f80e110d608940f5852d128a0e242a1410f83d2043c098466d840e1bb2219c1fd0e310f5e4418a0d07ad104650786b083e304b410f84fd014a0f6420889f504a627ac07885530ba2183c2a381f10cae234428e839f10f611c4239852d0ce219b42db8631058e20b421980a308920a3a0f8c83f03e227fc1634547872e0c54491441189fa17042e1883f10d607c42ad82c70a5a1474051809f094e0e7c1cb8546857f208438889250fa61e6c40b874d043e04b437888b7082207e401882c50512070c2d7883f073e0e5c2dd855b0b821e5427e81e9057e234245bc81709fa22dc4f34015843e17042e2883f108a07c42cb82c712d60cf400a4925924a1c42019c0f5006624e2492c8171112029441084fd120200c410c86f1040e1cb40d18795116e1714475857d0b2e1edc22489aa920307e437848b793fa25b4407488991121b2a08ac24b022a2682020c45f01660a7445b80408b6711a40d785b3026e055a2d9c469035e16cc03048b7826a26822c3c5e50b0d22960fc86f2911f081c37846f98df2081c369417184e60ffc2dd862102e207a2418c7dd0d9905c647b8171082d1f4644a848d0cba188c47b4765908a24944b44757873e256a2c1c895091a047c2c146fd88921c4a324c51b0cba188c47b881088b30224376428786260a1a17ac45913f2283417a4399872e14721c3c12302b10a8e496892111b61aec36186c7051a0f844a6422b824608ac30f86ab040e1abc47d86cb11b61b1a115c8450d9624b449088db0d761b0c44886c6830b1bf40fc86d2817f07dc0fc86d4814b061405f8185014a1d1c1518806814b0614293824b014a1b1411586eb03f21d9427e87930f8e070c1c385c10b8620fc070855b097e089c0f5851d0a36026c1c2839f14390e1e0c2852704960294362822b0dd607e43b281c309fa192439386930f8e09444d9819f034a154c307816f0b5e19a448d8945077e0e1c1cb892282df13f42dd855b119205bc28d42a3830a) (ReplayFast.packedGroup 6 0x282432b80f101ea067c43586f300a615b44a2852d0c7e182c0728131095e0af41df40e58fa21f52037c0230042204401088250f72076c08d82230476207c037825d103101be072813908aa01bc056411b839a050c010882509fa1ee43eb879f08ee02cc3fd81f70e5e123444a86570cba21144358623128a14b41dd811b025f206409c898282370ffc2228839112210542538413023609c409741db804220943dc8211122220640ed87fb0b0e097404a87ec83b708444888819088a0ffc14681f70e5e225432b88450862076a12ec7d10eb108ae08f825c8047008438980210f72204401182238fda088604986f2843b09c424582a71426146a106c4fd08f21d62079c5670bd60c02011c44b104a09cc2c187588043008400a822b0fdd00860108a7b0632008401180f2828f08643a3870b0b621c9a09dc31b06aa213432283d501560e2c1c6813a80f70c6c1aa8299109a19141ea807b0716145409dca5b05e613bc205826481e713dc049845b0de1008e0118319004211dc1ae80f30d0a046410c859101ee217c2e085c510d615f44c488e90f5d03ce1ae8297041a04ec05980f307be083427e814706ba1252079c35d04be0a5c10f822304421bec39e87390cf61d143a3803701ee03cc3a5813b889e101c21d89730662108423f84ef0a2a0a0a079c3b5051a112409d80f309b60bec17e821c841b0d741ad820d01260e521adc21101261b4c0fb81df0daa02641ad43958b1a1ba21adc1a312fe263c49c434386360f1432a835a80470c64010802306d2118a011c319004211dc1ca86850762046401183e50686205a1f2c36910e90d0e14c874d0f6e04b4057864b06861fe21d8c39506320da401088750e2213dc221868508ee279c0d189c10b8a0d1e1a387b6875f024c36a4395863200841b4887512010d1e01b83d686870eb4322431980420c4646d852e84c307e4373425f89fa26443e3866f01ee24a212ec1a3121d008601081d70457024c37a40218042224c0eb41478126051636b86e10dd600dc0a2413b875e0e542ff40f387ca185c154402183ae11dc01080f3027602cc38d829906ba27e408c413b81e600840eb813b08ee051c4bf80f70fe61d1c0fc89e501461a141a38894828f08ac24a858d028d08ae10f85b4828f1d1c2c589e482770da408c893b110103ce0eb887d109200840eb80f30456293408cc0930da503ce23b8a430b2212541da89b704221d9a010c1d71092008423b81d7016600dc079811906ba0c6c38d813b0b6a087c2c880f70ece251c471413b8b7e220208cc03709fa0a5c12e825f0276048408c81470b6a05142c8425f8f1e1ce40a28792827700dc225826104be114427e813b0b6a087c051814502fa238c18886930b82195c07880f513ea146c278848b13da256c18c834284bf1d34402879b0fa61a6c12f42618d321f3c3cc880304be1d2a12ec22b0047008c440422b81261bba0a3c7450f861a3c11587f282771d143e1868f04be1fca079c0f310fa075a079c02103ae11dc0598095010a024c4c1860d02761bba011c3690cf100860eb884903ae21f423b81d7088e290c1d884950b220a341da8767004203cc12e814704c10086010802312c1164604986ea8b1b0ed43b3449581261ba21d8c2ef0f86136c3e3422b843e03dc471876710b6026c1d8822a84bf087c07b84fd092a1d9c42d890f0a5a0ec412f4145843e028c0a241d783ae20f429741d78a5e00543f7858d0fcd05f6051883f0cda05f40eb458d802a1c1c27e87a10fd211e431c452f802a1faa294c40912ad10c6294842a873b10c429641658346069c0b2412f825e178a079c22108920a3426d852f094e0e74079452f851a136c33584a714ee00d448388ee892b19c433485c90ab623bc51b89f50b1911de23b808f092a227423b4479888e25b223bc495117900960128023085d062e0af812b095a062a162c52d0a5e12bc15e847908ee0efc46483130b51043e0e1883f01c221ac16288c90a5a061c23c810f095e1644320466d907e21ac46b891a8a0b09240088268803b0074346410f8386141c08782c4880b14142024171888a05c214fc44b053d19ae1ca882e8c9708a450f44bb84c612ea317c4471195177e012886e8b7f28344d140ad805202b4030459d802a207a2c0c0b7135e266a1a5c95d069515d6103872e8ad71bcc10c81f90d09125600a86cd002a1f72235c9eb092a18f21a8c39f0916146217ac91b142e269200ac01514f60bd21a3c5df097d0bd600a82f5107a203a17ac2f5002a0d1c526820b0ddd0d1e17a834708d602944908015014a0d442b587f912fa028c4d286050b6e07ec25f80308ad7029400a82f70f6e07f43fc4347814a005441e88e70d9507f618988f1086617c20c1c21f09fa060c2e085c3107e21ac2ad889903ae14b4278839f03f9060e10f84fd11a6094c0c183468263123409880f110b5125e0fc803085eb0bd4235c83d002910ce14685fb12861d92208c0f10f4504be2c7812e85eb00540a180a50a4e2224410869b0fa6203c219803113ce22542088663102e172417a89f913661d341b081310ff110ce40787d30d3600540a180a50a4e07dc396894b0822205c17a89f90e9a0d8442d87f901e204c2208c015014a1f441a8c7b705ef0dcc2354015802a1a8c05282f706e613d217bc0a5002a0d4417b897886a3)))) (q (q (q (ReplayFast.packedGroup 6 0x86410f86850e9e006c40c813f0e26257c2d9413f802a083200dc295112e114c20782b10566190c13f801a826300540988824827724744d04131802a1fec189847707b213f43eb869f0f3e1bcc0fc82070d0a1cbc10c88951412067c32b86630cba0694070886b0b9215742fa894504a626cc1dd84110aa616143078641026203240e58927058a10141cf858082630c4c0f68163139904a627e80150fae1a7c3cf847706a211aa08cc00d0ccd036e4c1805b032e008e4c081de802b008c105801d002a0d8c4cb84f6802b007408c80148047008c094801d06da1182011c3110251005606d8477002a1f8c3f2802304c21a12094c1d7003a04661b684f481b7290c06d410f82da06d2081c11f0835036e00e892d0a5d01be01b80e48047086409f401d803a1e74011883d1102036c00e40238252043c00e811906ba21d423b80230166149c490806f0d0a141c098871b0532113c203849f028e217c2e081030e9904c61ae813b11060a62037c31b00de219c38d840705310466188810f823204a443e8131003a11dc0878037002a1f9c3f2844b01ee08241158722826324840944119802a046438341298046007423b81fb0d0a036c42480db025204c4384870b027f03dc3324131812600dc2838131028a1ba2098c97f09e6110c09881a3142904c61518254825f1d2407287188253290c06d411b8dd21b5c05786ee821f00543d640e58346242416740db802a267a03dc2990e3501be18d835d0a1a219c203829900f60e941a14023803a0864010c1fb0d090076010802300de007439782230b3a1bcc22f804190a61e2a00ec021003a1d3c0118041067601bc11188250b3a02de22f8477043e1bcc3eb869f0f3e14a405b80d50b86156c468848511721e2a06ac4fd10b2094c12880f101ea067c2b685530c1601e41df88a6816f0e044a4873b04da1264212406f8046008400e874f0e2601bc397822308ee20943eb869f0f3e07c42ce83b7103101be01087b908ee1c4c01b801d0e9e087c41284fd0fae1a7c3cf81a30f2a17042e185c510d6156c2cb89450a5a01bc0e281c71186234414882db0706178c4e9854d0dfa04742a18129029101be010801d0e9e087c41284fd10d614b4252883f004623840e888190246101c21e844d103d019e3a7821f104a13f423b87130f2a1704435852d094a170c2ad87d70d3e1e7c0f8859d11a218f41488819089a12142478397080e10f445c813e8083008400e874f00461ee43fd82970082088c23b88250f3e087c34f859d00ce117c40c817d121a195c291404188ee20943cf874f0d3e1c4c05788190de615d410f87950b8205f422181e0803b0084011801d0f72010403787ec808311dc020859c803b01bc0108825003a1a1423b87130f721f5c34f879f0fda1bcc05b833b0aea13f410c8859138217042e185c501c221ac2ad857d11a218f414882db072e172c30388e901e210441df815f032207a205bc02108ee1c4c3dc87ed0de6207c01b802301661fec1bf80b70e5e126c18987130f720edc40c85730f160a34205842304da17cc19540b7804211dc41284fd003a1a1410c871310b2201c3dc89c10b82170c2e2886b0ab615f44a2863d075a0e4447480ef07e90076037801c80f3123c24485e8803b00740108713004620943dc87ed08ee207c0f384fd0fae1a7c3cf86d90f2a17042e185c510d6156c2be88d10c7a0a4424282db072e172c47484111072243440c401d803a01be0108220803b00843dc84770fda209410881e70e2600dc01184fd0fae1a7c3cf86f30db2068c03780f50f16102c00e84430a8e01e4331829111a2123c53b40798aba166c4ce80b880df1a2c38940238042008c05282228047008440883d900461a14037822302860084412821909fa1ee43eb869f0f3e11dc1398949016e1d3c03c80d501e203d406d8a1b11a6122c24385c110f621ac41c810e81b7086427e80db021e195c44a835109e206a42a7817f0c160efc32540d58386086427e885b04a6122c1dc407984e62524051806700f204c44d98182816f035419d8021104a1ee423b82731292207c0a182190fae1a7c05b89b304a6094407a819d01b6206409c845502ad036e27e83ff088a1f440d4883910d20f7205bc4fd0fae1e7c23b85c10b861714435855b0afa25141a884f10a9e182c05b83be81ab008441287b908ee09cc0a182190fae1a7c05987fb00f226cc129825101ea04bc27e84450fa20a340d484ad02fe0e7203cca110b8501be01087b9104a008c342871308ee1e7c34f87d7102201bc3a782230896086413981f10ad225242458487044901be0e680210446008401186850432204441284770f7200dc22583d909fa1f5c34f879f04e6252411680e110d601bc06d833b00f203c407a84fd128a14b41df86090c16173c2b68293095608742a7407984a6238c2e180d50ab623cc0f5835109e201e40e485aa81b711dc01087b9104a1f5c22582730d3e1e7c4a4822d10d60c9401b821909fa02cc3fd837f062625142968741075a0ef41c8839f01b603bc1f982f9055617742ea85c90c42156c4fa88cf08d5036e10c825311c61724197406f84e6252401b844b09fa192441c89450916121c2e586070822094c47185c9065e036c1df402380421ee4011806f0e9e050c1ec882510221d6410f847709fa1f5c34f88950b16) (ReplayFast.packedGroup 6 0x84449083c912ba143c288873b103e150425b84b9026202b4379814781fa0ea44254131879213ac45889fa81ab084403585e503be026406a89df04ce15ec47a40d5842203540354115879a260206ac9110f2220f417b8921102e1fe453d87b703fa203a024c04900e901ae00f86850426085c10a80230a1e144427d874f12f61cfc33d82cd022a1d1c07b839b0a3a198c33085c90c32095c1f3819d05f201ac2b385eb01aa1bec4fb874d05fe1c64514849d0e92116c26c40d58426035208ac0230a1e084c288897b042e085427d80b301aa04c43a286d70752045407780f50df60f64166867b0e7e1d34079892d0b7e0c0c39e806d07ee00dc3a583ad08920a3449e8286822b1bec1ec82cd0cf61cfc3a6892d0b7e0c0c39e806d0e96112414681470a361214345867b0e721cfc0ce81a709b204544324147806e198c32e85c90bae27ac07982a882630d8402185bf0e99020e1758a630f85008e00f82110d0a085410b82130046020a094c1fd0ffd020e00088270d0a140c041809d901603dc1cd851d0cb2197433085f50c32027446387fe813b202c1cd87df0d4e0cec46a87bd12de055a041c0010ea6209c0ef80990d0a24843ff86f7040e1ccc041871703460c4c00087a70fbe1a9c27984f508860dcc3de8037006624e407d8553002e198c03b80788107020c3a9403b81662602011c01f0d0a084c10a8211064a02cc01d8023013a04740924091911e140c402872d0736215c4fb408381060242092c1dd03be14fc29e84f309ea222c075843706fa0a6c23282c9097902462f28090823b077c29f8117869e13d204ec211042a084c0118503013a1d1a011c0b3116614fc29e83ad079a008c3a286d7032a035437d874d0e721cfc49684b70e7a1d2c01b8449050e03ec30240d5907a1d3201dc6f30d0a140c01d8807013b03dc1cd8659075a14fa01dc685040e140c19280b30e5e0274350881f0a7e14f42bf84b7097212d41e6881901fa1cec0308303075201241fd837f00761c4c23c8811093209f4173403b835e00ea04ec33b02dd005e281851b0cba17d433185a701ea10442b180d502ea027400b40d58a06058c06a401f803e07e4371410d82361b82048c0910c6e2574134407d8f1e1a3c43d4053873e052200fc0bf003e03dc1088001016605b4029813102d60cec0fc86f70dae077c0ee807d0a7a04340f940478626198c32e855d0b4e17d40ba8173023e047408b8047013b0e7c16c8326808f011c2b285cd0a9a027444389f30171014e0a3801f049a03dc07a80f103ce0844000821b025205940be829100ee028c2b680530ace182c2cf8561078221e430285fd0aba16dc2d383a7024a123c4cd41258522146c29084df073e075400b812502cd05f60fc867682d70844094c1310251005e0ba8173002e011a0b2c33b043603dc07a80f10002195c2fd88790fc215b430583c1056e0af410d80f50cae198c32e85fb0aba17d42c08878821b12040b5401f817e05940bf82570b86156c14880770b8e18642e285970afa0e9c0a3801f005e05f41cd8a0b07ce249c4da8899091a01e42a885e30b9a09ec01b82a1021905f60a3816504ae17142be81f902f905fe1cf848f10e105f637886eb0de624b43d2416f91661fea0b2c0bf0346051a0abc5530c1e10e20a4c48f0a41051e0f3818503f21bc441e86f2827f1fec41e87088263144c0fc86f68253079c0fc80150dee22cc375411580ee13c443d839f0916148206ac547016f0b5443d40a58ab601dc1d3851d0a4222644da84ff05ae153a03bc501073100ee01d807480cf0cb425d84170d12104a020c6f103fe1daa00ec8b90f19006e00480030c8d00563b181f90dd1000600a879d002a088400a87ed014a005400086f3003a207c22e80410002005441287ed003604543a784fd0fae1e7c06a86850386019c38980b70b82170c41f80e10ab612fc0f5863d11a20e141cf8076816f005408a874f01aa1a140e184770036207c469816f0b5e246c05b4067802a20943f68001022a050c0334115802a1bcc00e881f08ba0454020c0410e5d045600a852702520454389412981aa1a1400d8015003a207c22e87950b82170c435855b11a21214094835f0262281c190413191720a0432141298f2a17044358015128a11dc3fd85c30ab618f41cf82910b8a15f41d385c90346007440f845d0fae0cf44e285810316206206ac0151149006e00a856a800300543f680a5002a1fb4408882502620cec09f80010e9e1bcc2ba847709fa00543eb869f0f3e162c44a8a09033e03c407a84110cae198c32e855310d617242fa86410a5a035415e8397062a12bc1ff855f028a28ca000c13f003a0d7c19d80150fda207c1838811003620641ff86f302521c4c23481f90d0a000439781b302ae04d43c5400189fa00543eb869f0f3e11dc44a8a09033e195c331865d01c221ac2e485f5128a094c06a8411072e0c541c4855f03de072c000814584f20cb2094c3ff07b2005427e87d70d3e1e7c00e829d0d22111c3ac8685025217042e188450c42156c502852b06a218f427883970bc6173c2a6828f123d04a622383ff08ee27ac4fa82511366051432b84f10251051600e829d002a1a7c3eb85530ba20a3c30784fd01c221144358555085e25142538127077e05941c481ec827f00741af8015103e0c1c40886a10422)) (q (ReplayFast.packedGroup 6 0x11c28f8397073e153c43d858902be05cc2d080e103d207b40e580c8808f123408f802f01e20c4c0d1865d0ab6011c311816102be23ec2f685df0b1e04cc06540d7864a02cc1bf87b907f600dc1c882ac805f068c2818005049e170c2ad851f073e00ba03bc493081213bc2418323001a05a200fc0050a062164403830d00c60cec0d186f30d3e1e7c3eb8001064a02cc16182cd0752196c1bf80771022123408f802f01e2007c28f839701ae057c0b985a10b4a038431181e903da138c0e581c9083209e42a540d781e212340d185030822154c43d85630c8210040b189cb0b42169423e862311f612ca00fc11f091a1a7c3cf87d70cc6197402385a70bea058c0af8177003e0514533402f8346140c002824f0b8617142d1855b0afa00bc2a2851e80ef126422e84d08077001437981f90d0a140c42c88070d4215fc01d854100ee1b9201dc0050de607e4342850310b2201c103872f016e00a419d83cd0076077a065c5fd0b2a16f41a04029800a140c42c88070d421fec1e487950b8617142ad857d0a3a0e4440f85590f7223a4077884b07a2091401440b7800a1bcc0fc86850a06216440380b30e26221405b833b027502de37986a10ff60f243af8125103d01be41280050fae1e7c34f86f30e9e035c0fc82070d0a1cbc28181c3034601bc189891b037a24c42d780f101ea16ec1d381e903d6058c0af8389016d01be00286850a062164403881f0de61a8412587fb02520f2406585110a1e14d439d80d50752027c24c855901de204403787b881af001400087d70f3e1bcc3a7871303f2081c342872f0a06070c42c8131062606f448d85af0b760e9c0f481eb02c60e2406b80fa82630014342850310b2201c3a7881f03861bcc350824b0ff60f2409480cb09d6144428785350e760ea404f80d50ab203f424c87b9032e20443908819053205c41ac85af1069032e1e486a1019504a6002850310b2201c014816e816b02d41d1884a81570ea405541258d4203f4425814707461cec28780b4822b16ec1d381eb03d20e2406b847b01f70f044dc860681bb001407b885904a6137c49740d5813e0c0c03984d481970d5c25a819b048e03f4073809f0e760c7c47e4017800a000400b40b58a7612d404e809f8752271a00bc0f70736216412984df0a0217042e185c7107e029430c81d30c1608cc04f83c2800b00140008017008323e4414402182b21eda002c0050082008405982110676000448180ca813b0b2c05a402184161b5c10980208083005c002833b04222094020809d0a22143c00388210166077c352832509e613d423286f5022a0df204ec017104a208400b8211064a02cc41e84f30e2a049423284030f75010600b8751002e084c3094005800a010404e40cb83be250429f409d84161ba2020c00500820844109809c816b0534282409d8002240c4be811d0f39001602080170ffa027400b82130ea220942878511002e084419280b31042077441e8004813b005c02082130ea21ff4108811d104901060208017013a084405a80cb023a0372065c9770edd010600b80cb00822082065c211002e032c04e80b5025200c407d853d096e129429f80d5107a03dc0fd8a5109ea1eec40d8715069223a4096844909de15e41fe862a8253037434240fb83f61d4206ec1fb002e209206ac1fb1011032e04e88b3016b1ff40fd8762813b142c289876e81070bb404140298a1e144440f87fb0de600a439d407d91e2291c14340238f8601f200fc79f0d3e1f5c39d82cd10f5005e000801f004613ec00b8771042a085c1098753104e000404e8001104602b649687a111b61ef440e892102522052055c50f0a2209243e2870480530f242a08077096e00a40984091828602cc4bd867d0e9a24b42df873d00da00dc3a580430e8a01ac14383ad0dae01de18183a902c901ae146860107c2176431887490932014e22d841c80870d8402140498e9a20f437d4033888e23ec08f814b0c51005e00b80d500d6007c34280230a1e144427d8211064a02cc01981dd00a60244279846509ea0df4002c1df015613cc27a8363069e15040cc8437028202b425e800500220c142648045012e032c02440538e161c441cd84f311b61474232870d0cba289c3804033802e035401184fb0f3e1a7c403871301ee0e6c28e86630cba19842e4855d0bea18644c5802f124e03742a6810b1341005e06a8023042201ac00f8685042e08540a4895d002e077c04c84f309ea110c1b98079016a1a6c3cd87d30ff21edc3788037040e1cb40d180fb0066198c2a9807700a60a442f440b589ea0dcc279844303ba077c287851101661e8446d80b5022a1f140a6814100b602c208ac303075204540b240b581a61ba203cc7110e121c043d088db0e1e07f4386401792ba143c28880b30e761c4c40f83030de60ea40b283cd002e26040f24017879a1a1437984fb0246055c00b807700f2146a00bc5110a1e1cec3fd83130de60ea418187d70d3e1e7c19280b30cc6172412b80ef07f60dfc05a89590d7206ac24280170e5d02d605a881882cb15041fb84b901f901e624285110a1e1cec18187d70d3e1e7c1e6853309aa06ac0c6872f00c201e40318552816b0c0c3fd84e9064a02cc32b86630bf617242cd825701de0fdc1fd83ad06fe233448280b51022111c0a84157834615d20a4c06b0046) (ReplayFast.packedGroup 6 0xd8451182f10cf2110c40a881d04e60a7c09682d10bba18a431a8733055623dc31782f9090a129426a819d035621fc1e58a58803f0c2c4724007803e00a4002897f0de6001c378883d0da6236c4d686ed0dc200dc072826a8053082c003401f800e082c37986f1041619dc002883d125a1b4c370803712421e8446d86e90dde1bb413580e5034603d401b8449051a007c174893d0105007e1468449006e0f6400080f100520e9c00f812b02a2164c2cc85fb0bb6011a00fc28d003e154c2e9860f0bf60a1c4d783c0805311242ca85d502a204ac00fc2a7055209bc079401581ba0322003c005003e005437a8007040e1cc401681a30052202407b824f0b8a15f405e80370f7626b441040298346001427a84f306e6110c3dd80370689001e00a8821005a005400f86f5005220243a88005005e1dbc0e1800714a21ff405185ad1235001e3b78143101203dc192824b016600cc33c8451096e01b41be876d069a02ac2a084e90a1e20cc21e809b000d00ce3a8881b0c9e2142017c0150ce900b600a801f0e2a20f441040298ea2001401488210e2a1d4416085bf125a01b401f87ba805307e449082f7149a1dbc3fe87bb005e206a00ac01f000a00a400a802d00661bac4bf803a806700b449084f506e61bc427984430dd21e8446d80d2805b0014019802d03f21a142818859100900b60028325016613cc46d845109ea110c232837d00861a1428188591002200c3d88037005a2792021c513047a0472019c92109ea13cc1b9844303f21a14019804310e6081c3db872d101e00dc0d1894b04e6047c4c686290835010e02184f3088613d41b98207009217141a381a313cd012600287b7102e1cb401b81a3131a093c2ee85f90c0a011a019c005008613cc22184f506e61e8446d8207016e068c019824f0b86171431083d7006e1ed447d87b28067068c189850300921e243d486870f6a1ecc1ff88fb0066187c3148127025606dc2cd85ed03962752024c037131a17742fc86050c52011c4068273091a040a023c0ef1189010e3fc84f506e61ebc01b84f308861e8446d87f70fea081c392802d834623ec4c68628802f036c0a040158052007c00a833b002e1b5c06e86eb0de2050c2df892d00da043200bc015003e005c002802d008e1d1a016c001000a03740378496802f0054014801f002e1d3400b83d9000a00040378031005a2454000800507b201bc01887b7006e028c00280430b8a15f405c40438f2a0f8a016c0a3102e02bc16385af0c420f8c3db88fb11d6203a00bc143000a092c2df892d00da00b433e873d0e9600dc14684490086005c02485110a1e25ec048809f0a6a03bc06a849d093204ba024c73d0cfa14ec29f84a5096a12e441980fd00c2027c073897b07460e3c1fb84ed05f2131c26282a9083e174c5298748802f144c00b4043828616fc036874b051a0eb41e38a630c0201ac1f085d90c6225ec3a4849300a500b61ec8005000207e403b40178a7614fc25c840d01fa02d200ac01f0166005437186d70dd2012402185bf0de10056014801f002a005c016874d0192201200bc7c30e8a005c3f9402d828600141258a51005a1a1428188590f62019c33c8451096e06fc055876d069a13a42878541087a0a14419809b832e0b7c10381c080cf001428188590e8e070c34987c70f26200c144806711c20e5c1cf81a7034216bc41f85bb0ab6170406785090a3621ec2398a0480cf11240968037000a054443f85930b2a165c04d883f108a0e9c2e288e1105a093c27281c501ea0ca419582d5072e09d42f084a90b5500b60a1851301562944002802d0e7e1d1c39e80f7073600dc12988e30b86171c1d380a50c32249c2bb80d1014d00b6528802d00cd02ae33c8451096e244c0df4067815603243c987c70d261ec40e7880304e6112c1ff829f031217e4314866309ba0c5c295835100cd00b6289800508b621d40648393005a12dc20387748193001400b82e905da134a055c0050f2a171c30c802d01ee26ec00b402d8f62200c01b812d0892032200ac029003e00543fc801f00520c94059802d0d0a0c940a180b30086032c1458a2308860f241b0874d101e035c22b84350f6e14ec01b827309d602ac1a98963013203bc18482a681af050c2368817055e0fc414440cb91d60afc14c4015828602cc2df892d008601b43d787450fee00dc22480151216068c10387248193068c41d87948053007c01485310da501e611e81dc80ef1a14037c50300dd012600b86ea8053007c002802900920cec0fc86850a06216403b880500920cec03b84f506e61c445268a7b00f102de395871f03fa1ca203cc80f0f6e07f440b4077907a13cc2328078809300140fc86850a062164024870b107a2012024c921027e1fe2014c01f005207e434280050a062164000804900df0c4c05181c303a606f42f385af05da098c08a402f83860bd2014c01f000a02cc0fc86850a0621640148805005e1fe2014c83d027e00a4385404781ee00ee12982670b8500be490801e805b144c4598a2306c20f240218241047e14ec016843501b100a62df8042803f01bc412881f0de607e434282070e5e02dc014833b034600142818859100e1a7c3cf87d70d420734192803b0486091407e8063024a0c341d683c70a6e14e400f809d08de01dc408848d023e00bc07880d7053a))) (q (q (ReplayFast.packedGroup 6 0x204a001c059026a000c30d8061014a02640638059026a0d9c3ec401386ca21843dc400380b204d4040801300560294001805900c2007c0108123007a0564370403d813201840ef825902ba117c3768013814a01640308099018e007c0ef8259019204d404380cd00fe02c40508012805702640528061018e007c07980dc804300f408c80c6803f000c03080a50056008401e88ab018e0dbc00f825b0376208c3f58069040a208200fc0c904b2007c40f40218676018402c8123014a000c04780a70152084406482590072031c0ae813108ce0054010880e815301840ef40a780c2029453d8131018e026601c80c90695018602c813700c1016604c805904b2078a030c0a903b2236403040a582720302015c02b046a2362001c0a50006055401c80a6813305540608039013104e60d680d28243041c12d4115816e1b4a084c121126d041610981c31081040648c86f711fe1b4400282030f0d038611a818d0332259408d854081bb1fac06cc0d911b61fb206cc7ed113a124439187eb13e21ddc41e87070fce1b0406e80e10f5a00dc39a85950c4223ec06c40e1935a1faa06ec0b50fd5036e080810900c103664cf87ee8143043408a8098805f03c427a400b801600ba041c00b0141014600585ca809f0224103804d8d5e001438e402384061b5a005c7d709e6110c07087a902721efc08287db05d60ba406d870300160e6c4ed86110c2a17ec2eb8083055223b401b86bc801703843d480db0e060aec15c82b500a2013c02680dd001603843d482bb05720ad4028804f009a13d406c80ef00450376279844301c21ea415d82b9056a0144027804d01ba04cc011400b80162762070c4f308ca1f4a06ec13901c21efa06dc1390f7e02ac53d80da81b304e43df81050fb6036435e80dd09e904e604986e2826703bc27a40e185da0bac17480e0820b0aec0268051009e0ad415c820b136100b61b8802c81630414058413187b20dea097c3d906f904ae1ec830e82530f6414d40bb87f202ea093c3f7017504961fd80ba8213042405d4101820202ea08ec3ed0175041e08380ba82370fa405d411986ea02ea08ac3ef0175043618680ba82070fac05d40fd879a02ea07dc3c7017503e61e480ba81eb0c0c05d40f386d602ea078c377017503be1b080ba81cf0da405d40e586e602ea070c3130ea9037617682eb05d20d9c1bb80dc81b7036c3e540dd8f8602ec1cd83130aad036e17782eb05d20ffc222827314c1036617682eb05d200dc22482a90ba617ec422833f09c20bac177842a8183034c09b80c1031d035e04d81dc817702ec2c887e5000a1d7202ec50300b903560a180068177227c36240998192096a046c1df03ba026409180bb0af217ec4228854810302340408012816306e44a94003800602c2069c0030f81034600187c880b3000c02c40cf80061b7a065c0030851029e00180a68193000c1184073800601ca061c003048902f600183a08173000c0d840618006018203dc4b9046e1502004c0090c8d015e2138056803f109c00f406f80de01ea00bc427002d025e04b807a816f109c08d40b58f4201ea058c42d00f502be35f807a815b109c28b40ab949a01ea053c13d00f5029609c807a813f109c236409b884e0502045c4b700f5006e228807a801721cc03d4009800a027a001c0030012002c30680890016000c004801b01361934002808b0d05027e421860c8117080c045409b8126022e00580030012183202bc19b0981007e185805708d2135c34a801e80f701ec10186ee80f71dfc377809301121fa400286c8804f022c47d4015802a01ec047802711b61f9a013c70701361fc43d087e909ea239c1b387e50fc608143f78651013e19a200cc019004d026e52787ad09ea13cc1b384510fc61fa404d8743140218b404fc6210402081439188fb0fdd026e27a823503be257406187aa812f114425b818081231874328408b891a189203dc07b0fd50056047801480f7022c3784077851a2652037c4b7129d012601b844111b900be0e1822702a500a60148773135a1e02014c02900ee1df2014c07b0cfe00bc3c088a3005100be33f8777005e01ec3bd87690f0223b4279883d08a2046404b820700922552017c02f0ef201bc340402f914601ec3bd829d0f0200bc3bb86db040e082c27980490f0901ee4518a430eee01dc3be878112421de403787a113060e1c3bf407791b61e02037c8a30d6a1cdc1398313014623c42b885f1006e17ec37f89a5149a1dfa024c71d0736119c22d84650dfe1df40248773091a064a036c4ff090e1462035c30b09ad019e24680f8802f005c4c1405380021fc400286d080931df438e811f0dfd011e06f80b080830bbc4e184b0807f140c342403b8506108a016c00d10ee044c1998a3e800f001c01686d2806729f4017c35d0cf201ea016c02d000e14c2016c6f3000f001c00280930e0e005641e87ea800f1f54002c0070002208c0038001104e001400a8325016600a627984f508ca0df2002c001000e209c01487170002001c00a880b01ee001452888db0f7a205401b80e513d100a60008007107a209a00ac015000e000405640158002001c3a980291016005402040298002001c3a98325125a1ef441e8717006e00a43ff8313014602bc40e82bf029e2052014c001125a1ef401b85bf0f4e1aa43ef86a7000a) (ReplayFast.packedGroup 6 0xcc4d6800b005220f405a820b016d008e005802901b2082c0a0400f8d9e00143f7400d801a003a010c6bb000a1eb2007c00b005220f4003802f0042003c46d80b509e613d40208009088603bc06c848d04e6001447b86ad0d86187c1688313086600ea007c023005e002c014800f0d9d008e017800b0052003c34e4021805e002c01486bb001f001402080dc8017008c00584fb0a16144c41e8685000e236c4d680b50f661c043dd83ff11f620dc0138021001e04cc02081c30f5e27c418984e680432124073400f801614442878023001a11c439e84f301ea08d427a80cb00b201b2006c0e51151002e022800b099213ca005c023001626b442e400b935a050c022808b094a1d6c01187890092236c06785ef00c602b400787af001a1cf4096862f0c6a00842db859b0d76028c50c8109001607d40184021808a008c010803e801b08d401f800c801f236c01180470e7a08d4476800e8093236c022808b00461d6c06d80990e7a050c2f7804707fe0184108822f00961a12022c0230182223429e853b0d0a084411c80bd0172012439e804501f2043426b845b003617bc1ff804b8046070c02089f1040a00bc09e805d0f750126232806a808b14f4108888d004620f446d8203016a26b42f7873d0e02011c10287bb015e012400a402380461444022853b0eda03ec03a820500950116011851100b5008e27a80b5107a011401180f10266021c04c8203009d008e011850b016a236c41e829d134e013443e89f1009217ba026c04d00eb13d405a883d053a00340978093009d0136011850b134e02d446d883d053a213c04489f100921bb2022c0230a1e142c00384f3016a13d446d883d053a130c26684cb026e17bc10182dd00da011443e89f100921bd2022c4f5004613cc26684cb0986001c46d850b0a1e04dc16e806d0166080c094807b008a034c026404589e6130c26680b309ea132c00388db0a16143c09b82dd00da01fc05e821105ca080c2f780b5107a0a7403a804500921b4c3fe8081823e0eaa022c9f1002a0254022406d814e14dc08d825a804713cc05a84f5107a01b4261888d0406008c05880f1009d008e46d84f300da130c446883d008e008a036c0b511b620f414e820500b6223429e8239017a02e42f784d5021a02c443e804700d9016e102875b09e602d427a88db107a0a7426485ef0096016c43e80ef008e1494036c9f100921d4202dc203016a20f40268061046a013e08a86aa809b02d441e829d001a02bc369404b8406236c2f780b5107a0a74427802f11da27c402486d301421ff2023c8ed0bde073401989f114a204cc05a8203008d0126056800700ba0e6c01389670e01011e36986ab040a001c08f80490f76039c02e8026801f080c27a81df1392003c00680e100c1003e4e480b510fa003c25c8971013500fe052812100b612e4476807e801f045c51a400d935a08d414b803f012e12e4006800f008e0262006c00d01ad00fe11a8081018e150201ec03d04b5004600880a8800f278c00380dd009e1b6c00380dd009e09ac37a800701ba05141cd80050d5623b43748313017e00fc491403b8e6e1d0c00286b0801303b43f3400793c619fc09d811300da213c06880e3011e13bc287810300760254042800909ea21f43e2836d066a0cdc00384f30206260c48e8111013e012c02684cf05cd012e2798443028a04d402580c30da61b8435586e9006e0a3407b808c80db051406880e3109e02740368131011e040c0828113866613d2082c84f02720db4279809f01aa1aaa04ec09d0a1e1f14054c14d0492002204ec4ef013a0c6c23f80a881c7144418e40d189d203440898093109e023c27a887d06da260c003c6ab015e001a05bc0e3015f1b8405b86aa811f04140478095010a002443e80ae820b051404986d7011e1aac07b80bf0d0a041437480330de10516020810313c61b6c017810301ba050600286aa819b0c4c1ff8273019a2892076c0ed0ef9014e4f18052827b1aec3d783130bcd014e4ee804109ea03c4029413b800227a209cc2e105c60ce2026c179009904de0b684a2826b05ec026404b80960132098c4a10099049e0b6820e80db1274026406591121fac378800504061e02012c28d06260e6c1398445064e17c42fb85f50bf621142ec88370cba0a1c03282a511ee01b416980248207081c02640a581a6096a043c0db0eb601ec08180a4805b04bc016801680f301e44a780870332044404d411d87fe23dc066861e8233126c02640ff902a00043be40fd84520242079c005106103b600286c681d71b0c00287e281cf1eb41cd87ba80e3135c16f812b00e20572071c0070d59033614685fb108a28b414340c781d6003a060c513045e14f203fc54100fe14f2059c2390a82038c12d408384ee020a050c31304e6112c1ff828d0141019e02a80ff01d60062028c4fd0736047c033404181ce13d2012c3ff004a25a4215818712a212c4020863b07660142058c53b0a7a08e409440a98a7614f40768128814f01ec06d8126814b14cc07e80b909a9013602682030da902664b280cb09e5013604c80b3009a0ebc39140a187c20a1c1d6853b094a298421583db127d026630186ae810f194c4564081846a22342a0807f8a2204a2030c0db04b5016608e825a807b135c26c847f00ad00ae00088fe804314e42a4401f80d2)) (q (ReplayFast.packedGroup 5 0xa4007887d13e20e6c00288db102a00342338717000e123408f8192801f00140018029001e245c4f8400f800a1ffc00680010da2002c46d8815053a0c941cd8273062604bc193893b09f217dc38b801b0bb200dc14685b8801b26b4001886d0051002e0018029134e000c102802880130a3422580370286005c4c1810b024622444b086330bb60a9c01a808280070014008400191b600140018467020200040148a4f127606ec00480ab01e2029406981bb02ba00f401c812b0586015c16f4009800624ec07881bb149e119c004825b018a056c0384009800624ec07881bb149e119c0cd80708007293c0018005005e002400680130d0a006400587bb001e1c544148229002a017c05a400b800e23b400580b4803320544098229002a01a447687f48017140c246800b045203f400a88a10f5d002e00287bd0e2e002c139844b073624aa009c1f50011003610280098006001401480ff00021c5c002802900021ef4004884f0fe10026014844b04e6001c16880b48007001400180f1149e002449d84f9003600340908211002a004c06487490e7a1bec029813301021d12009c00301e2293c0048107127613e400681210026001408680bb024a0e2c47683d2802701540748018801b041c05c84cf00ce02ea004c0050019000e05a80050012004c52780030ea61d2439e86fb12760dc41b389f10e8a0ed403e4003800a000c42788ed0e2e10fc4eb4013800a00a4008c0010201003601580288017213c4f84009800a13d4427802b06f20d9c06e802900121ef400982050f990026002802b0052001c00487ff0fea0144102800e801300140158029000e0204102801f1029001600288db08b2001400684f506ce02d40038009064a26b40058011108e039c3dd88fb091a197a008c007023e0eac2b7400b800a13cc22180b509ea0d9c003883d001226b4006800b027e1c04008850b0a2602240934011819a04741c8839b090a226c38a400f91da1ff2004c005109e0372002c02701ba002c014800d0046009c007839b000a001c008801d0a421234004401d801600a40118027001e20f400286ad016a001c008865d0c4623ec004c6ab0012116c00e4011890a20f40058029000a1ab40128023004e003c006839b016a26b4010802d114214840d180090cc6126424985c90022094428883cf08e900b6242811911420022012c0270d821adc05a800b00520034011800f135a008409780eb10ea00940044027804e008c005810f000d009e013883d00de010c03c4027812600cc4d6800b005222ec06a80b70169008e00580290d3a001406e8023107a26b400680b510fa00b427a40238046) (q (ReplayFast.packedGroup 3 0x240574007800e000c014801313e221f405a800d053a000405c81bb00e6037c36981df015d001e005800f000e000c014801313e221f400880b507fe0034222800509fa024c515801503761b4a00ac25b0406084404886e8802702d40058011000a003c27e800d0736001c2468a3a8023000c01488db0bdd003e0018029001e01044f8400f89e6000c014845b0bde0034139801b08ce110c00580030052001c099848d11ee189c2ed800f04061b4a007c037054e0a3410186e8800b003400180290002001436888db102a003c02089f104e613cc221846700361c5c1ff8037000e04cc08f80770ffd003e279800b0006) (ReplayFast.packedGroup 2 0x2000c3f6800501e61e0a000c00300020192001c0930005001610180038de61bc4000c001000a000c45f8028800b000c014801313e2024c00780030052004c4f8887d001a004405a8445000a0a7400086e9076a136c25284ad000e0024369846700e1002636e86e9053a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374476 : (runProg 6 (evenMask 217) (s2374476,get4 s2374476 0) p2374476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h64 h74 h90 h94 h122 h123 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u89 := (R u94 (R u90 (R u74 Z1320 74) 90) 94)
  have u92 := (R u94 (R u90 (R u74 Z1326 74) 90) 94)
  have u82 := (R u94 (R u90 (R u74 Z1331 74) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374476 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4147,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u94 (R u90 Z1537 90) 94),(R u57 Z2493 57),Z3721⟩,⟨(R u90 (R u74 Z469 74) 90),Z1754,(R u101 Z2742 101),Z3908⟩,⟨Z794,(R Z2035 u56 56),(R u57 Z3111 57),Z3987⟩,⟨(R u7 Z1137 7),Z2276,Z3437,(R Z4075 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4163 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1562,(R (R Z2591 u82 82) u122 122),Z3776⟩,⟨Z500,Z1830,Z2798,(R Z3934 u60 60)⟩,⟨Z880,(R u121 Z2106 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4007⟩,⟨Z1187,Z2358,Z3527,(R Z4098 u60 60)⟩⟩,⟨⟨Z189,Z1595,(R Z2645 u123 123),Z3825⟩,⟨Z577,(R u101 Z1889 101),Z2858,Z3951⟩,⟨Z966,(R Z2192 u44 44),(R (R Z3262 u123 123) u128 128),Z4040⟩,⟨Z1229,Z2406,Z3614,Z4115⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1677 1) 37),Z2687,Z3878⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),(R u57 Z2926 57),(R Z3968 u14 14)⟩,⟨Z1028,Z2255,Z3372,Z4056⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3663,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R u90 Z1544 90) 94),(R u121 Z2519 121),Z3753⟩,⟨(R u90 (R u74 Z478 74) 90),Z1763,Z2762,Z3916⟩,⟨Z804,Z2055,(R u57 Z3123 57),Z3991⟩,⟨(R u7 Z1149 7),(R u37 Z2291 37),Z3446,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4167,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1566,Z2613,Z3783⟩,⟨Z525,(R Z1843 u44 44),Z2819,Z3938⟩,⟨Z922,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3231,Z4011⟩,⟨(R Z1205 u56 56),Z2370,Z3536,Z4103⟩⟩,⟨⟨Z288,Z1603,Z2657,Z3837⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1901 101),Z2892,Z3955⟩,⟨(R Z991 u28 28),Z2197,Z3320,Z4044⟩,⟨(R u57 Z1253 57),Z2414,Z3619,Z4119⟩⟩,⟨⟨(R u7 Z343 7),(R u101 (R u65 Z1703 65) 101),Z2692,Z3882⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121),(R Z3972 u14 14)⟩,⟨(R Z1070 u69 69),Z2261,Z3384,Z4060⟩,⟨(R Z1469 u30 30),Z2468,Z3670,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4155 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1553,Z2541,Z3758⟩,⟨(R u90 (R u74 Z483 74) 90),Z1788,(R Z2776 u56 56),Z3924⟩,⟨(R u65 Z849 65),Z2064,(R u121 Z3143 121),(R Z3995 u56 56)⟩,⟨(R u71 Z1165 71),Z2329,Z3506,Z4088⟩⟩,⟨⟨Z158,Z1584,(R Z2619 u59 59),Z3789⟩,⟨Z541,Z1865,(R Z2830 u56 56),Z3943⟩,⟨Z940,Z2145,(R (R Z3236 u59 59) u64 64),Z4015⟩,⟨Z1217,Z2385,Z3575,Z4107⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2678,Z3861⟩,⟨(R u7 Z710 7),(R u37 Z1907 37),(R Z2906 u128 128),Z3959⟩,⟨(R Z995 u28 28),(R Z2217 u123 123),Z3327,Z4048⟩,⟨(R (R Z1363 u28 28) u59 59),Z2427,Z3651,Z4123⟩⟩,⟨⟨(R u71 Z367 71),Z1724,(R u37 Z2703 37),Z3886⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z3976 u14 14) u56 56)⟩,⟨Z1083,Z2265,Z3390,Z4064⟩,⟨(R u94 Z1475 94),(R Z2482 u128 128),Z3707,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4159 u60 60),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1557,(R Z2566 u58 58),Z3762⟩,⟨Z493,Z1814,Z2791,Z3929⟩,⟨Z868,(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64),Z4000⟩,⟨(R u71 Z1174 71),Z2340,Z3514,Z4093⟩⟩,⟨⟨Z184,Z1589,Z2633,Z3816⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u37 Z1879 37),Z2841,Z3947⟩,⟨Z952,(R Z2164 u122 122),Z3257,Z4036⟩,⟨Z1225,Z2392,Z3589,(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1634 94),Z2682,Z3874⟩,⟨(R u7 Z722 7),(R u37 Z1912 37),(R Z2911 u128 128),(R Z3964 u14 14)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z2222 u123 123),Z3335,Z4052⟩,⟨Z1384,Z2435,Z3656,(R Z4127 u60 60)⟩⟩,⟨⟨(R u1 Z401 1),Z1732,(R u37 Z2716 37),(R Z3898 u14 14)⟩,⟨Z778,Z2011,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3980⟩,⟨(R u94 Z1116 94),Z2269,Z3432,Z4071⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z2486 u128 128),Z3715,(R Z4143 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u94 (R u90 Z1538 90) 94),(R u57 Z2497 57),Z3722⟩,⟨(R u90 (R u74 Z472 74) 90),Z1755,Z2748,Z3910⟩,⟨Z799,Z2051,(R u57 Z3112 57),Z3988⟩,⟨(R u7 Z1139 7),(R u37 Z2278 37),Z3439,(R Z4076 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4164 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1563,(R (R Z2592 u82 82) u122 122),Z3778⟩,⟨Z503,Z1831,Z2804,Z3935⟩,⟨Z917,Z2112,(R u94 Z3193 94),Z4008⟩,⟨Z1193,Z2359,Z3528,Z4099⟩⟩,⟨⟨Z190,Z1597,Z2647,Z3830⟩,⟨Z579,(R u101 Z1892 101),Z2886,Z3952⟩,⟨Z970,(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123),Z4041⟩,⟨(R u57 Z1248 57),Z2408,Z3615,Z4116⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1678 1) 37),Z2688,Z3879⟩,⟨(R u71 Z740 71),(R u101 Z1939 101),(R u57 Z2927 57),(R Z3969 u14 14)⟩,⟨Z1032,Z2257,Z3373,Z4057⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3665,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u90 Z1545 90) 94),(R u121 Z2523 121),Z3754⟩,⟨(R u74 Z479 74),Z1765,Z2770,Z3920⟩,⟨Z811,Z2056,(R u121 Z3132 121),Z3992⟩,⟨Z1151,(R u101 Z2304 101),Z3449,Z4080⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1569,(R Z2615 u59 59),Z3784⟩,⟨Z535,(R Z1844 u44 44),Z2821,(R Z3939 u14 14)⟩,⟨Z924,(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4012⟩,⟨Z1212,Z2380,Z3545,Z4104⟩⟩,⟨⟨Z289,Z1606,Z2663,Z3839⟩,⟨(R u94 (R u74 Z690 74) 94),(R u101 (R Z1904 u69 69) 101),Z2897,(R Z3956 u56 56)⟩,⟨(R Z992 u28 28),Z2200,Z3321,Z4045⟩,⟨(R u57 Z1254 57),Z2415,Z3620,Z4120⟩⟩,⟨⟨(R u7 Z344 7),(R u101 (R u65 Z1704 65) 101),Z2693,Z3883⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121),(R Z3973 u14 14)⟩,⟨(R Z1072 u69 69),Z2262,Z3385,(R Z4061 u56 56)⟩,⟨(R Z1470 u30 30),Z2470,Z3689,(R Z4136 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4156,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1554,(R Z2562 u58 58),Z3759⟩,⟨(R u90 (R u74 Z485 74) 90),Z1791,Z2780,Z3925⟩,⟨(R u65 Z853 65),(R u57 Z2067 57),(R u121 Z3144 121),(R Z3996 u60 60)⟩,⟨(R u71 Z1167 71),Z2330,Z3508,Z4089⟩⟩,⟨⟨Z159,Z1585,(R Z2620 u59 59),Z3791⟩,⟨Z546,Z1869,(R Z2831 u56 56),Z3944⟩,⟨Z943,(R u74 Z2147 74),Z3251,Z4016⟩,⟨Z1221,Z2386,Z3577,Z4108⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2679,Z3866⟩,⟨(R u7 Z714 7),(R u37 Z1908 37),(R Z2907 u128 128),(R Z3960 u14 14)⟩,⟨(R Z996 u28 28),(R Z2219 u123 123),Z3328,Z4049⟩,⟨(R (R Z1364 u28 28) u59 59),Z2430,Z3652,(R Z4124 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z1726,(R u37 Z2706 37),Z3895⟩,⟨Z768,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R (R Z3977 u14 14) u60 60)⟩,⟨(R Z1098 u30 30),Z2266,Z3424,Z4067⟩,⟨(R Z1499 u89 89),Z2483,Z3708,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1558,(R Z2567 u58 58),Z3763⟩,⟨Z496,Z1817,Z2792,(R Z3931 u56 56)⟩,⟨Z871,(R u121 Z2093 121),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4001⟩,⟨(R u71 Z1175 71),Z2341,Z3515,(R Z4095 u56 56)⟩⟩,⟨⟨Z186,Z1590,(R Z2641 u123 123),Z3820⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 Z1880 37),Z2850,Z3948⟩,⟨Z958,Z2170,(R (R Z3258 u123 123) u128 128),Z4037⟩,⟨Z1226,Z2394,Z3591,Z4112⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1657 u92 92) u128 128),Z2684,Z3875⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),(R u57 Z2923 57),(R Z3965 u14 14)⟩,⟨(R Z1021 u92 92),Z2250,Z3337,Z4053⟩,⟨(R (R Z1388 u89 89) u92 92),Z2437,Z3658,Z4128⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1735,(R u37 Z2719 37),Z3905⟩,⟨(R Z780 u14 14),Z2022,Z3105,Z3982⟩,⟨(R Z1125 u82 82),Z2270,Z3433,Z4072⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z2487 u128 128),Z3716,(R Z4144 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4149 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u94 (R u90 Z1539 90) 94),(R u57 Z2499 57),Z3724⟩,⟨(R u90 (R u74 Z476 74) 90),Z1758,Z2753,Z3914⟩,⟨Z801,Z2053,(R u57 Z3116 57),Z3989⟩,⟨(R u7 Z1145 7),(R u37 Z2285 37),Z3443,Z4077⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4165 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1564,(R (R Z2593 u82 82) u122 122),Z3780⟩,⟨Z515,(R Z1839 u44 44),Z2806,Z3936⟩,⟨Z919,Z2117,(R (R Z3205 u122 122) u128 128),Z4009⟩,⟨Z1196,Z2367,Z3530,Z4100⟩⟩,⟨⟨Z191,Z1598,Z2650,Z3833⟩,⟨Z590,(R u101 Z1895 101),Z2888,Z3953⟩,⟨Z971,(R (R Z2194 u44 44) u59 59),Z3318,Z4042⟩,⟨(R u57 Z1250 57),Z2409,Z3616,Z4117⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R u65 Z1692 65) 101),Z2690,Z3880⟩,⟨(R u71 Z742 71),(R u101 Z1941 101),(R u57 Z2928 57),(R Z3970 u14 14)⟩,⟨(R Z1046 u5 5),Z2258,Z3375,Z4058⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z2460 u44 44) u64 64),Z3666,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 Z1546 94),(R u121 Z2525 121),Z3756⟩,⟨(R u90 (R u74 Z480 74) 90),Z1773,Z2771,Z3922⟩,⟨(R u1 Z814 1),Z2057,(R u121 Z3138 121),Z3993⟩,⟨(R u71 Z1161 71),(R u101 Z2316 101),Z3469,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1580,(R Z2616 u59 59),Z3786⟩,⟨Z538,Z1849,Z2824,Z3940⟩,⟨Z926,(R (R Z2142 u10 10) u58 58),(R (R Z3233 u59 59) u64 64),(R Z4013 u56 56)⟩,⟨Z1213,Z2382,Z3572,Z4105⟩⟩,⟨⟨(R u7 Z306 7),Z1614,Z2674,Z3841⟩,⟨(R u94 (R u74 Z695 74) 94),Z1905,Z2898,(R Z3957 u60 60)⟩,⟨Z993,Z2201,Z3322,(R Z4046 u56 56)⟩,⟨Z1341,Z2418,Z3635,Z4121⟩⟩,⟨⟨(R u71 Z365 71),Z1712,Z2696,Z3884⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),(R Z3974 u14 14)⟩,⟨Z1076,Z2263,Z3386,(R Z4062 u60 60)⟩,⟨(R Z1471 u30 30),Z2474,Z3690,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1555,(R Z2563 u58 58),Z3760⟩,⟨(R u90 (R u74 Z486 74) 90),Z1799,Z2783,Z3926⟩,⟨(R (R Z859 u82 82) u89 89),(R u57 Z2070 57),(R u121 Z3150 121),Z3997⟩,⟨(R u71 Z1169 71),Z2332,Z3509,Z4090⟩⟩,⟨⟨Z160,Z1586,Z2626,Z3792⟩,⟨Z551,(R u37 Z1873 37),Z2834,Z3945⟩,⟨Z945,(R u74 Z2156 74),Z3252,Z4034⟩,⟨Z1223,Z2388,Z3578,Z4109⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1631 u28 28) u64 64),Z2680,Z3868⟩,⟨(R u7 Z716 7),(R u37 Z1910 37),(R Z2909 u128 128),(R Z3961 u14 14)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z2220 u123 123),Z3331,Z4050⟩,⟨(R (R Z1365 u28 28) u59 59),Z2432,Z3653,(R Z4125 u56 56)⟩⟩,⟨⟨Z386,Z1727,(R u37 Z2710 37),Z3896⟩,⟨Z775,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z3978 u14 14)⟩,⟨(R Z1100 u30 30),Z2267,Z3425,Z4069⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z2484 u128 128),Z3710,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4161,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1559,(R Z2588 u122 122),Z3764⟩,⟨Z497,Z1818,Z2795,(R Z3932 u56 56)⟩,⟨Z876,(R u121 Z2096 121),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4002⟩,⟨Z1182,Z2343,Z3519,(R Z4096 u56 56)⟩⟩,⟨⟨Z187,Z1592,(R Z2642 u123 123),Z3823⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u37 Z1885 37),Z2855,Z3949⟩,⟨Z961,Z2188,(R (R Z3259 u123 123) u128 128),Z4038⟩,⟨Z1227,Z2401,Z3593,Z4113⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u1 Z1666 1) 37),Z2685,Z3876⟩,⟨(R u7 Z725 7),(R u101 Z1933 101),(R u57 Z2924 57),(R Z3966 u14 14)⟩,⟨(R (R Z1022 u82 82) u92 92),Z2252,Z3339,Z4054⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2439,Z3660,Z4129⟩⟩,⟨⟨(R u65 Z424 65),Z1750,Z2722,Z3906⟩,⟨Z788,Z2029,(R u57 Z3106 57),Z3983⟩,⟨Z1129,Z2271,Z3434,Z4073⟩,⟨(R u94 Z1534 94),Z2488,Z3718,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4150 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 (R u90 Z1543 90) 94),(R u121 Z2516 121),Z3752⟩,⟨(R u74 Z477 74),Z1760,Z2758,Z3915⟩,⟨Z803,Z2054,(R u57 Z3118 57),Z3990⟩,⟨(R u7 Z1148 7),(R u37 Z2287 37),Z3445,Z4078⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4166 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1565,Z2594,Z3782⟩,⟨Z519,(R Z1842 u44 44),Z2817,Z3937⟩,⟨Z921,(R (R Z2138 u44 44) u58 58),Z3211,Z4010⟩,⟨Z1199,Z2369,Z3534,Z4101⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1600,Z2651,Z3835⟩,⟨(R Z597 u92 92),(R u101 Z1896 101),Z2891,Z3954⟩,⟨Z973,(R (R Z2195 u44 44) u59 59),Z3319,Z4043⟩,⟨(R u57 Z1251 57),Z2411,Z3618,Z4118⟩⟩,⟨⟨(R u7 Z342 7),(R u101 (R u65 Z1698 65) 101),Z2691,Z3881⟩,⟨(R u71 Z745 71),Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3971 u14 14)⟩,⟨(R Z1049 u5 5),Z2259,Z3382,Z4059⟩,⟨Z1447,(R (R Z2461 u44 44) u64 64),Z3668,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4154 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 Z1550 94),(R u121 Z2529 121),Z3757⟩,⟨(R u90 (R u74 Z482 74) 90),Z1787,Z2773,Z3923⟩,⟨(R u1 Z823 1),Z2059,(R u121 Z3142 121),Z3994⟩,⟨(R u71 Z1163 71),Z2325,Z3501,Z4087⟩⟩,⟨⟨Z155,Z1583,(R Z2618 u59 59),Z3787⟩,⟨Z540,Z1850,(R Z2829 u56 56),Z3941⟩,⟨Z938,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R Z4014 u60 60)⟩,⟨Z1215,Z2383,Z3574,Z4106⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1627 u28 28) u30 30),Z2675,Z3854⟩,⟨(R u7 Z707 7),(R u37 Z1906 37),Z2904,Z3958⟩,⟨(R Z994 u28 28),Z2203,Z3324,(R Z4047 u60 60)⟩,⟨Z1358,Z2420,Z3645,Z4122⟩⟩,⟨⟨(R u71 Z366 71),Z1723,Z2700,Z3885⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3975 u14 14)⟩,⟨Z1080,Z2264,Z3388,Z4063⟩,⟨Z1473,Z2479,Z3696,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4158 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1556,(R Z2565 u58 58),Z3761⟩,⟨(R u74 Z488 74),Z1813,Z2790,Z3927⟩,⟨Z865,(R u57 Z2074 57),Z3158,Z3998⟩,⟨(R u71 Z1172 71),Z2335,Z3510,Z4091⟩⟩,⟨⟨Z161,Z1588,Z2627,Z3801⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u37 Z1875 37),Z2837,Z3946⟩,⟨Z948,(R u74 Z2158 74),Z3253,Z4035⟩,⟨Z1224,Z2389,Z3579,(R Z4110 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2681,Z3873⟩,⟨(R u7 Z720 7),(R u37 Z1911 37),(R Z2910 u128 128),(R Z3963 u14 14)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z2221 u123 123),Z3333,Z4051⟩,⟨(R (R Z1366 u28 28) u59 59),Z2434,Z3654,(R Z4126 u60 60)⟩⟩,⟨⟨(R u1 Z398 1),Z1728,(R u37 Z2712 37),(R Z3897 u14 14)⟩,⟨Z777,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3979 u14 14)⟩,⟨(R Z1102 u30 30),Z2268,Z3427,Z4070⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z2485 u128 128),Z3712,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4162 u56 56) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1560,(R (R Z2589 u82 82) u122 122),Z3775⟩,⟨Z499,Z1819,Z2797,(R Z3933 u60 60)⟩,⟨Z877,(R u121 Z2102 121),(R (R Z3183 u30 30) u58 58),Z4005⟩,⟨Z1184,Z2346,Z3524,(R Z4097 u60 60)⟩⟩,⟨⟨Z188,Z1594,(R Z2644 u123 123),Z3824⟩,⟨(R u74 Z576 74),(R u37 (R Z1888 u5 5) 37),Z2856,Z3950⟩,⟨Z964,(R (R Z2191 u44 44) u59 59),(R (R Z3260 u123 123) u128 128),Z4039⟩,⟨Z1228,Z2404,Z3613,Z4114⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u1 Z1672 1) 37),Z2686,Z3877⟩,⟨(R u71 Z736 71),(R u101 Z1934 101),(R u57 Z2925 57),(R Z3967 u14 14)⟩,⟨Z1025,Z2254,Z3341,Z4055⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2444,Z3661,Z4130⟩⟩,⟨⟨(R u74 Z467 74),Z1751,(R u101 Z2729 101),Z3907⟩,⟨Z790,(R Z2034 u56 56),(R u57 Z3110 57),Z3984⟩,⟨(R u7 Z1135 7),Z2273,Z3436,Z4074⟩,⟨(R u94 Z1536 94),(R u57 Z2490 57),Z3719,Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374476 ok2374476)
