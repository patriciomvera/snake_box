import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2487148 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (lf 35736342700049) (lf 140200551866551) (lf 13060772241828668530722)) (node (node (lf 1140957193) (lf 3424599) (lf 1140957193) (lf 1140957193)) (lf 127555161342088) (lf 119310502125705) (lf 7449960491)) (node (node (lf 6641530511650192507012) (lf 105563317338136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702701) (lf 1531274456545771588) (lf 2023635)) (node (lf 120409073885339) (lf 1531963) (lf 68725987057749) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (lf 106113677861009) (lf 12953575585) (lf 59930162274341)) (node (node (lf 14027071633) (lf 3473761) (lf 14027071633) (lf 14027071633)) (lf 129205167022243) (lf 1679437) (lf 16980484331)) (node (node (lf 100615582834835) (lf 1638472) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 1540282755446358086) (lf 8523849851)) (node (lf 10478164982626875768844) (lf 9224227823600260169882) (lf 139103322218709) (lf 3522821))) (node (node (node (lf 9731907717) (lf 3547567) (lf 9731907717) (lf 9731907717)) (lf 12013854883) (lf 112713432342661) (lf 61029808365607)) (node (node (lf 46730922074131) (lf 3539303) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786243596) (lf 1712209) (lf 69826438324327)) (node (lf 10330320810210796666888) (lf 12550824083) (lf 123709622509769) (lf 9372081034554964132026)) (node (lf 2214846487) (lf 139100905971869) (lf 69825364418591) (lf 3195157))) (node (node (node (lf 9887797121270329483268) (lf 3490125) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1324114368627269666) (lf 127008023060679) (lf 57731273498697)) (node (node (lf 86321931657363) (lf 3391869) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 5839167571) (lf 1958065)) (node (lf 972865490711134344) (lf 1396149973036711974) (lf 6107586587) (lf 69826438225983)) (node (lf 14966579355) (lf 34638576148527) (lf 12986944728738600452128) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (lf 87045020344130017658339344) (lf 140200551833759) (lf 15772475619)) (node (node (lf 3288473609) (lf 3359067) (lf 3288473609) (lf 3288473609)) (lf 32438613270563) (lf 128107668971721) (lf 15772442795)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 1531274456545656852) (lf 2056371)) (node (lf 120409073868947) (lf 11585104751532957843482) (lf 68725987057693) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773784) (lf 55530505183301) (lf 13134568224772871192612)) (node (node (lf 1812111379) (lf 3342691) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 6241755205) (lf 16980484325)) (node (node (lf 118209782161559) (lf 138552827412566) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 12617996332616565440534) (lf 8523833451)) (node (lf 86322065875085) (lf 103916399665325) (lf 121510330736797) (lf 3326217))) (node (node (node (lf 13490004101) (lf 3260743) (lf 13490004101) (lf 13490004101)) (lf 55528357404707) (lf 125908377247941) (lf 13208337187768711561254)) (node (node (lf 15944596496389) (lf 3309935) (lf 15944596496389) (lf 15944596496389)) (lf 130304007577741) (lf 1513254010118275088) (lf 1648386740300103726)) (node (lf 84122774184073) (lf 169328347856932) (lf 123709622493337) (lf 208915598884972)) (node (lf 4228112411) (lf 9298023808194401632412) (lf 12913288357382577635358) (lf 3277079))) (node (node (node (lf 95118293049477) (lf 3342673) (lf 95118293049477) (lf 95118293049477)) (lf 15503515811) (lf 1646665) (lf 15638257865)) (node (node (lf 117108525670547) (lf 3506557) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 5839151123) (lf 1908913)) (node (lf 32437673631771) (lf 11437260579116744491030) (lf 16846135515) (lf 1720444884026638398)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 1585320401323032608) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (lf 123705863954589) (lf 35738356162593) (lf 1876069)) (node (node (lf 5436219409) (lf 3211615) (lf 5436219409) (lf 5436219409)) (lf 10994736874783114616866) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 47830836387863) (lf 105564659515436) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 121510330671253) (lf 1126035161941164210)) (node (lf 1286173) (lf 105015911211163) (lf 68725718491165) (lf 3293443))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (lf 1335331) (lf 55531042086981) (lf 129757943210210)) (node (node (lf 82814444134824463330082835) (lf 3457381) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926403964965) (lf 7315496973) (lf 16980484269)) (node (node (lf 819742003801809042) (lf 2064508) (lf 819742003801809042) (lf 819742003801809042)) (lf 12282405043) (lf 8191327264458147414166) (lf 16980599019)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 9298167940976811278492) (lf 3211535))) (node (node (node (lf 13490135177) (lf 3457353) (lf 13490135177) (lf 13490135177)) (lf 55528357404677) (lf 1026937276964864197) (lf 131407143297191)) (node (node (lf 46730922074117) (lf 3391859) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486540) (lf 15101206733) (lf 16040911023)) (node (lf 119307280507017) (lf 169328347742228) (lf 1008925627905638552) (lf 16980599021)) (node (lf 6375858207) (lf 35738356244527) (lf 140202699612375) (lf 3424537))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (lf 127005875298467) (lf 57729796874311) (lf 1908965)) (node (node (lf 117108525703317) (lf 3408255) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 14295916691) (lf 1007699)) (node (lf 10404368998033204142098) (lf 135802505322663) (lf 1810525) (lf 17114833089)) (node (lf 35736342749209) (lf 106115691405495) (lf 8302034753247350751392) (lf 3457315)))) (node (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (lf 106113677893785) (lf 1441187619047604256) (lf 55531981545509)) (node (node (lf 10805715081) (lf 3342687) (lf 10805715081) (lf 10805715081)) (lf 102815948431523) (lf 1794253) (lf 59930162339885)) (node (node (lf 10256632915856673923090) (lf 1490998) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1581233) (lf 990909030104334484) (lf 16577781975)) (node (lf 85837127537679366701088780) (lf 9224227824150620029098) (lf 139103053766869) (lf 3424517))) (node (node (node (lf 40133852274697) (lf 3440961) (lf 40133852274697) (lf 40133852274697)) (lf 2886000675) (lf 11953940561512800755716) (lf 129757943210180)) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11068262641749675245580) (lf 15906480325) (lf 130307497500845)) (node (lf 18143619768341) (lf 12550856883) (lf 9076798001593970114710) (lf 17114816731)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 69825498701911) (lf 3326223))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (lf 30239724199971) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 14027399313) (lf 1958125)) (node (lf 720660063086346376) (lf 12148162708) (lf 6376104027) (lf 139104127525053)) (node (lf 12819112095) (lf 35738356211743) (lf 1144037465621446814) (lf 3195163))) (node (node (node (lf 1433745) (lf 3490133) (lf 1433745) (lf 1433745)) (lf 11812520072) (lf 57729796874249) (lf 7449976939)) (node (node (lf 99516339626117) (lf 3539327) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 1744981) (lf 679987)) (node (lf 102815008792731) (lf 1107989974220161174) (lf 68725718605909) (lf 2072801)) (node (lf 53328528777241) (lf 106115691372703) (lf 6778806307) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (lf 53328528744465) (lf 140200551866543) (lf 15504023779)) (node (node (lf 2214731789) (lf 3473751) (lf 2214731789) (lf 2214731789)) (lf 15570698376) (lf 128107132035269) (lf 15906726115)) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783085) (lf 1531274456545771540) (lf 2023603)) (node (lf 102815008776339) (lf 34638576050203) (lf 53332555767837) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3473719) (lf 4630814725) (lf 4630814725)) (lf 123705863905425) (lf 869299194305052832) (lf 13134568226422340206660)) (node (node (lf 7674638256168252833928) (lf 3490145) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 5436448837) (lf 15906726061)) (node (node (lf 118207768879251) (lf 1736788) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 1540282755446358038) (lf 8389615723)) (node (lf 88521223397525) (lf 106115557187765) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 3178821) (lf 110510650499205) (lf 110510650499205)) (lf 15235113123) (lf 125908377215173) (lf 61029808136231)) (node (node (lf 29139004465171) (lf 3309933) (lf 29139004465171) (lf 29139004465171)) (lf 130304812884139) (lf 53331750395977) (lf 69826438324271)) (node (lf 1261025489527685140) (lf 6863008549520194945170) (lf 123709622509721) (lf 2072701)) (node (lf 4228128799) (lf 139100905906333) (lf 12913153249393756520478) (lf 3227925))) (node (node (node (lf 95117487743109) (lf 3178833) (lf 95117487743109) (lf 95117487743109)) (lf 1324114369164197927) (lf 14362935495) (lf 15638257893)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 6107603027) (lf 1941737)) (node (lf 972865490711117960) (lf 1396149973036711958) (lf 104576584825608357357961242) (lf 1720444884832075870)) (node (lf 12819095703) (lf 34638576148511) (lf 1585320401457348640) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (lf 87046200935750735069642768) (lf 9371810785588751483038) (lf 15504007331)) (node (node (lf 5435957257) (lf 3490139) (lf 5435957257) (lf 5435957257)) (lf 58826892337187) (lf 8560262142083443769540) (lf 9224444023324234498218)) (node (node (lf 30238247673875) (lf 1277980) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 119311307530437) (lf 1859795)) (node (lf 837756402579759250) (lf 11585104749883086422042) (lf 68725718556749) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624773776) (lf 55531042054213) (lf 13134568226422339960868)) (node (node (lf 5570207763) (lf 3375461) (lf 5570207763) (lf 5570207763)) (lf 26941055131685) (lf 7315497029) (lf 15906676941)) (node (node (lf 100615985488019) (lf 1835104) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 122610110881943) (lf 8523833435)) (node (lf 121506572230805) (lf 103916399665309) (lf 139103053717661) (lf 3178765))) (node (node (node (lf 10268844169) (lf 3375433) (lf 10268844169) (lf 10268844169)) (lf 55528894275619) (lf 117111747289221) (lf 13208364209916567142438)) (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (lf 846773498580123788) (lf 1513262256791060496) (lf 16040943847)) (node (lf 119307280507029) (lf 169328347856916) (lf 119311307448473) (lf 208915598884956)) (node (lf 6375596059) (lf 9298010295745849426076) (lf 123710025195735) (lf 3326231))) (node (node (node (lf 112711552966797) (lf 3227987) (lf 112711552966797) (lf 112711552966797)) (lf 12282355879) (lf 44535120453701) (lf 1908967)) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 12470404365078758055954) (lf 1712305)) (node (lf 32437539397651) (lf 105015642841255) (lf 14832853147) (lf 17114718431)) (node (lf 1318945) (lf 69823216672815) (lf 15101305049) (lf 3522847)))) (node (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (lf 106113677910169) (lf 175926223028272) (lf 57731139264549)) (node (node (lf 82209907429036952849055752) (lf 3244383) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10994736881380318601250) (lf 8560262142083443753096) (lf 68726792478765)) (node (node (lf 47832447000599) (lf 1409068) (lf 47832447000599) (lf 47832447000599)) (lf 12953460909) (lf 990910679573217476) (lf 17114783975)) (node (lf 51129237069845) (lf 102816351084699) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 13745036271621) (lf 3350935) (lf 13745036271621) (lf 13745036271621)) (lf 2617548835) (lf 46734412128261) (lf 1062977070778040516)) (node (node (lf 10134659219) (lf 3506533) (lf 10134659219) (lf 10134659219)) (lf 26941055082509) (lf 100344827939109294114897932) (lf 15906480301)) (node (node (lf 963857191877664914) (lf 2080894) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550840499) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 1826911) (lf 3244303))) (node (node (node (lf 900803498022609028) (lf 3490121) (lf 900803498022609028) (lf 900803498022609028)) (lf 55528894275589) (lf 954875284611965060) (lf 9076870068535266394310)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 1062952877763674252) (lf 123709085556881) (lf 17114718383)) (node (lf 88520954912905) (lf 103915996995733) (lf 1008925627905540248) (lf 139105067049149)) (node (lf 86441664369572614550798358) (lf 35738356244511) (lf 140202699612319) (lf 3490073))) (node (node (node (lf 385055) (lf 3391829) (lf 385055) (lf 385055)) (lf 127005875364007) (lf 44535120453641) (lf 15638241481)) (node (node (lf 99516071190661) (lf 3441023) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 14698602707) (lf 1007667)) (node (lf 10404369013426501156891) (lf 135801968320663) (lf 53332555817045) (lf 2089185)) (node (lf 53328528793625) (lf 106115691405487) (lf 1859683) (lf 3522851)))) (node (node (node (node (lf 2483134469) (lf 3522869) (lf 2483134469) (lf 2483134469)) (lf 123705863938201) (lf 175926222913568) (lf 59930430971973)) (node (node (lf 11879456905) (lf 3375457) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 1925325) (lf 68726792233005)) (node (node (lf 10256777031044749778962) (lf 138550679928886) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1450129) (lf 990910679573102740) (lf 16577781943)) (node (lf 10478164982626875818004) (lf 9224227824150620029082) (lf 121510733455517) (lf 3449251))) (node (node (node (lf 1188963496839159812) (lf 3473729) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 6644097059) (lf 11953940565911115702276) (lf 1892455)) (node (node (lf 1220629) (lf 3424615) (lf 1220629) (lf 1220629)) (lf 11068532859376786292772) (lf 13758931085) (lf 139104127393965)) (node (lf 13745439023113) (lf 12282388643) (lf 123709622509781) (lf 17114816699)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 53332690001951) (lf 3457297))) (node (node (node (lf 24740957888517) (lf 3260747) (lf 24740957888517) (lf 24740957888517)) (lf 56628540137507) (lf 56630687899719) (lf 9076870068535266164902)) (node (node (lf 46732801122309) (lf 3187075) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 15101206673) (lf 16040960177)) (node (lf 7969714099905612644488) (lf 103366241173652) (lf 6241869907) (lf 1139548160517701820)) (node (lf 14966595743) (lf 69823350956087) (lf 1843297) (lf 3244315))) (node (node (node (lf 1433759) (lf 3539285) (lf 1433759) (lf 1433759)) (lf 15570698406) (lf 12101532530700077023300) (lf 7315742819)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622125) (lf 51132995625029) (lf 1666398938913718322)) (node (lf 120407194837147) (lf 1107986125593821334) (lf 51133398294557) (lf 2072769)) (node (lf 35736342732817) (lf 140200686117047) (lf 7181492323) (lf 3260711))))) (node (node (node (node (node (lf 286739) (lf 3391789) (lf 286739) (lf 286739)) (lf 53330676293657) (lf 140200551866527) (lf 15772459235)) (node (node (lf 3288473613) (lf 3490135) (lf 3288473613) (lf 3288473613)) (lf 1400875) (lf 128107668906181) (lf 15906726059)) (node (node (lf 7822230220957885309074) (lf 1245208) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460911) (lf 1531270608053633044) (lf 2056419)) (node (lf 120407194820755) (lf 11585104751532957909034) (lf 68725987057741) (lf 3195139))) (node (node (node (lf 78582687194285503361908741) (lf 3506487) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454617) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (lf 1053944579064430763) (lf 6241787981) (lf 139104127639781)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 1540278906820018198) (lf 8389615707)) (node (lf 88521223397517) (lf 106115557187757) (lf 123709890863261) (lf 3383707))) (node (node (node (lf 10268778629) (lf 3227973) (lf 10268778629) (lf 10268778629)) (lf 1017911383730471075) (lf 117111478853765) (lf 13208364209916567371846)) (node (node (lf 46731190509587) (lf 3211631) (lf 46731190509587) (lf 46731190509587)) (lf 130303739125901) (lf 53331750395921) (lf 69826438291503)) (node (lf 1261025489527685128) (lf 1482805) (lf 119311441666201) (lf 68727732019293)) (node (lf 6375612447) (lf 7084401006900703232156) (lf 12913288357932669026334) (lf 3211543))) (node (node (node (lf 112709673787525) (lf 3211601) (lf 112709673787525) (lf 112709673787525)) (lf 11745419427) (lf 15436677319) (lf 128108608659657)) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 5704933395) (lf 15906709713)) (node (lf 1269787) (lf 1396146124410372118) (lf 14967087323) (lf 1720444884832075838)) (node (lf 14966579351) (lf 69823216705591) (lf 12986944728738600452128) (lf 3473693)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 88521357631641) (lf 9371810785588483047582) (lf 15772442787)) (node (node (lf 3288604689) (lf 3277149) (lf 3288604689) (lf 3288604689)) (lf 58827831877675) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 47830433718291) (lf 138548935098396) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 121510599237829) (lf 1859763)) (node (lf 981871590655615122) (lf 94905178124557991190806554) (lf 51132995575837) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3440955) (lf 13221666949) (lf 13221666949)) (lf 8265006124671624741008) (lf 46734143692805) (lf 130307766132963)) (node (node (lf 1812127763) (lf 3391845) (lf 1812127763) (lf 1812127763)) (lf 59926672416811) (lf 5167947789) (lf 15906676909)) (node (node (lf 118209782145171) (lf 1867876) (lf 118209782145171) (lf 118209782145171)) (lf 3959840803) (lf 119311441649815) (lf 8523833403)) (node (lf 121506572230797) (lf 139100906021045) (lf 139103053652125) (lf 3195149))) (node (node (node (lf 110511187435657) (lf 3408201) (lf 110511187435657) (lf 110511187435657)) (lf 29140078338053) (lf 125907840311429) (lf 13208364209366475784230)) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (lf 1062952877965025450) (lf 123709085556937) (lf 17114718443)) (node (lf 88520954929289) (lf 1387137825643986964) (lf 123709622395033) (lf 1711436586065690716)) (node (lf 4228112407) (lf 1564735) (lf 140202833862871) (lf 3375385))) (node (node (node (lf 918828891648401540) (lf 3277139) (lf 918828891648401540) (lf 918828891648401540)) (lf 15503581351) (lf 57729259987013) (lf 15638257865)) (node (node (lf 86321931657349) (lf 3359103) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 14430150867) (lf 1071986469257216176)) (node (lf 50031738724379) (lf 100617327796375) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 18144022470681) (lf 69823216672799) (lf 15101304993) (lf 3178785)))) (node (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (lf 123705863954585) (lf 175926223028256) (lf 59930162520133)) (node (node (lf 9731940489) (lf 3277151) (lf 9731940489) (lf 9731940489)) (lf 96218878664867) (lf 876635) (lf 68726792429645)) (node (node (lf 47832446984211) (lf 1474612) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 990910679573217428) (lf 17114783959)) (node (lf 51129505521685) (lf 138001260044443) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 3375425) (lf 40133315338245) (lf 40133315338245)) (lf 2885984291) (lf 55531042021381) (lf 127558718603460)) (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (lf 59926672416805) (lf 14027432133) (lf 139104127590605)) (node (lf 963870386419851410) (lf 12148170915) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 53332690034775) (lf 3260687))) (node (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (lf 10773348923200854310916) (lf 1026932878649892996) (lf 9076870068535266394278)) (node (node (lf 29139004465157) (lf 3539315) (lf 29139004465157) (lf 29139004465157)) (lf 1062952877965025420) (lf 14027432081) (lf 140203773452463)) (node (lf 119307280490633) (lf 12617949362) (lf 1008925627771322520) (lf 16980484317)) (node (lf 10805829787) (lf 69823350956091) (lf 140202699579551) (lf 3522841))) (node (node (node (lf 148437157003280) (lf 3424597) (lf 148437157003280) (lf 148437157003280)) (lf 1035927981531652258) (lf 44535120437257) (lf 1908937)) (node (node (lf 117108257235077) (lf 3473791) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 14430134419) (lf 811091)) (node (lf 10404369013426501148690) (lf 855784546461073558) (lf 68725987057755) (lf 2089153)) (node (lf 53330676293663) (lf 106115691405471) (lf 6913040483) (lf 3178789)))) (node (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (lf 106113677893777) (lf 12953575613) (lf 59930430971941)) (node (node (lf 14026940553) (lf 3408225) (lf 14026940553) (lf 14026940553)) (lf 102816082649251) (lf 1925339) (lf 13429720636300764741676)) (node (node (lf 10256777044239291965458) (lf 1523770) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1466419) (lf 1761367) (lf 16577650871)) (node (lf 10478164982626875817996) (lf 9224227824150619963546) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 1188989885118226436) (lf 3506497) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 87650737709102135901454371) (lf 117111747322053) (lf 61029942616135)) (node (node (lf 15944596496403) (lf 3457383) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786292748) (lf 15906611405) (lf 9298226494919463764140)) (node (lf 18143619768329) (lf 12282388627) (lf 119311441764553) (lf 16846250171)) (node (lf 1302559) (lf 103915996946589) (lf 69825498701855) (lf 3358995))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 42334217805837) (lf 42334217805837)) (lf 56628540203047) (lf 179226167279687) (lf 9076870067985174806694)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449485359) (lf 1008921229187940496) (lf 1958121)) (node (lf 972865490711134356) (lf 12617949332) (lf 6241869851) (lf 2089087)) (node (lf 10671579287) (lf 69823350956079) (lf 53332690051105) (lf 3277083))) (node (node (node (lf 11678236816) (lf 3359063) (lf 11678236816) (lf 11678236816)) (lf 127555161342088) (lf 12101424440460528091144) (lf 7315742763)) (node (node (lf 117110136348821) (lf 94568200896536) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605713) (lf 51132995624981) (lf 2056439)) (node (lf 102814874558611) (lf 1107989974220062870) (lf 68725718605853) (lf 1843393)) (node (lf 53328528777233) (lf 105015911309487) (lf 6913024035) (lf 3309863))))) (node (node (node (node (node (lf 141839281831940) (lf 3440941) (lf 141839281831940) (lf 141839281831940)) (lf 53330676293649) (lf 140200551833775) (lf 15369789603)) (node (node (lf 2214731785) (lf 3539287) (lf 2214731785) (lf 2214731785)) (lf 32438747504683) (lf 119310502109321) (lf 16040943787)) (node (node (lf 7822230220957885309060) (lf 138548666662936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450159) (lf 12544200348022960848916) (lf 2056403)) (node (lf 120409073901723) (lf 11585104751532957909018) (lf 53332555702301) (lf 3219847))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 46734412161093) (lf 13134550210374361710628)) (node (node (lf 1543675923) (lf 3539297) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 5436448781) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 1753174) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 1540282755446259734) (lf 8389615675)) (node (lf 121506840682651) (lf 106115557187741) (lf 139103053717709) (lf 3178761))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (lf 29140078338083) (lf 125907571875973) (lf 13208364209916567371814)) (node (node (lf 46732801122323) (lf 3285391) (lf 46732801122323) (lf 46732801122323)) (lf 130304812916909) (lf 53331750363153) (lf 1648378493627318318)) (node (lf 1261025489527668744) (lf 29140480991253) (lf 123709622493385) (lf 1711436586065690716)) (node (lf 2080595991) (lf 9298023808194401697948) (lf 12913288357932668993566) (lf 3227927))) (node (node (node (lf 95118293082253) (lf 3244369) (lf 95118293082253) (lf 95118293082253)) (lf 12282290339) (lf 15436792007) (lf 15638257893)) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 6107619411) (lf 1941681)) (node (lf 17044376608787) (lf 1396149973036613654) (lf 14832853203) (lf 1720444884831944766)) (node (lf 14966841503) (lf 69823216705583) (lf 1585320401457250336) (lf 3490077)))) (node (node (node (node (lf 10872832132) (lf 3309873) (lf 10872832132) (lf 10872832132)) (lf 106113677910173) (lf 1581121) (lf 1053968771944571042)) (node (node (lf 5436088337) (lf 3162463) (lf 5436088337) (lf 5436088337)) (lf 58827831861283) (lf 8560262138234951729288) (lf 68726792478821)) (node (node (lf 30238650343447) (lf 139648446742556) (lf 30238650343447) (lf 30238650343447)) (lf 1450157) (lf 119311307415701) (lf 1728691)) (node (lf 981886983952629915) (lf 105016045559979) (lf 68725718556701) (lf 3285391))) (node (node (node (lf 882786900221427845) (lf 3522875) (lf 882786900221427845) (lf 882786900221427845)) (lf 8265006124671490523280) (lf 55530236715013) (lf 1062977070778040516)) (node (node (lf 5570256915) (lf 3424613) (lf 5570256915) (lf 5570256915)) (lf 24741897609229) (lf 7315628109) (lf 16980484301)) (node (node (lf 118209782210711) (lf 1884262) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 9076798002144061571270) (lf 8255135803)) (node (lf 121508719763613) (lf 103916399599773) (lf 9298167940976811344076) (lf 3162383))) (node (node (node (lf 13490069641) (lf 3424585) (lf 13490069641) (lf 13490069641)) (lf 55528894341157) (lf 125908377182341) (lf 128108608413863)) (node (node (lf 29138736029701) (lf 3359091) (lf 29138736029701) (lf 29138736029701)) (lf 1062946280693907596) (lf 14027432137) (lf 17114718439)) (node (lf 119307817394327) (lf 1387137825643986964) (lf 1008925627905638600) (lf 208915598770268)) (node (lf 6375596055) (lf 35738356244535) (lf 123710025162911) (lf 3408153))) (node (node (node (lf 918828892453707908) (lf 3342675) (lf 918828892453707908) (lf 918828892453707908)) (lf 15503646887) (lf 40136939708425) (lf 15638241481)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 14698586323) (lf 1007715)) (node (lf 50031738707987) (lf 105015642742935) (lf 9224371956933029675162) (lf 2089213)) (node (lf 35736342749213) (lf 96114251522628260181950494) (lf 15101272225) (lf 3359011)))) (node (node (node (node (lf 2483101701) (lf 3473717) (lf 2483101701) (lf 2483101701)) (lf 88521223381137) (lf 1441187619047604256) (lf 59930162520101)) (node (node (lf 10805715085) (lf 3318163) (lf 10805715085) (lf 10805715085)) (lf 102816082665643) (lf 181426532859980) (lf 68726792429613)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 972894631594852500) (lf 17114783927)) (node (lf 10477894764999764770828) (lf 7010609527555859234970) (lf 123709890977949) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 3408193) (lf 40133852209157) (lf 40133852209157)) (lf 6644080675) (lf 11953868503918762827780) (lf 129757741859012)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 59926672416781) (lf 14832738501) (lf 139104127590573)) (node (lf 1253401) (lf 12148170899) (lf 9076798002144061472918) (lf 17114816747)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 69825498701915) (lf 3293455))) (node (node (node (lf 24740152582149) (lf 3195211) (lf 24740152582149) (lf 24740152582149)) (lf 1368103) (lf 1026937276964839556) (lf 8781695141208057757862)) (node (node (lf 46731190509573) (lf 3252619) (lf 46731190509573) (lf 46731190509573)) (lf 3288719403) (lf 15101206729) (lf 1144045712696983726)) (node (lf 119307817394313) (lf 103366241173652) (lf 1794139) (lf 16980353213)) (node (lf 10805829783) (lf 35738356211759) (lf 1144037465621479582) (lf 3162395))) (node (node (node (lf 1302673) (lf 3473749) (lf 1302673) (lf 1302673)) (lf 15637733513) (lf 57729259970569) (lf 1925227)) (node (node (lf 117110136316053) (lf 3506559) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 14698569875) (lf 811059)) (node (lf 87421711769747) (lf 1107989974220161190) (lf 53332555816989) (lf 17114603713)) (node (lf 35736342732825) (lf 106115691372719) (lf 7181475939) (lf 3211559)))) (node (node (node (node (lf 2483200005) (lf 3408183) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 12953575601) (lf 57731139018789)) (node (node (lf 11879587985) (lf 3440993) (lf 11879587985) (lf 11879587985)) (lf 129204361715875) (lf 15705260236) (lf 15906726117)) (node (node (lf 87421443301523) (lf 1572928) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 52232641470487) (lf 2056315)) (node (lf 10478164980977407000588) (lf 9224218816401005428890) (lf 123709890928845) (lf 3514795))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 84122371432581) (lf 84122371432581)) (lf 11476983971) (lf 125907840344261) (lf 61029942616103)) (node (node (lf 29138736029715) (lf 3506535) (lf 29138736029715) (lf 29138736029715)) (lf 11068532857727317475340) (lf 8707854109071898083468) (lf 1957999)) (node (lf 10330320810210796666888) (lf 12550824099) (lf 119311441764505) (lf 16846119099)) (node (lf 2214846491) (lf 139100905971885) (lf 69825364451415) (lf 3178773))) (node (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1324087980348203042) (lf 179227241136199) (lf 1908841)) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154468903) (lf 1728595) (lf 1958097)) (node (lf 972861642219094152) (lf 1499191) (lf 6376087579) (lf 69827243663455)) (node (lf 12819095707) (lf 69823350956063) (lf 1585320401457348688) (lf 3326235))) (node (node (node (lf 1187857) (lf 3408215) (lf 1187857) (lf 1187857)) (lf 15570616456) (lf 12101532526851584983048) (lf 7449960547)) (node (node (lf 117110136283269) (lf 102264782405656) (lf 117110136283269) (lf 117110136283269)) (lf 1369121227842879504) (lf 51132995510293) (lf 2023651)) (node (lf 120407060603027) (lf 9076653868811560468630) (lf 53332555767885) (lf 139654889996480)) (node (lf 53330676293661) (lf 105015911309471) (lf 7181459491) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p2487148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242c1a28a03123e26f433a8a311262163c0cc87e30f360a0c43a830511fa28e23cec79d121523f62a685090b0624aa112c0110062006400a8017006a08940c88a7311f923fe200837891fb042453f4225806a0894490480784d60ff41ba42258212021c01a807f002e005400c8013006200444038a7f02122454112854b02c2247c109807d060a23ee33a8282844b0424491891f044a28d2403c90b00020224043801500261e764b781968f2f152c078815a87071c2c28a400180662844008808715021e7447d89bd0112005c0098a871206000443988750f2e1e6c41b8807145a0eac1de83b711fe23f4480838305712a260738356950f03f41ac4a1180221e74540890b0fb303bc50847878abe15742f240018f3a00cc03880150032000450d811b0f8a1e1c3ec81710ac215742834a818f3a042401a8033002e005400c8031002229cc5404a858ece2a0e4e288de9503241453fc9211216247c48a821902c205644fd80e113ea003c43c879f10320d3418f8321123224741f88a4294fb09ac03e4a7b933a1412539c089010e005c00a8a7294f30a641664a77933a0d3a53ac2f100f929ce53389148fc3238c3f04a71941a0d42537c68d0dd929b6354863087070e0c20b4a6b8e2e10241bc479d8f3a00cc4824a6984de09fa515c3bf06a91e76515879d0112021c00b801514cf0d444e7c9cf102525be4b7841a9093231c4244a6581c60d62531c4610e3214d24e7c797139d29863908a5f8d2e1d224b2c9650c9128861e683a08f3b00d43ce8675124128662c78a058e4e1d2a4faca1b13dd1e76018879d13e30c3c14148098a0e1f96378874a8f3b00d449080110062004c00c8015010e04240b28089006601c400b800104fe1e743088913122a280c50c89bd13e224c41ac835501c60eb4007891d04d205b449785f513ea1a64348849710ae1e1c3e2811b0a3a13842338a230a9a28123cec913125a24545018a210c621a3435482c1126220242c7879d0fca068252ec6ff0c61296e1bc8a598dfa0e6a52bc3b506a9295646688e694a7110c31a4a5184ce0cec1bd4a4f863e0d32526c34d149725543134a4986620d5251aca3512550fd61fa807c948f0c2c1414a3b84d628ec1fb8a458e060df2521c26706760dd2520c8a511d128fe1768a3d83b201f251dc3f706e928e60b08a37842601f251ac58303421f8c3cd881510ea0d3c37c85068fd31e8c3f44a33919a2022515c03514562482518c3b906a924464888282945f0c1403e4a2b806228aa456c8e3115928ae33a8a2a945b26f41aa4a198d2e163c50c82c0940b1414502892a94570a0c18c891e94530cd41aa4a278f2e22742f44a2589de1452511c491091e12d422b4a218e161c34303800f01c602e2509c5831425287e3cd889e943b16240d049f98e16181c4fc8516943713842824a198342202446687e48b9b173438a8532942f1f1450ac8dd0fb120164718804942717a44e8c9d110e528464de835892230c3c18c8910940b160c5024a0f8ce609f2506c93b106d282e2a580e502bd28263858634940f1c243ad496f92de1f82502c8750f361f8c0d04a03922a27c44914a0186660d524ffc6730c7127f626b849093f7152c49149f981ca003a4fbc4f1017127d61608629100e22be46c88ae844b1534112816093e71e6c43a85088c7f18fc3b249f181ee152c0af49ef8a8a249a4f6c67304fd190632087648ff7097c3e488c70ff527264e4841293d7271444d462d8c5a1c424f4c70d0c69279e306871093cb0f943b349e380ea125c3d888dd10ad27861bb837b03c604ca285c70b0a1618d24efc5a30a2927762d0851493b725ac20d49d987b6258e4b1841293af20f4451c8a5114527562f189d391c22746471889c939f20dc20d49cd89da14d24e5c0eb001d27263b289ad935a23b245dc8d91175209e3d18826938f160c0ff85e2938b23bc47649c39176236447949c18e6a1c424dfc6030cce19524dec33713770cd400749b983ba02dc09849b78b72178a4dac8f31043236441049b38a4626c647989af91b222024d6c8ef106926ae3d1881a935313b429749a79026269647187ce93471a343a448cf8df61d2c46789a191de237a4cfc99f11ca1e6c40a88750692187c280499f8e961d3c379861d0c360d24280899d92ea20624cdc0e509e214524cbc635132e18c24ccc58f0e95265e25c8452932b088c03e49938f4a137c4c8c8cf0df5263e270858f0a05263603a803d0f5e236c3d3498b81fa0d6a4c4c06705a91ee603a87950f71261e2c485e2930b095c13c4983849e0d224c0c23f04e925fe18c827a92fb1ab4318497b863625e6025828092ef250447249758f3e21e24b9c321069525b6102896c92e325ac20a496f91c620da4b6c4150e9625ae41b896991c623824b3c25704f5259645588b791de22da4b1c36112c320d44afc8ef1039257646c883892b706840cd805b02d605a44acc00700ea1e1446e87b08f17001c3c4c78b0f11255e3128955902e254e46688b092a30c841a4494f863e0d224a6c31f069520fe3d1883e929704241b1494991c621ca4a3c007092e1e2446b8858928b02ec1ac494390720c7c1a489418f36205249fc0070f2a1e4a49ec7270e9124ee4718812843f01d417f87af11b62032108c21f042201f249cc66b04de0a0249bc5770b6a178a49ac4430a25) (q (ReplayFast.packedGroup 6 0x8be38c822e96c719d45b14b3d89de2cf2557c54b155d2b963538ae4900f0ce44034a97864e2a5a5e0c67113e127b602889ec959f10045e04981866a28aa343c2ef13010bce1798686835706ac5674bcb964e1d2a5e4c26f04f52f1e38c84610ca52f1627081130a452cb62308b2c97871f241cec39d00e92aae08d800715561f1229bc58f0a6d2f0638b873b0ed92efe30186308f0b1e140034bbd91da25ca5ddc04104f12ee641588e311e12ede2d9876c976b28140b288eb17670e1c417c841105d20a64778828947f027c51f49918c0e0912454c12d06f11e0600382550f02236c3fa479391de264200ac3150029180600386010f2620cc4544bb185320e625d7c73d07312eb608f84f701712eae212850097530c3403e4ba781b61e260b880070f121f6a42bc4970d8e215c46e88c4974b14cc3858654974701140b04ba18e3a04bc1bc4b1d963a0d2a5cfc74b173b25dc1a84b9b825214c2552c339075e2a925ccc339154b1cf414d8398902b2a9440a424184821c425cbc04b02b12e562e085bf13c52e4e12b82808fdb1fb403a446b8bbe11ac290420980ea08243f6c7af11b61fb25b7c719137d1ed635686388a6f03645b745318a621c0429b439d918e1ed21cbc39d0e120e5a5c8c5b916bd2a965528a048ad315a42b5839a971f013c0514b8d8e421d2a40dc841103625325c5c1230a652e2627085028c6712dc25e8632970f0de41bb812514f92e16135837696d71c845b54b83821205625c0c6bf0ec9159e2b385650a5d0fde1fc83f700f928be18b8a2e96ff101c204807c96fb012c0514b7b8ce2290634f86050c6121e643c8a410e9d2de63a58b778de214025bac4e10a492dce337862e96e3012413f4b6f96d60d2a5b6c1090a652dae40a8aa50e952da608485b30a651a1e34382a296cf0a641654b65853209125b1c31b009e0a025b0c4e70b6a14825afc7210ecd2d7603382170375287e46d8781000d211646b88449103178c50f8880944f14d429b84f30bad238651388e082a70264013815300a52d6e06c84e116b30d2c5abc99d0a052d5628c851b09da154a5a9c72716a316243a5485f90be125a4d3c9a7027d269619983a906b5204e0698581028e26944094b4f84ae0dfa5a6c14512ba106a5a5c0d3168b051c3e9cb450fa52d2618f8b4781a60d2a5a2c8a510320d2a5a1c31f06c92d062d58514967f14f428a4b3d8b3215ba59dc5a30a8e146a51ec37b06f20bd451e44818a66120429c487390e62ca259cc70f06b52cde1988358966b0d64387851696670edc1ae4b318de61bdc3a68b2f91621892596c051091d2cae2fd85fd128d2ca62c08502964f1bc42814b25821e042c4ac4b0388562c0a591c4e11643140c439c879114a23a43a54813902621cc58fc34d163b1be42814b1b8e9a20242814b19915e188a58bc11306c5278622d86488623099c4f0430386220c0c03e4a5583f217a2458ca5511611f5652087d28fa323643e847a38f461f523d8c7b100e920764d381468f4b20743d2883508292c5628c842508fd2c4e03582d29623132403a886311b61eba587c12301712c3635d8aea9617198c318485990b2125a584c1f708292c1e4d28872960b13842804b038bea188a580c1290a692bfe102814295f7036457d4afd8856286a57dc58315f310ac2844af7840a105257ac7050ce618c2579c12d06f52bc6069850495df04a41bc4aed829a09e2446c26706ed216e446878f892e1e3c42d4aeb80d60b52574c8a50fa52b9e223863492bb25743e84ae587620a6c1694ae3958a2b7a570c33106f52b7e13f86310c6a12e40148452932b08544ca4add82520dea56dc6030e321184332865895b32a143a44ad78c4a2b56377874893931bcc4e449d9863e2762569c20513b61d22564c59915912b46069835090fb23bc43e4acf816a15ac0c64831874628021f7c07507de1ed44638830959b076c565c09f00f91efe00380df0f02236c3df4ac989de1462563c6030886199431a4ac5889e18d2561c6cb0c12194a560c5cb09e614ba55fc12500f92af60f5841495770f6c20949a1934220a255cc977154d23b647688ef10212ade183807c956b1a7c559c6050c5d2ac607a8516955f011c222848e90ab10f428947838f06215424b4aad86c60d8408a825d04b62562555c8dd0f092aa6233866d08c52a9e3908748954b2364472422f88c2298c3858658845308a403b822e810f02240438418954719e433f862283c307842b685d6954313842914a9f88fe022c23d4a9d81a60d2c37c850495371cb41c24a998de61d9a4aac6ef0de6189c4aa834890eb1c9c1e7874b12d6105a404c8e50f3f236443a479b902a20643cd879f11ca21e44044a9787ca0d8a54ac6c10ec52a4e379874a946b28d403e8a9182f20ffc1cd4a35852e28d2547c4430c5d2a3627185790a0d2a2e382875a95031c741bc4a7f82fa27da53ac6070c6100060198001120929ce42b849694b70c9c1e7838694730ea41cd4a3587fa0e623f3c79f0fcd2846198835694071c5c1bc496f86420d3a480c403080a01f247ec299073d1f66078879d8b5613b428a4795867205e41ff8a5a87eb1f2c24b879510bd0fce1f983f4844b16e43b3419983aa00d61cd839f03b229d200ac30100f900060008089010e00d403f80150032004c0188011044a1f64084879d1242) (ReplayFast.packedGroup 6 0x337639589e299b703d428b802902bd33662cc851499af1cac3b14cd5888a2ac2669c113162e1be42914cd182260f6c6664ccf8dea18a2666caf7106a21f44e28ccb8a461bc41124cc98fa6050a663c1ff0bc925864b0886e998b28341a548bb9292140a083c645117e22ec42988f30a421bc46414105820a00240834cc3929221fa660c0d311b92c1e0fb8503160e050a65fc793102132f619a8310997707e40a14cb9896e18e2658c853117d2cd61ac8b35066e0cd46584cb78c06196265ac1090b66235a659c70f0a2929b63388a6c9963113c0074caf8fde2392656c3d9195707d420a4ca9863e034c59484cf933a0d2a25fc4cf097d2f3e0678a670836005c5e74ca385de328a653c25306992ec619f8bb0994b0d040be839a994303646504ca3847e0a8a55bc31b156d32861ed88dc993f0c7c1ed8362993b0ccc1d48354953b24ec4a48a9c99370cc41bb47ad8226050a030c19b0342072403087ad0f61326626b8492992f15243878c958b4603c428a48238fe6208a649c5130a2a00b422a4889911212dc5874c918de61d92139c3f706ee0de41398abe991f139c2748946991b0a841224c8b86760cf40074111822204344ac4c8986520cac3c24c87888618d4642c70b0a2d22064408bc493b7276c3a74c838b721d8a640c977069127ce066858f13e6286263fc6230dea140263ec60712f931ee1c380ad18f30e141c3867d02e21f7c42f4a5789c615e4639874a93d327a452b4c77825a13d45314c758b0225b64f9874683db05a40f6819a87c716044b643e187c60f843cc4c2b82da30aa4f9c9f311c931ce472879f0a0131c6272850498df128c42c4c6d8b662d7a635c1c1039e178a0dfc3d3037e1052634c8c50d8d319e19685f90fd5319619784e50fd506fe0df838698c70b7442b4c47864e043c6234c618dea192262fc8590bf21e2a62ec069037526264c48422918719e44f1485b87ca1d9234ec69d092e230a1c5c38b070a07240b846c38d861d922c9c85b0b25280e1fd8a0298b7071c1c34c598072051a62bc87d0a4926264c483f698ab05c41c34c5384021e62628c4a910bd313e0f88414989b1a041484c4b84621e2a624c06b097d210642188410b91311e1f18362988b16cc3b34c4387da0fac3d84c4191a2216261fc201028d30f60ff841498770b743b24c398ae6178a61bc4a509461422254c5030952141261acc2d0b8530ce2718792986307c41e98414985f07c40e78142985b138c2ac85029857138c2b985b70ac5306639681cf183130a60e181c50ecd309e39685bd18312a2e5458636984b06842848055084a00ba611c6bf0ca930863f788f2983f03e41ae4c1d81a6302260dc4e30ae6140a60cc3e90ecd305e21f8b72982b109425f4c1382ca16cc2b74c118e621a943ad4c0f87aa2c22606c5b30a45302e1568a9a981325cc1ea8c04980f283420949cf939e25ca602ca0d08292fce5f985349807211c468845d069a19143f9881698030f741ef879897ff13243c1886297fb22d43134bfb8e5a0f541124bf986ee0dec0f18bf7816604ca5fac20503ee24225f9c12f0bae14ba5f8c72d04492fbe3b189b10a412fb6215862697d715cc2bf885e97d3131c2618be297cf17d43244be583be079c2b74be38b6e16f44f140b189ca042c0584be189ca140a5efc9b50ec9039e07c80e7001d2f76340807511921b1a544c33715112f6e3408bd9800e200c1484bd7815a2f560b88a1702352f4e385852e97a30a1c4ac4bcf92ba051a5e6c58903fe066a59ec3af00ce0b2a587c7070a2929ce1d7898894b31ee444c4a3586720a6413382450dfe0dec1bb812507fa01f402588ef861a09e2185c30b0845238e14c8baf093d237618f886f069624ec40f48db8e7e15ba1c8c3a50722107c16848d98e7e06242e5856e91af14c4299871908c9235630287108feb0d043fa48d381ca2c3a468c323064a1e2a466c4bd09721462463c73f10d60e6a45ec041014522963818a58912f16dc2dc885f0f1e1edc49f85f90f25223e1a089f683070d04278811f030602e232dc56b0e7e196c445c33f073d22263838516910b1c3c28c486f863e0d8a436c31f06c1196e39f800f10d60d041cf46578cae1bfc32d486b8312003a3fac33f001d095650f878b0fea216434a825490c30ebc51a48338e662cf23ffc8330ffd1f7e41987de8f9720cc3e547a990661ea224bc897092d01d644b8074800f225c003478d918e1e32275c8d709d51fe646b87f88f8f235c3e347c391ae1f0a423c8d7108d217646e8a728f0b23743c247c191ba1f023d6c8dd0f591e8646d87a08faf236c3eb484191b6223a11ec8410479074e42081d2804b2104012480b9082202a3f7c8d90fdd1e4646c8790909f236442747eb91c61faa415c8e310551ef645287bc896722942594853914a2212428c8a510a51ebe46687ae8127233404947f3919a22f23f8c8cd10a1158e47785628f6723bc3d940b191de02c237dc8d50df51fbe46986fa8fd7234437d45639112158a3dec88b0ac513ae43584ea8f7721bc27547b790da13aa259c8610965125e42e8496847b1fcc11e47b38fde08f23d7c7f10479074e3f581d281631ef405840938f76024a03ac7b700e91e863d780748f331ecc03a40258f4200923c8c7990049001e3c880068f1b1e340034a35867228d24fac9f513f5))) (q (q (ReplayFast.packedGroup 6 0x19cc70c8d9d1c12003c3868ae69c330c5c6cc4e1791f220bc54d4e1581f6003a709c829153538461f8833906ed383e38e80b696e319cc5b84ab3888619cc5594cb78cce32da706c70f06da14e2705c44f0c7138261fb8ba100f9381e04d805304fd381619c826b07fa0dda701c60b001d38062898515005a02cc0074dff8e1e14ba6fec3171b9537ee005802719fe00b4141863505d6180c13a4df98c1609a432a4be78cc22f9a188c00d062137de21286349beb16cc4f54df3988a14e26f8c4f5025a14e25f6c6610bea2fb26f7c4c7040e17a26f6c4c70bcd37ae1d7817d0371278633085f513c137a66bc8d1c9bcf10a421789469bcb16e411286f10a41078e1bd81e306ed378e0f085389bc31c843b14ddf89c2163c0668b1a98ff1d34472879f115e31fa6eec24f069d376e3878358827b16240ff813c9bb30dbc29c4b79929225a45bc4dc9958a113c6e486051baf16a46eac59b093d374e225802e99e3145c28a84250ae233c43114dd18a2e145425b84549b9f09ac20383769b5f36bc5814cb18dde1bc43248cb10a490c4619d83109b9b0c346e5c0410505223619d888c9b932b1407d870b0a31371e27880b30a31318663085249a0309bc1bd41dd9a022c8205bc0b703b9371611c825e9b870f7436287649b83012414148bb83fe160c45d4c1f8d1a2a9a544ca89183e28a40074dbf87ca2fc26dec3ab06ad21e6066858f10f2140a6ddc0cd1b73163c5904db78e5a2fec1938c209b6b1afc32b4da19b4223c26d9c3a71aa6108a680c6f91b1a0d3a661c5b91a02330c55049cb939614526d8c8e514c10a8e17882a29b471c842dc8da29b5f16046784dad98861ec46d5c5bd0ecd22ee45d85e29b53044c1f28d9f136a08926cec33d07ee36726d3c3bd06b936766ce807c9b4b1f540a04da38b1207e44ea4da192d229826cfc32707ca0da26cec12b06f1366e63c8aa69b33013c1414d97840e10441c2823505ae25626cac3ad077224741ea891e9b271c5c38e89330b72249a0eec1dd026536460678037028d277629d89dc9b1f09c41bd4529938a21f439085bf0ac614a45af81c90231115e01484569b1b20644a0897511ca2f2a04dc27b013609fa6c5c0d90196240a6c4c5b91b0f07fc6c2c7210b1227525a8c72116a133362dc8ccc95e70cf45794a39866628e25f7c93b12d20d24379874c948b27442ef4375948a0dd2083c45b0b72041c37786f517dd1ad6276853b0b42324a357c6a50d6a127a350c6af0d42127a6c1c73f093d360617882f5048935fe27b80b50add35f659387469af70ef44c54d798e461a3c3a44c5f8aee16dc2f145f790b21edc394879286fb17dc62f4305862e0c141fb807d024a0df26bbc1290e3a14fc4e64d75965e298268fc57d1a3d341e1a8834901860354379832315261e2c3a4857d0b22341a6b9c24f0d2e0d24379874884e71c6c1394d71824a05826b7c16303ae057a6b6c26f0502058c0af81d7156d35ae28a85130176109452583509ad30b6c2f485e3012207443cc4d6785ba0b643234d6584de1c6c1bb4d6380a20a0a6b0c24b04a623443c280c30695357e1a486f70c4d3576125878a9ab716b4357875a9ab30b5416586a3054d354e10e8d52978f1b2c3048bc69aaf1b2c30486549aab0c3c5754d53841e01f26a8c60312f930160bd856e91c3013c246413d91c21d3a09dc13b027a30141a54d4f85f20a026a6c81f12be25a441a880d082935261238d08901b0f5c1ec87b90f4220346a485750b0a217c17f8d4b8e461a4c3a44d498f4220343a5874f0e461c944f1869b05fd351e102841a9a8b11bc4c64d43912a17226a0c58116ad1f964b489490b021f945944d3f863e1c840898b1711ba207c41080cb12d223cc553874b16be1d942ac84af0cf2164a69ec07900a534ee5af8d39935a2bda69bc5c116bd34d643e8526826307940984d0f8696343c3a54d338226116c69985250df21bd41b2882390461922699c8871106209c3f983650dee1922698c2051a5f16042f14d2d8df214924f5c76713d6178a695c765136a0d9a694c11308b62dd2693c0fd13bd349606080d10f092ce61de80fd1672277a5efc6590ca6095c35f8bdf10d9348e078851a9a2f1c945b08d170e9534862ba8d1f8e4a1d2a68ec74b0e9212bc2ba88589a370f340f584229a33104c20d8cad07ae081c4f1413583ca04d268bc96910fd34562dd85b513c5344e3f98876934f269c1a84d11819607dc40ec81d06a1343e05d85710a2934361a883491a17033c4684d098f621e643c288d1017e0d2a5abc0d316ae23ac47289ab0f3e2c725abc0d315261d2c5a386f116ad341e34788589a0b095c3264d0387ba0f7c4f1487389c216044394d0189c2034c59449d593aa1d2a67fc02704fd33f6014827e99f707e44c34cf985ee102a3a0c4990936182c3a08710917722ec44e49d393a61d3a325c9c30c9533de053811899eb1f1c08c4cf392760d42678c8b10e9d33be2dc85bb07dd33b655383db12e133ae212862299d332c42934ce78df61e4c4d5887111be0d3c28386210e9933963ad87050c61332e30386350c621ad42294cc5998a2bda513c8251042214c4798cca936714c429a8a270e1e079c5d047ab86ee0dec1e6810913661da202fc7a10f56017a4e8c9d10a0133763948cdc99c713842904ce1885e234266fc4ed0a25) (ReplayFast.packedGroup 6 0x3c461bd83751e1f3bf46454f0d888a145a691c5ab1a45279e4f3849e84e309c432c4f0b80fa2dfc5d04f0996fe2e1a783c26704fd3c1603c822a9e0723547714f01807e058a77fc04d1dfd365e0fa8d969dff085c0b14bc9808a09bc1ba8bc919fe28fc0ac4ae38cce2b8a77ec045174628fc13c4efb81e2242a6dac25708b236d277ccc731719318e6bc8c629553322c454800e8cbb197455486549c2b03a470a4ef783a20fba77ac59d0b5a127a352c6a50c6d3bce257869c9de3199c3018ac519161c42777c7391ddb3b8c31a4eeb836a06e40eb809704593ba61d9839a9ccb13b429e8e649dcf14ec7718cde9dcb13242ef4ee38892127a770c4490d7218e276fc00f1d8f16a476348ff867223fa76ecad706913b6e6ae8de89db31cec19c87109daf16a422485189dab13bc24f4ed384ae0f341ba4ed18d9e1952767c67d0d3904c6098852e9d9b1c2c34686309d9709346a44ebd89da3af2764c8e51345255e4ab8348977f1a345df4ec781f6112c28d4ec58ad2127a761c4250a353b0612582549b071a542c946098c0611246c18710899b09bc336854118ee118456086590c12182c24f84cd001d3afe289802d0a29169e2cc85a7093d2dae5b583489b5f182439e8dae9d7b14f449a47318e621ccc24f4ebb89e636a2266c441099a122a75cc447001d2b6e497892712422b6c4964eb78886146a75ac923121616ac49844a58bc612942f34eb39262244c758c7351d5f1ac43ad4ead87aa10525b8c33906f526a6305870b08c214f453189a916e215946a84a31866228c2513c5b9144d3a4e1e08e9295df1c7419c8aee9d571cb41c34ea981962532753c4e101b2140a5d5c4e117553a9605f80cf127d3a8e4b48b8c9d43044c6604e9f86660d6274ec14904f13a6e22d85209d332a744784e9784660d9274ac0690371383e1bb8e0f06e9395672a83509d2703bc5084e918e6a1d6a747c57117193a3628088090e8d3a2e08485269d131b0434e4e8782420dea742c71d15dd3a0e37f824486af0eb41ab4bd397a6197272dc3271cb5346e2dc82251a36178a4b2c5f508b625945814e81814e0d9273fc2fd13c539f618f83db06c139ee338897e9cf319c413d4e7790ba0bec17e87b09ceb0eb41aa46e78dce09ea739cabb12d62a9a738c31f1989258e12b89629cdf078c702807c9cdb104c4b58a609cd707340a14e69941a253256bc8171282254c4728ad6980f301c1a844ff89fe1d2a59ec27106ed2c7e478876491fb034c2c0874711d623944d5879f163d238e1d788e316ce0ebc14c88e311fa0cfc59e8179072e0e7c51f8d83097a06da6c0c95f138a327c5b4cb690ecd2406069890491fb0ebc14c82d311c7002c47e83af00d624044714b6584d22d92176c299001623f41d782ed11c60e5c0358179167b00545b3488b8b4617c2176c901167a28fc176888b03be2ea2445c299001623f41d781b7111616a424f49018532002c47e83af067e01ac033849f07e62404306888b0e7a077c4308d8108192cf614c800b11fa0ebc19f8b67167a01ac24f860d111636040ef807c9ccf1aec353849e9ccb10f42d485129cc7111407d85169cc3032c0fb8a66940f281c1ad4e5f926639763b9892a9cb70f941b04e59927625a472bca930695395606a88d091fb0ebc0c0873f0fea23f2729c0c117c1321628c8b550cde3212728c24d11a136c64a08db09c9f16047224e4d8b0214226eec3211bb9392e18c84229c9301a416a42e78ece0b9c3b14d7d929225a46be4e4792922c7a722c697049e3912445c73d11153916393896f12ee1d32721c29705952ebe39f818107351a163428bae971713d45c54e4184a6095271fc39d0f92047271ec6950b0a1d3a685c93b12d20d441a48d0b1bd12c8e2c78b229c03182c3f6c1e306ee0914178840a84171fb41054b65867e182c5b24c2384ae308a6d7c29b0d461b2c3454b5b8b062d6a6d4c18111b53216385862e951f2a3c221854b19092c1e0668b068163030405849dd89da2772646c60d191911ae2c087210e96237c4e28c8310fa13842dc88e50f3e140447488a308d608941738aa1039a178c2ef808f09462c42294c4e70a5135b63358d6c9aab19846d74d518e163802665c72d1b51198e3318d50997b002c6654bf3801a32f25b8c71d17e5238e19f88e295c72dc4571438d865a0e32615c6b31aa9295e3928a568e5f1cbc61540b1865602c2151c73f05452eee1868bba9c1b1c0c7064b038cc22c0a71dc6731b81373e38b8dce96031c745804b0b8c062c2a646c33f1919305e3558c1691b313d446c48d389ea234a0ccc077033132562a48c9495e71c745794df18e3a37c25e3c669178d060e07281829b071cf46c1438d8e4e0a241c646018cf6180271cc41308360f4410387989c6f153464c4b078b1e2c1a689c5f509c2116c21586491a261412459c45b09c217d4330842b0c4e22ac459887d10a225d4292847f0a0a042401880bb02bd38d607983589c6722ac3134e31863e20441a54e2f916e2f9a716c29b073d38ae1d58a889c53110c28b47d38fa632ee0898cba9c4f16243a747a58f4a21b2712c9770e9d388e2ca859f093d388621782530c4d32563808c949c3f248c2768926918f17d43308624854706241a0800d0012127446382a3073d26261dd89889c3b03a44854cb784de1c6c65b4e1b8e3a)) (q (ReplayFast.packedGroup 6 0xf5462d479581e23dec4038a7f1ef20ffc03e478381e216e45fd8b5f1f062472083c9230a7e249c570892f13f6248422d835f026e1e54485803b0006247201dc1ff0b72116c39683d517f60c844f588f911ee23d42c38577107e20bc42988a30fe6105c1c385270a4207f40b480ad0dea1e0a001c1ff0b72116c1af81370672201c01d88f911ee23d441f89ab10a2214c45187f30a4e2d8429081fd0bc6179c25286f90dea13a42b884c10006105c1ef8cf48007116c1af813705f21e0c03981bd00fa012c08386bf0d82000a083c45b020e193432f8b928f0704643e287c910ba0e7436082ff85b2193201dc3390b72116c1af813702ce00ec1e683df07ba0dd41bc82570dfe1e0c3e4839d03fa226c45b82fe8f07116c08c84e90a42220c3f982ff97ce29b4496403b83fe16e422d835f0ece2a643b48de50dde1ca439586bf0d8a221c441887d107e26ac3f887f31136105c0fe85e30bce129417c85710982000e24b8783101e1ff43d382ff00761924001825f0176091c1a7403b8cbe198437686a91259000e1af864904ae097c1bd80030e0200ec58a416783fe16e422d8527110e21f444d8c5f03fa178c252816707be285a0b3c9ab107e1d9c54c8769082e1ca4362849713c6216440781d302ce0bfc0c9834f048e09343c54a1787ba278c66e86c119051e562dc835f026e06443ca891d0e5a0f545fd832111f223dc4178853070e149c5b080ad038e05c450b81189bdb1b044f182071bd93e0e1e68a7f1ef13df636083f49ef33dec5218a7d041a3de23cac0f11ef6201c1d9879500f93dee025821702b13d5e1e683d515de24727a1c15913eb083478d447188e227d478ac1251be7014463dc675156e0a0a4fac47100a213e45708c7b122a24bc4f78d9309c23d2c4858df302b202ec07080ed001e290c1e68f15123a1cb41908bfb1eae23e447889ab105e25243f5834f070e27d460d84a9015a008c5954f159486099c40383ff16c601f26f9c051042e083453e807d06e228fc4038281123a19cc396832117f624b447885f50fd531ee238805109f22b8449789ef0b7213847a5890b18f60c7419e833b0672322c48e801101da1cb41ea8bfb1eae3df447c88f10afe15cc41787eb070e02b45954c7b86f63d0c1338f1494fb29f41ba447189f2153c094871d15c211947bd84710e1e0ce429c85b3122a242c48e83d51e7511c627c8ae11ef611c40aa80bb0a9e04a438e846506f20dec1e68257122a24bc490890b03fe160c79d85b30a72137c281887110f61e7c45b89c5107e1fa444f8417034217a46f782f9094e3e1c141865f1f051d7e26f86f11be511c65708f7b09f2153c094871d08ca11c4387833d06760ce429c85b31efa160c485447195c23dec27c854f02521c74232837906f631ec1e6825704ce24544978921001e242c02281ff0b0603640ac8a3d00fe3cec2d9853909be140c438887b0f3e22dc4e287e9113e06842f484a71f0e1bbc3af8f8308e219327c3c7651b863e163608be29f071bbc3af86469e77160c0ff89eb0de23cea7bdc4f90a9e04a47bd80e101da322c38e837b1f03099c0074f7b89f2153c094871d08ca3dec387833d06760ce429c85b3001e2474022872d07aa056478b876703d6083447c807d107e09ac20b8f7f85f209e27bec00f123a011439683d502b207ac4f54f7b82521c741bd8f4318f6099c7bcc1591eef01140074b1f8bf61b043f58b1e9e8f163c7a34f75997e25427b9c0d916b61bcc43949ad923a2fec4d68eac963b24ec4a48b1c9ee30ecc7a4854e96bb2d7403e4cf599ea30027b7c7c902313db6354875a9ed71bf47574d5b87661cd4774839903020a846ad849e9ed30bf420d42ef87fa0dd417783989ecf16740da4f6585ee1972753c5831d4d3d8e2dc826f0e3608943b183cd0d7e0ddc386865c83fb07f46f64f6183de07ec3cc4cab87be32aa748c5b919c51aee35d8e909ebf0c9408c4e559caa0d227aecd970825363e0fa85e295c31c6c6c7833104de2b847adc14b06b13d6607180f3001d3d5e2dc8bf113622a826c7c91f1b1e14fc2a58f5588c609bc38d866b0cb21c341bd81e302a224e26c7c9331256363c4858f5513de16e47a54f5584de1c6c7aa854e9b1f09bc38d8d8f1eab04a41bd8c8b0cd62f226c7c54f00a224e4092820d1b1e05627a9c72116453d4650689509e87053c7a14f4f987a26b45fd4f4d9732169c7594f4b922a248c2708f3a9e9316ac19c873515221d6c2ec86a109de36a253fc339024229fa6c7c71b01c203b46458d8f001d3d1e06c87210a6e1be459045ad837600bc2d684509e8b1a843ad4f43842e28f263dc4f5025a02e40f08df098b7316c63d4e0184de0cc470042718c1609c23cec0fd0f393d0607580ff001d3cfe0be80b89e7b04a429f8cdb001d2b8e386826f15c6322a79dc0d911753ce601686349e6f130423d4f3584de2f24645837a9563113c5584f33824a29aa182c26f06093cc602280511ba12cbe59787489e5f01140b14f2d8e7217443b64b3d99162cf40074f2b896e16ba794c26f06e93c9e0258160946f088451b4f2592261acc791c6a3093d3c86355869f093d3c7e220849e948b10ac52246338c7200a42298633096a17c278ec15d02c6049c025807c9e37085c03e4f198b363b8a78bc2171e2b0564789c0ed01c2003a49ccab71271) (ReplayFast.packedGroup 6 0xc198810705de038c0908a3d02b90bbe0b38003008a0cc40078a5102920d620b3c0030662220c0b383310e3609bc0f1893882cf041c001833102ce0bbc38e84671c6a19d4324465d8b720cc44918a1712160d6427080bb11751926324848f0d62288a177c167020e000c19886750cb9059e083800305de24ac37f83310eaa1dfc497892d02ce19844904167924216e422d81670f2a02ec4388afd12451dfe338835901e6265a3aac71d124d0bbe495810708ca26cc1778002871f099c44686070fda0e3c12242ef86620bbc32ec57705051926071812102bd15de55b831b024a28f46b842ef925e19c449689270b722484177816701c615dc084812519d22adc4c2457794a2003a177c0f302cf35bc0af8ab702123a2c13c40039256000c3bf403b81e2057c0ae8f7b008a322c51e4003923e059c08380030076249c48585b903fe3c1449385b90e3609bc788812102120bbc44d85e30ae215dc1bb8b3d0e1e3afa2bbc5e30ae21c6c1378f11024a24e4025814900fa0e0c7b242ef8b7221f44e285230de23d8a147c66714d1059e08380030e3600ec137874303223c444938109024204940b389231d6a03c42bb8f4907061c3c32e8cf906ed059e2dc826f0e36138429189af11e62fec48e83391cde1eac02582170d7e058c32e80ed1c0500ee137871b02522bcc7948a511dfa003a001c107051e1c0438e846705de245449789271216364c782800312423c540288a0b19b605840078a4303b23bfc115400386be04dc01d816700062472177c28f0e3a1c0408385770c921d5448a892f124e248c2fa84e11842014437e870307662a4417783730cea2adc14047558e3a041c48a892f1242249c4918d930cc2116c5c9842b116613843ca83b3049e21c448985010ae23daa324c28f0e3a119c083864900a23e4c4968673091e1ac67838eb88c93041c14787010aee1c7437e86ff125e24b44938b9307663db43aa86710c6115de0788b4085df1bf43818a9102c20bbc78d428f922a041c53f86b100a238cc3248f9108ce24bc493890b19ea04940ff85b90bea3cec48e872d07aa0c845fd89eb11f223c447b85870aee20fc4d5882f0fd6228c20b8387153613a42f3816903260b5c04889e3069e1ec414782530f093cee702807d1dff19d47c44cf580a22dc6528815f141628fe07a800e8c9324547198129020e1ac4028816116e2095c53f8a511e7a26cc22c8f5b1eae24bc491890b0bea192467a83790e1e14cc2d98f3a8c9301440948a511e7a248c7ab816115de28fc2c180bb1e7616cc29984df0a0621c414188b70cbe19225b8cb7119ea0dd2719c6b100a229fc0838f931f2a38cc07885ab1a463bfc6b785150706111403e870f001e09ac70287ec9c6724544978927124617d42708e3318432474396832118422fea719c3390e6a0ecc5488df28d63041c1af813708ca26cc48a86b11f223e5c49346b194fe041c23289b3122a1ac40838d23084a3d2c4978921124e244c2fa866108b616e412787951c651ac648a892f1242249c4918b9311660ce470287350766093c5488ab7122601f43588a7294ff041c53f8f991f36119c49680510ce63c1c248848f088e003c645812102c2028451e4f9b820e3e6c4964f3d825213b45058f3c9f37014409481611f3a3e6c67a4f9d80a204a40b0837906ea1c3c645826b0a662b3471d4f9b8ce60144094816115de28fc1414f99820e11944d98927122a3e441af81371f2f3e5c4978921123a00ec4854f97925e24844858167000704240014f91924e16e47824a7f820e3e4453f892c9f2b04a47ad8a5101da003a53fc0511f2619cc783800f01da35bc53f4f93824203840af4f91925a041c23289b31f223e4c07885ab070629b27c9c92f124e2e4e4908923172624727c8c3b30ce20ce4702873515223e3e03e8ab700960a0a7bac3211ee9255e37986ef12ad3a2e12b8ce88f2b21f4745879499d3278422d8ce89f1b105441a8837138a24ec54c83489f1739644784f8989b212424d9c12913653d2e07886b11e953e0e0e68522942f0cc40778a171ea2249a7bcc3311ce93dc6252893713c53d6e38e812913663d440af8f5b08c90a4611882909eb7011c6454f518e3a04a40af815d013228f27a5c5ab07862c3c3ad4a8f8cde2a3a7a4c3b31e913d0e04885e69e0b3d2c4854c398b6e30e2769c7ef10593a4e7a88eac820f041c4994ded89d2029c2924d87802a09e267ac1d91e0a102a5c9cbfb08b623dc4298e90962b09ac13c4107820e24aa570c4150826023417d820a94ff2adc71d44719ef611c2407c7850fee097a3cac9c50f291fc600f87be820f247c08383311eb6041c40789fb13de16e450b890b138e226c4e28bfb123a1fc45084a179d2628462358930901f0cc4407854f110703dc1ac480f86621c7452888079eb20d623f8c3ad142228a47ac4107820e247a3cac87d116e148437886f50ece3b4c3244783808a03b47a14471841a01f2083cae108e22454497892313f614fc490892708b616e408381090a4e21fc43e89af12d2226c4798bfb123a059c4858f7112621c845538b8d16be37846e184af0aea0f7c6f6416788b616e429389af11e6059a083c9230a7e249c2dc8ae1125e27ec490845b020e24c43908d8712161e0c47c88f111ee20bc4b48853154e2e342938b610a4212bc37c8795123a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c34485892108562be46f785010176137c37887670eca16cc46b8123045e07ac20c800f0462238c3c2878b123a36b41c282d71c71106602285ac845f10642f482dd1c0501c618f892d0e66244c28e83db161a242c4af89c5193e39f403888a7113a227c41f89ab1292213c5f080870b7a07d461389d1123a10ac4768920810f04dc08d87c50f921f1c3c2884904b208cc12d879912a2117c1038087123a10644768091124210ac23e407192be39f464f89c5063e24b43998137045e01c2399c0db086a275c4ce8508845f0c7c59e407198d6095c084851d00e22b9412d8def125e2484336822e895314741ed8733125a093c4a78811103225044af89c512ea20e464f8413082a32b45ac82fd05f6031c2728be109523372399c51d0c222b6c2b88f6d0e661abc6724adb863e0f6c59e8adb106a32b44ac4adb863e2cf41ed895f138a327c73e8b59106e20f458e88a301b62b6a5acc413195a0bf417d8bc302352b6e12b8c6b00e22b9412d8def15b52cf60638b5895cb01c408d825917852aae1038419012217a24ebc0db194d05564918155123d1f061468be88bf328a47ac835c82ab3cf41ed81550bf2153c4f789150b721f044858c3d13ae271a2fccf3d07b6055409b8545124224543e0890b0b0630f441a8837107a257c4e289491146271c6f785bd155624b421585010df21bc41b085f906c52aae3388a6d197a1c3440347c187821eae077835c81bb037428186f10bf339a43b287c905ca0e7206ec0a702361f143e487c1073a03741728021167905560aa892288e307ac3d5415582aa247a039c0c718e101c649f878d0f0a1f2408d807300e231ac6d6872917d505560aa8f3d063e0d1400183db08e2153c4f78b0d09c23a2c08a811712161adc49688ed123a1cb46db8bfb0bba17e447c82530f1620fc4178e391b2e3ab2476c3c300a2238c4d9800f00d22b9477a8c21030203b478f802e8bbb25444768bfa88e33cf41ed8155068a04dc28e854508e22c3448586b7125a092c1298b770bba39f440f895f127620d44a68cad018e2aaa2eec921125a10ac1ed8137194225344088819128227144ba883915f2141420a85dd0de21d9a650c3db063e031c003893f0f1a1ff43e4811b00e616f465681f504c2274441c85f509fa2fac39487ee96ef24b4129824b124210ac1ed886f103e257c4108949106a23cc46e8cad0826105406382070f161e6416e876916ee1d92586c1ff1bfd1ade35b83c319ca3bd44ecc60514d911c62a2851d1e7a0f6c0aa8003026e3d0c23889d91e7e39f24ecc921125a10ac09b894f103225044ba8839195a104c20a82d9040e2762238c3db063e3284437890b103e0f0c49d834d12a202ec48e88e31366003c02280690b5a00bc0a7847108a20c045864f4387b61adc7a18f3f1cfa253c40c894112ea20e461e8cad0826105448582d9040e0f0c3cc8ce50f8e15c45f0811a9e870f6c4378f3f903e24ec4a74ce58ce233920aac1551245353e123824d0f7d055679e8913123e0f6c0aa854f13de16e47458117022a25644af887d138a36d473e8e910ed219b46a74959902220d44a6894f0826036c12382fd05f625626dac5b907b6257c43e89c51b6a39f474887691a9f190c49741558a8a248428e83db026e0554496824f0856253c40888191282257c4ba8839193e39f4656841305fa0b644ecc39d0f92046c73480c70a090556354815502af2c2c49741558ce21aa42a2863b08ca05544a6894f0176036406d80c7121629b43028ef519ca0ecc48e89d904ae09fc0ab81511e7d276639683db063e39f44ec87a5103e20ac6cb41558a8a18ec23286710d520f6c4a08d4f107205540ab8151187a3cfc4854b778bba2dda79fca5d0c6218e465e870b0e1a181429c86491dea0784007802b0365353e1ed88111282257c41c8e7d0826095c6a747ab87661eaa79ec00312313cee07184f50246057c02888d69c870c047214cdd8bba33743b34f2b91a2091c1a44b6992be27145b4886e996b32d43b347f1846604543f842ed85da0ebc387870709de13c400783991d8e0a6c24f4f1b897601b20c6c399031a0e7a6c0c3db1b013c5617286431dfd3c1628a875b09de1a8277fc6c710ae232c26287b89d73257c4e28363196a2d7a5e9c1ff0b122d02531ca6308c22f4a74ac3ad12392e9640f88f110de21b43b2810904ae1afc5d24e8b944e21ba6dac95f10fa27146da4e6989c2139408d4be1818e2f824e8c9eb0bc61bc44e8418d83be0632719c72d1cb626d43b34db590da3a446da876893671cd41d980e1068205f4652839f05360a5c4d981b1036a01ac2ce849e9c5b0d040be8e2d093d36f607783331b792d662728b589c07024410f4dff924624546f1c0d919f339a420a4cf585fa10625b6c703063a1c3c5b6836297a7042438c836706c6095c3798a990eca16cc35f8bd2984303b474a4c11811617a25c9c7031bfd0bbe07082ee968325c45c64b3d96ee1d9257ecf6d18221c1c3998a7f9dc6146250bc02b08a90bbe1a082ee86af0ccc1ab42ef82460bba505c34105dd26ce0ec840c8f5706047b34755811a3d0a358c6bf04ae195a2d6c0690b59197603481bb036200bc2b58f2a8c9313d46f180b885df13d479f416780d226f2083c7271ee9000e499891f00060cc44418003020e059c38e892b0cba249a0b3c1670096) (ReplayFast.packedGroup 6 0x22746558af708362bfc2f183db1ad216e43e3811d126f0c9459e48ed9d963432424c67910b1206e39585b70ecd1fc633c87648fb31f6c0ba47ab833a030c0ba4769995a1da23cbc0ef1b4d1da673b8d188d4b260c34b8e248cbb1c1c39f873d14fd193e65681170b7634d441a44cf81ea27e2039c0c7099e01ca320ca4b129d000e00189328bbb1a5c67645ad8e420f6c4af89c5095221bc28f8b5e8acb10cc06b8506898b322455644b78e420c7c29b83db163e12a4408883511be253c4a68357154e2e3400f80c70af2162c12a8b2b04661bec4138e7c89530c7c1ed895f138a1e4c3208e7c88e30f6c4af89c50c7e39f21abc3db082a2b840e08c29136a327a0adc33714c90556022828304fe0be44b1409f8c0a1a92001c003125500d66d88982804313bc66c4003923e0084001809f006a055448c815b1261078622d81a78cce24ba0adc3db17a6249c2fc890b172236f41de88f911e22474489883f105e25a4193841318162a9a0aac0f70a7e13b428b8515098a12dc1ae81af0b62159479d88830e060ccc19a8b930a660f24007812719aa08ac2328bbb0c9e373201ac09f0042000c01a8155122900d648a802109da1474001809f02b604dc48c83db063e24c43908bd3121603c40f0895f09523ae46c08c9f123a014438186fd021214543cb8217035e069c01a41e18e420c7c40888df1a1d056e48a853f02ab13e409b891907b60c7c498892717a6078204fc15b004203dc1ab8155013e000c48c83db08e2242c4938f4f1239027e07b84ed0fb214542cc84c50b5a3cec4418703066a2e4c299800f029a335404f827908ca193c14145ad83b6175a262c0f702c605740228883024626ea0aac1550042000c29f8919124e131448a83db1e9e3a542fc44c5921600840ad847181e20f041ae415b922a05560aa8f3d063e0f6c0108471124e16e474581170212056c0ff8c3d0f4a20d441e887d138a228c1128de50ed224dc2f387291e29056e3a184f912163ad40788d231e962c3c78283b3123a1cb45fd88f9107e20bc20a838703d605940ad81b3008a012c78d447187b604dc28e84ed0fb2242c0ff87a507b630f441a895f193e20f445188371276253c4a68233003e02ec06187850a2a1f142b8845f0235055609b802109f23cf429f83db124e152c490841912163a2c08a815507660f0c48e891317f61774126824711f21efc40d441987b63a2c08b85b90831055679e83db004213e429f89271d1604542dc831f0e86242c75a80f115fa24b42388155123911c63a187351d661d6c12786a108e23e32228c7b10f32358472a42ef848e1e12010c021124508be022828283c32e4447c89ab104e25341a483610fe2327a038c1e10741008617780710006247c117893112320f6c5e9846b0041027e0b18d6f013e08aa117c13714220d1448c83db08a208bc32e83af098903762d688e4804304dc2c08b8d11d2228c22f88e50f3e0f6c39088df138a1d94475883f12be2aec55582dd01ba1ec437c8c8916520084280465d83fe378a2d6c8af0f3e333c28042ef80e2000c48f89190f5616b448c83db026e1474498890b0b02212435b84c5171a0bbc475804501da197441f8abc909304dc22886b690770c7c29b47ab87b607fc6f1872f8bf2245235bc90b0f5624522d6ca11124d1146498846b08a1131649887210b021d2c48e84a911bd114618f89310b022dac489824f15b50bbe17788e3001d10660ff8c3d0f4a20d441e89c5114608943b481fd0e520b947b8415597f6177447c8253107e26ac417841880e3248c48f8f3d00e20f6c09b85f907820eb41df890b123a244c0ff872d064e3d3c61e88351076257c41489c50e5e2a5c1c38a9b184e05ac1438289051a046c3e287c910ba1e141ce805d098a000417e809280e324540388f3d026e0f6c0aa83c3045f2c34485415587b605542c1891312160ecc48e872d045e271411284a882ab0c7c1ed8b3d02aa3a2c08b8959122505561ed8b0d12262b6c485824f0766253c48e84a9102101c6038891481bb0d8406e836280e33cf41ed815500060c7c586890b00e2249c2dc84e11d16045408b810912b2244c35b892d109223b4408883510e2226c4c985710afe15cc22885ad1239264e28185010bc602ec21581eb124201440ad48ed8d6e24b427085b91e7a0f6c001895f10fa271473e8e910ece1da45f886430e521cac172891d1dfe23b422889210ae229124acc5b907b625644af887d138a36d473e8e910ed2190c35dc66b125d12a6396831f07b6257c41489c5193e0e1c6138767015a157c5ea422f902220d44a68cad018e2562038cf3d07b62c34485831f02aa000c09b84a912261adc49680710ae215fc2b9822f102220d44eb8451123a25cc27e80c70b5b1cb41be8ed30831114635b88ed11c626cc007804501da01a401786bb08a108be7b586b7125a0c7c1ed800312be20a464f822f0b5a21241be80870e3e3aba424c0db086a29ec4eb45ad8d6e24b405685ad11da3aac48e45ad818e2484215807310f626ac4b98eb1123908be26f86f116d1021e18f89931b0101c649689130a3a0f6c586890b063e1ccc0388811106a212c438889b17c2117c043881f045e20ac47684191239021e1ed8c9f010e39f222fc5bd1b1d10663968ead1eba2542117c82111e6207c4158be1063e24b4399891307b6)) (q (ReplayFast.packedGroup 6 0x11fe38e8adc82770c7c1ed80d30e422d5c4a68cc11022206409d895f138a12a423888511cfa1d9427d864308fd39063b284251d3138e63908d4b10ba21644d988111282271441c8dc3121a1052716c9b5085a2a725ceca61049e2e72700c3db0e4238b441a883712be27144b48b7906ce1d946bc858b1c0138b61ed8721157610545bb8d28989b1a5c62681f119d924360f8890c84bf1fe412f44cb90ca132a712c8df11d621f44e2883f18e2370c3b284150d8208045ca4b4f969e1932701c87b0f3e26ac4728b4715a22a9c5308d7906460c947204d298402087a01fc03f014533d63908b6b0e961bdc47288af0c4d313608983db0e4239b45308b7705fa237c3cc895f0ff22c5c1b3832904c126be1ed87211a52221c43f89af107e25a44798413082a2a9c5c68b5f0eca370c046867919e920063c5878910020e241718c4c98c71c843f588cf0fde20dc478858b11ca104c63187649c030b9442b4dff83ee03343ea8998838b07141054c5383e2314a6f1c3851bb308e41304db7842206da6dac17d0b2e06d25cfc0d30af22e7c06985790e9623ac47289ab0f3e2d1c546802311a116964a684fd0e95165e2cb85a51c5a1cf424f4db18e420e147678aa68fab1f540a14dad83ee21826d3c5a503752ff602d8251006e00945fe4c11804e09e2591c17706620d6405d83550ce2103c1c780e7121626642c788e50f3e2e2449385410b9e30445ac800e8d3f0cc41ac80bb06aa19c409b840f08d233fc133826f01ce119448581f71332163c5918dbb11d6239449384df0fd21e7c38e819b0a12059421286390c6a1ed4355869f0e0a328c1e4849f0742172c6ec41778cea2adc6cc826b04f504ae09581770171366633a8ab71b3201f26d2c085043d2aa638e888d155133fe67f8e06856310ac2fa882b115a0ac41c249398a863d521bdc26f0cd61c6c67f8c8b06f6078c0a489389b2f153402889fd02be04a42334d8f8a86344a6c0c99502c60574025811f00f9358610d80ef02c5356e23389fc9a6b19d4028854d04fe0a0c1758ab7132a049c0b042b196060ac43134d2b94c21a5c47288af1605348e025816299cb3c440b0826b13291fee2fa845b09c20d7c45b89c50f2633945f38dc306461fea689c71d02522c047888a5109ea003c135899517450fd62c583f499eb162c5ca4ce589c20d7c43e87950f262dd42e08f5e99bb182c71a800e95ff2f54207875d197a0cc4497871b19ba24c459b8aff1c023d6266ec9270e420d6405d80ef1646242a66cc58f18e626622c6c58d08621402667c1fb19e932f619885430e3a04a47a88a511eb127f633a89fc8aef0cc4490854d00a219d426b849108ce0a0c38e85768eff0d647ac86070efd1ade1de86b69957150c5cd4ca78e9223944578b03125932862c5885c98e3138474d4c418af21d2a61dc6611a25308e7a9890a98432e1c025822302c53046013802d1931302e2b084e502e92fae17d8a7297c71c84415896915360ab43a44bd588a624aa555ca49122d243610087b08d87257c4e28e5b18461d9227bc83512be20a462d8a9688bf05f47758deb017201ac38384f71c59114e3ae840f09f215cc48a845317aa2aac4988be306ba114c5ea8aab12621b0c48683c1123a117c48546c38d86242c51480e68d872aac5ea86c297c70f04361890a921b0eb41d586c312192f5622983d5123a24c457fc3331ce9114e207875d09f215cc57f8914805700ac2294bc381ce242a57fcaff15552d064898b4112152bfe3908afe9557103c3ae8aaa95ff0f8c10285810e420f541ed83dd07be24741998bc306b234c42f480bb0b721f9459088370f9e13946a38aff012238fa5e1c5811d4622725bbc2d905ba34aa4d8c9b115312da61d58a488ca319443764b5989ea04b42994a6f8e4220d441b89c512d21d943a386bf14dd2d0647180e6967b19c449640dd885603743a34a5994b2170a22fc583019a0f5422f4b0d83c62adc13c46c38b06033422fc205187a2c3441e88a3040a117c3614b0d907220f43e888a31822051a22fc5bd08be27ac44e8949164d1b0e2f48c39106a20dc41c89c512921f440a386c30a11017e009805e94570cc451546c3986e1b0a572c2dd043d1b0e23a86c295c31cd42ce8f4495b702ec1ad4aad9876087a361c4c910ca218c42e87a10e521b0a2cec59d1d752aae00189049027034c2c08959113a080c608881290d31ee45f188691dc915ce2b9891e94ff1afc376408b8a1217a40a3808b186e11d4264803d0f5221a253dcda516a129ce6a58e7e94cb234427587929497092c129825511a202fc66249b592d2352c4da4a458e4220d441b89c512d239643b28aa70af2162c360869d04a626d2430c58f16810c56430831514e52846272879293a3001408e49bb9f0e2a624dac93b1cb20d2c2bc8c4093672d1c7288ad0933b1a9c14d82cc93270b6410f4963886214224acc93b1c8d15ce4918573000624ac4828d41126115ce00189051256248c1028c1d123a1cd44ac85710b0615fc2b9890b07663db44968993049e258c48949939256081460e891d0e6a242c1d98f6d125a034c1a88a671032205c4a08ae9146620e40a38cab15ee02241e683db07ba329448c89e30672258c6ad83991226003c14286910022017c15f49638e6a0ecc757495980062414495892301a6081458e88370f9e) (ReplayFast.packedGroup 6 0x245412987210eba103c48280030a8601cc52b892709c2318c30b861306fa162c63f414d925e0dec49c8d6d00a20532411c72107b60c7c4a78b6b102225042bc858b12be271441c88e510da1d9455d8d7905b2215a0a6c92f1d160dec13788231ada05347884823925e19ac1bd89391ada0574265c045025204842318271001d11c63ae840f120a000c655892d1246013448a875d081e241400185db0e42132c48c83db096e1384493854310c2014433a89fd19321164212882308e2204446f894f0c3a2a9a411c5f50c82093c489830f04fa095c411886c90c3013448a875d081e241400185db096e1384493854309ca138c26f831f07b61c8449685f512423ae4330842b194e34ac40886410d1e275c76044cb8c76248c3ae840f120a000c265886100a227f4233871d02523392430c9050e42013448a863b125a1d742078003124211942158ca71a56344c34789271166094c12580730ff7295c12a44cb920a24b4390804d122a248c3ae840f0006176c2a685431242249c330842b194e1fec22d8a570d2a1a3c425847b153e2174265480f8e5a3dd23fbc7070e7a1cfc77185128c97192c3b2425f84be216237dc7210fee2e342b88aa70d2a35e453083210bea347c42c87f9101e22ac710886104960954647816b17661bea430c8ab102225bc31380bb1d85203e41488b7138a0e144f08dc31b891fde19085f511be239441488b7138a1e4c457838513c2370c2748e210472203a3c8c0f51e011dfe39e83a08d6f0c7c390881111be343c7668aa6809b24141a2804d12461d7420780030a9203dc59a875d081e000c2a480f711061c3c28a8f310bda058a33fc4af18f115961ce80750f921ff4734826104761fba000c32715360a2414388351072257c54b8bfd0fee1ff43c2807501ae016c128843500021e42262c71d08cd013602685771261082e3b287670d8e1254340867f0b862a6c2708ed282ab0c9c4af8829138a396c54d876505ca1a045fe86c70ffe232a026ca85123a013448c83270e42241448a8bd50bb6391c27c84c5125e159448586b70cd62d740aa89bd0efe24b434b8e6d14c233b417e82fb17c6237c1058837105206fa2b2c3270e4221844cc81ef03f6237c475895f1052271441f8e5b15361d9455d82d917b91316542891d009a24641938905122a2f5472384c512161adc5ae89210aca34ac4de892d0ce205522b2c4f90ac91316390890510c2266426281eb11be0cd44de895f1eb201145c18a96950b013448c89151c8e0e044828aff0c762a143908bd50bb621842c7899903de07ec46f88eb11ca271441f87e90f3e1d943b38abb05ba0e7403a87b1112a1f7446486c7092a19fc2e184e1119e0cac644817501ae141c00e819e95ff0ccc482892f150a1316390890517aa13e4430858f133207bc0fd88df11d623944af89c5107e1e7c3b287671b862aec36084c5124e087c69a85659afe2482262c7b109c213142b28b94809b241448a8aff009a15de3bc8bd4809b241448a8bd5009a32f4493404d925e24c4026891d0e5a241448a833117aa13e466c890b01de15dc35b8d971aff34ac6bf4cd9920a0cc46dc404d97aa0134655c779126101364828915009a2bfe31d8afe809b24147238915009a2a166de890a809b241477283fd07fe01f45ea8995009a249c3908cd8809b1c841988bd50252150c0b08f51009a03bc232890b195626642d98a849dcb1c841988bd51aca0cc474289271dca33661988cd89c8f0f5448e83db122a24647238ee596d2242a723c3cd07aa24741ed8919066635941ea891d07b624644828e4712621c841e683331d0a249c6dccbd519b313842bb84f91b72336405d8d97085635fe3bf892c8e371c6c137837e881b253448c42f1868205f4652839f05e20a6c108840d036e36d40f3806b1afe127a76cc1c7015a38fa2bdc3df1cfe03340fb89b30fb6300402c8197034215ec0ba4d018e363402648c95f138a324458b4ecf9e72265a765c12d1415378e10581c1838230a4379836297fb0c9c3968de31cb510ce2198508953327144af81cb038e2a641b147bd89c61ef2397c72f12091ade35b8912838b1054209808d03892c7e0648bfc8e531ca458f46678e36199a737c3391cdd3aee38b8f08965b19b45964ba58e322e9269fcea11a7d0ac633082b09b4f0ebc6d34bfd885e2ff2570c3b315c10e3e19d838e8fdb0cec3f64d178aea345a49cc54d127138ce1f28e3280bf020402f4eb18e363bc2333c6671e69133638d84cc92cb19844b249a98e3626a26dac3af1b6901ce19280729d570f547a743058e360c12596c5451659165e1d7859682570cf4095499d87622672548c339152133562a58cd494f30ea453c4e9b8e6a3ba274cc7171db12e5e1108b9696b31c745ac4e958e2a3cb247fc71711fd09c638d82709d230ed41ae4a178976285a745c71b125d39fe0638e77864a0d2a73ac12f00f939464d587e91caa0d2c0cb801b11a1391e19c8d9506a935860fb80cd02852d762a68d6095bb2e342b887211332242c51a83af15ba3c4c1fe83ff16b92b7619c872113322e34485857104360ebc5528baf15ba127a616cc2f185a278a6d3c8e3175e0e6465282970536003c108849f00d2369a5a0c90b07562d041ae46b792161adc48a4d6180a2358256ec06b1e2606ea428c069001d13ee2c586950e8d))) (q (q (ReplayFast.packedGroup 6 0x1c8441489c5070e0e145af87651b86064c3408db1172a25bc5068cce811b10b44988721009a2454496808d12320c7c4a78b6b102225042be859112be271441c88e510da327c5af8765082a35e417281cf038307ec4f1408d925a10b44908931009a2454482875d081e000c041854906be12dc493814d0e42198422d81c10afa16441a38d791a0e20444a089c510722d7c6e18413082a02345ca44b79aee1c74094846504de3c42226c0f50a3510b6482875d081e000c0418549079a0f541ed891d12320ce4216890b192a03c4610442d92420f341ea891d120a0f6c48c8aef124e0ce46b2892f08b6013448a89310eba103c00180830a9210b42268571133611c407a800f148605243388f0688e3152461087010a2911361ee83df07b60f545c68b6b11be23ac1918325107e26ac3f483511caa03543ed8c011ec21e1420d87c5010a14a40ba819c885b24841e683d5123a24141ed891915de249c19c8d65125e116c026891512621d7420780030106152449685f50cc207042b8857d0b220d1c6bc8d0300fe2e1c1abc7011ad50d1e33085f511be23ac47288b7135622bc3228e551092231a0e0cb8d19ea2dac46f8429085e0c8c1928b3111a21e1434788590f8a14a208cc60908c9020e0418931010f1d7420789050ef2000a041c0870c22248c02689150eba103c48280030bb61c84041866f038204640e28919063e14dc149893b12d2253473f8aa70e9613f406d87eb096e08dc3004293906e207c4788abb082a21b404682d91bc507162a6805113fa29a469a84668233020c3ae840f120a000c1e683d507b6247448c833902310706482804d122a1d7420780031246021c04180470cde15342ed8293123201444fe8f07001e048433384c519c904662a6805115de35946ad40478cde011c2238e368107013448a808712461d7420789050006176c1a386f5010612dc49781c10d1a2c2a041c04d122a248c39083470dee14dc04182371242021c3ae840f120a000c2ed89190ce2053431d85fb08ca04641ab87210c220714553874b0d1a12bc2bc86390d3a2164212824d00e61e2a08cc347120a013448a875d081e000c4918919010605342fd80870ce21c8437b8537121608dc37a85f312420f341ea8119123a244c577824d124e116c21685790b162cac6fb8072885b2e3449b8ef911be1e2c3c684270f9214a442c43478e42013448a808712461d7420789050006176c1a3891907b60c7c338842d0a86113425b87eb125e23c46228ba4889b0c7c39084df1d72204446f85a4885b021c491804d122a1d7420789050006176c1a389190ce2249c27084b7125e2efc0e043478eba103c4828003029a18ec232834706af363c493434786ae241402689150eba103c0018923010605344908721010e18442ed84e11e8e0d1c2bc858b038a2a9c1fa89130d3a2b74394832112390fd61268d4b056a216420988d10fd620da0e2c8df11d621f44e2883f18e2370c0e24347919e0d1c5904357920a013448a875d081e000c4918083029a248439083cd07aa2474577892708e2204446f8e7f154e1d2c56e84af0af2244c6a5824d048e251a08cc0870d5a1d7420789050006086c1e683d5123a0ce41d788e3062a2a945d78f130e0a127c6da8637089a003a041c9210e42013448a808712461d7420789050006176c0418293123204642f986f70a6e0d2448588111282086c43e88e5154e1a34338814d0c761194689892708b631c45ba85b3021218cc0b042938e420f6c18f894f0a6e20444a0895f138a20e443687670eca0b940e2411981062484390804d122a248c3ae840f120a000c48c814d0c761194689892709c2116c216880f00e6295c77c891d0b160a4c43e89c508e231c45ba87650b823df408c4293809a2454491875d081e2414001881111be0d441a48add01b6234427f891281072484390804d122a021c491875d081e241400185db1e8e020c497814d1232253c4a0866310720d5c48940839246013448a875d081e24140018543124e13847a38721010e18442ed845b096e0fd437b85fb0bfa0d245b58811102e25042bc858b10fa2714519883911ca217424b8b7518e2370c0e28aa70f8a200c2e08b9507aa1a7467b829305fa299c04182b887eb241402689150eba103c00185db1246150c49384e1096e246422d8f470e42203c48e842d00e6295c2b2887d138a11c45ba8c711b861d940e285c10d8220dc08c83f516f11596491804d122a295c039875d081e24140018543124e1384408887111be0d441a4850115ba036c191858b12261e2c27fcd4b10b111c61e6845b10fa22dc5ba8c7102121d846828374885b116c2708721085a11c443e879316ea31c419183250b82132e3c68f6e88e3204446f84ff06a10dee3b08644810f1d74207890500061de4043414d925e19ac745837b127209bc6b684cb1e21021e4918471125e19ac496804d122a1d742078905000624c40a6891907b60c7c411824f12260c3c0e0868d0c3a185c04386211242184c02884d713fa194413e41c1863e0f6c3908aa71ce633b446f88e5011a257c4e2886d193e070416c8564810f248c496847112621d74482804d122a103c001814d12320f6c18f88230856184c1258253049e1c844978857124e1c6404388111156237c73f86231af21fea42bc42b09c2295c6314613809a) (ReplayFast.packedGroup 6 0x42405b88b312160ebc2d18aa5175e0e5c24f829700d636da459c1f70196050c3e7893b0b3e0d42300c03b10c2244c1e683390bb6180448583af154a2ebc615849e81d3003c0748dea8c03116c33085f5109207dc0658595006e020c125860090c30f741ef8a61049e23ac328883f1356106c6868c52909310ac2708af114ae380a12fc3391262248401d81371092097c04d89230a760d6464e80ff01d6244c007869714c2099c6468cff11ca388c32f866b125e22bc66f85f519d5026e38e8e05067200ec04d892f1a56215e6d68b4081373404137866b013639d212fc33906be24c43908921007604dc4938c9d12261a5c53088df11ca22dc4e288af16be1d942df825f125e3a2c1378bf906b1097e2fa86611b86278446386c10c460924214825e90930ce44988921079a3594497837b124e2aa454085978212165c491879581fe0d622cbc721007634ac6ff8b4086f70ce41e68d65125e19842fa845b193a244c53088df116e0dec3ca42f18b2e0bc23e2c91303ee35ec48546138fee1f1221dc721040a16e44ea85750b0a116c21d86c10c26320a3eac0cb0faa2d42317c6ab0c5d19fe3f6867e901f1cfc771461391f223c447b883f12d2228c6a38d4b0c2510ee42c89e3108a00e426385e7114e227c3d1884f1b2210ec23e444d867211323fdc3dd07be300472888eb154e352c68f869b13c51fb60fb80cb181119fe19083d50e4220d441b8829138a24ec4b4838716be25cc5538a050396157c05f867e8f8b13b456088d51dcd13fe089895f10fa13fa3a0c3db12862bda37dc1f7019633e225bc4b70a291b9e05f8e3e8d630f7c1ee8d088ca3298417e88eb0f3226ac68646338b3e20dc3e7841b027e00e410f459f8496094c127859e8c271d5410f460987b634fa300c5f508b6198426880390b2916b642c8d0311a21e2c01c80bf168916961258253049e07dc0658415106e167e49d896906962a9c6bc8d1f064a09522cac147168a1f3437c887d116e0dec29044d187ba044460088d11991020e33085f5009a0f741ef8721006e00e410f8c011cc23434043808315ad0bb617684d08acb07dc0658a71082915264e2895f0e5a32d454b4529942e146a27fcd2d162d134647184c4899f3afc4e544c58b46277c25bcebf01d2003a254c3db02263332238c333089b0eac4c5442d875624721b9c0fd1bb6349a1a3c0fd166d0a4e27685a313be337c75f80e9001e115464588e30e8107ee2dc8d3a83df15642738520838b1c84408893b138a31b45d240838d2a020a0e0c4d10d663122043cd0d11a232fa041c6f91dba2dac347855b0b25013634b8d74808f044c4af8c910d620d9a01dc75d081e24140018779120a1d7420780030106152401d804d088619bc02389f90c69013601d804d122a021c482892d049e0656489808d80a219d44f8403b926224143ae840f0006020c2a4803b0ce22904711808d0c0e18c43468aa711be257c373804d122a095c1338e7d123100ee4988721009a245404389050eba103c00180830a9213e42ed892d038224741ea803b123206544af89c502aa2a5c5af85ad021216cc4938e1f11ad065619083d50496094c3908811106a237c4b98415154e1d2c30b819505261efc0a6c0ab0fd500ee0e0891d07aa24b44908931120a013448a875d081e000c041854906be12dc01d814d124e242c33086fa8383013448a8087125a093c489830f01061d742078905000607040e281ef125e36bc711890501062d940c9866b009a24644988721122a1d7420780030a920e0c28a870109da118c5ef41ef809a241448a875d081e000c0418087125a093c489830f038a24640e089310bb617d40f784df03f6002c14c821b068e15c47118b8d191a237c12b895f10d90d1e482875d081e000c04185490a25086e50b845509720b3a0fdc04d122a1d7420789050006176c49881c10106021c496824f12260c3c0e289190bea07bc26f89210cc215240c9892d0a2a145c67885950b3e285c346849f05360b3a0f7c31f0e4212a446787eb102220d4149894d032a10520e2c549146a064c0e2826b1c0a09e43808f30838b26546c08f7702c507060268915010e24b41278913061e24143ae840f0006020c2a483cd07b6246451a8339032630843808dd11e62336c1b982788327039451f40f1888619cc52984cf190d0236078899b001d021e043808c81e3113c226408d809a24543ae840f120a000c2ed89310e42023448c83db063e253c5b58811128224ec4af89c510722394149886d0eca105455381fb03de347c2c882e51185023604689050eba103c001867503890236026891501061d7420789050006176c216808d121600ec48c894f12760a4a01dc0030b4615240788383192e086c64a803b1842058c090836f008a012c0078e6f0fd9023621689310e42013448a808d12320c7c4a78b6b102225042be859112be271441c88e510da327c5af8765082a2a9c17281cf0cf20702046c083011a184421689310e42013448a89050eba103c0018549096e249c2318cb7125e11c43a58571068e131448e895103262042262c40f000615241ff83fd132a01f4025816102c60dbc05d8f7f180d0d1e20780030a92266c1a380bb01ea301c00782f904ce3a74521447191be23ac4e2883f1356370c20a8e551ec10d1e6598470832728142c88d1f0642)) (q (ReplayFast.packedGroup 6 0x1e8c0028d91010d13ee44388eb171a07bc27d408787ba20fc3d1841b028a0bf460080870221139e002845b07ba00dc01c8c01010e0444358878b102213a462b408791a21c8412385fd0692021c4a084e711ca13ea002c1f7019600140a38b451a221f44191824d10723da42684005819607dc1ee83df07aa1c8401b803918020e7426887fb0fba001412385fd02ea139c043463380e600ec1ea891d067204dc309c35901fe03ac00782670ce233fa2cbc03b07aa24741e689310e4213845ea8dbb1216157c48a85970c031b44489459796ae162c2bc80d307ba0f7c39085970b821f3c0a3820118a617ee4f189b312ee352a2e0c0d31c59165e1ee83df006e00e460089e3136623442fd8cbe8abf1a7c49844fb954e2e346a584af0b2513de47183af037636d4428440b8e9e0dee34d869310bd046627681191c46097e39e88d4823314ec2768cdf0232184a04dc57909c62c82039c931007624b4039892b040a026c48c83db0bba2f4c5ea8139122a2d0448e825f0b6e34ea09cc3db040a1c8418f84150e8233b469d8cc5106a094c34a868f017e225a04dc073125624c4496803b013624741ea80e91246102c5e98915068e242a074c72107c600ea04dc03b00e624ac1028931125a1c8449080e902722f4c485809b1246113448a8651082a34ec41b85b712d2342c6f48d7914962a9a04dc03b1a82026c48a413981d201cc4958931007607ec49340e9867200ec4908073125608144968931026e1d7420783cd01d204e448a857310c213b4489813b1216238c1d7894300d616a470a8ecb037206ec0078179045a02646e9413b8e3a36143ea85b3021214e438d846482730ce46b28a811552165c49740e9879a00ec4908073125624c44968137124e154c6c4837b17aa242c48a892310c2244c041c94311c616a40358ec701d101ce49689310076176c039891d07aa04e4491840b122a04ec48c832706222c5c4938e1f0a761524041431187aa1c8440f895f104220ac4b4883511e60e1c6bc8aa7171a303c5af855f1b0504ee01d8931125a01cc48e840b122a176c09c8923026e1d7420783110275102e1ea8721081504ee4988073123a0f544968721007604ec48a840b8cfe0c8432882dd9d5a30c42098201043e0b7416b8e170ec904ee49685db00e6247409c8923007604dc207833102760d5454383c886230cc41aa871d09da14ec59b8d2701fe03ac1e48aa9001e099c0f1840b1a7a361a09dc75d061e0cc41ac80ff01d6003c18882670dfe09e41228053052a01dc2058bf7148504e649883d50e42248401d842b13e6295c09d89190272097c0f8820109ee39cc55d86950d1e20d44f189c51b86055227bc3d50e4218040aa88df14c213ec6bc821f0f1e0b6444a85c31c65097e19383d50e4233b420a869509ed04e62158a5713e60f5408989af027231346188e0082772484215893107aa1c8401d813b122a19fc3288c1d153a30c4209820111e22ab209dc13b0a3a24c4490803b085627cc4858a5707aa170461884150826080417c825f0c031c842fa86611a56087c6e189c31acd1706390803b106a20dc41c89c512d21f445af8a6109f635e4489878f077a22541ae85c3017630ba09dc931124200ec21589f314ae0f54493813918621054209820105f204ec12fc92f04de19ac13d413b8e421984695845b043e1b1416c864a827313843908835106e20a44e2894912d2319c5af8765143629842e080c101a22002041cd27106a303c48540738bb624c44968721124200ec041891907b6097c48a8609063e249c03989231c3e14ec75c8811106a253c4a684150826094c125813903e208045bb8d0880e718241ed842b027633040698823153a01cc52b810f04a6092c47887851c062d7c4488c3484bf00ec48c85db126224b4199825f12260ea414989230f8a0d6c07f80eb19da003c346830f14f10a4e48c83db0076215c498425f86660f6c01d872114c2177473688df03ee07c410082fb138a242c03a839d16be1d941d588c9112a097c62686c7092a170a12fcd2b1316248a041c92d1262248401d875d04be2454300871d010616944858849125e18cc491853b0ca20a4c489465194c2093c73688eb05f6194441f8c4e8c6700ec49885a51216034c3198b9d1225212601d85a5121614742fa8661009a244c47186331246387c29d84c48c6710ac5ab8a9d0ae220dc55e88bc810724b412f8915067224c401d83cd10c2244c041892f0e360424319890b0da30ebc4614633916600ea041c03b126224b412f891510c2244c1e686010e3a14742ed89210c76119436889231c3e14ec29a8109025a020c48588e31dbe250a041c86107ba0f7c0fb80cb0c66032c0fb8083134d1b46496803b10c2244c390842b16ae034c7a38ca7153a295c2b8858b12161a3c3e788bd1a0607ac62c46018076097c48a89311242249c2318849124618042d2890b0b4624e44978995122609bc33588bd0cae1b44108499594c2093c73688df05f619444e28d36927300ec4938849124618042d2890b0b4617d4330804d12260ebc45e821107fa230e6158942917b238c1d7830f1272250c1ff83fd00fa136c03388bd118606da4a1c3af06722a945d7849e92730ebc61548c382fa003a2d2c5a50ac90136127804c8c0300ec493884912460ce409b83cd10c2244c300892f0e36) (ReplayFast.packedGroup 6 0x26b44938395125616e401d82050eba103c21d89150ae624b449080050e8612bc01b804712263acc187899d0b4d011e1278f8c806f00ec0028921124e24b421d8915072a24ac10284af0eba103c2b98743079a0f6c48c80371e9a244a01bc921125a0f6c48c8339079a00ec09b8005124e10ec48a8395125608142578735073602dc38d892f0cc217d43ae840f0ae6114c2a987430552093c01b890b1d6a0d5c02344af87620ecc489890b049e00da23dce1509ed10ee4938005072a24ac21683ad07822474755890a885b16e401d8a4919a224621faca27162e26c466943958ef200121c7c83510fa27146f242ff97d2379c23d41e19a722fea039c341001d00de2dc80cb103a0d4401b8819102e2ba445189530286129462f85e7021a0df423c84750c4d011e19c87350b560ecc74d875b073202dc3428ca306fd001601d89310e4201cc002891907b6011c28e81e112260e3c48a831f0df60bfc48589231c3e0e54495820515ee34ec2db8cc50e8233b43d28835017e033c11989c50fe209521cac31f0a76277c75c80bb1c610e3e002891907b624c43908073008e078448981ef1246147470f8087106a27143b28b5f106e25a43088aa7171a19e425785590d3907be498803b1b5a242c3388c7d12fa0ef4073870d06b50786023851d000a24641ed803b126201cc0f089231c3e07bc48a831f0ce20e3c29d892b040a34ec2db8cc50e8233b405f80cf048e24fc1bd438f863e0f6c75c86b683df001448c83db126201cc01d80470a3a07844918e1f010e20d44e28b5f0b6620dc4b48137154e2e3434685710ce218c4585863914ba290438284651dc614e44dc856e810f00ec57b8415125607dc04341e187b600ec4988119122a0c7c5ab8b470af2250441c813a823319c401d83db1b5a242c39083e31482046409d8835106e257c4e2896916be2a9c6a5868d0d361e3c3188a75112a1c3407385c306b6311c216413b8e420f8c20a841303e2080417d839d0f7222541bd85c315b104662ab8a57093e1094074c6ab0c71021e485853b1a4d011e002891907b600ec49880731242249c2318113199a24ac3048915010e248c0748913008e20d420a81eb03ee242c2d180fd1af60ef462e89bc808f13fc0f0804681d3248c01d83db022633343388a41008e20d446f8415154e2e346a581f70d1a1a6c2c986390aae3b8a023c4ff008e116c4974087807624c41ed89af0ce224bc0238b0b11be307a002c93100e600ec00280870a3a04ec48a80e912260bfc4918e1f03de242c08c891d0cfe0c8457b892b0a7613144ef82670676181c05d824506960a147098810823300ec4988073000a04ec48a80e912260bfc49181ef1216021c38e81370672238c08c8e1512563b2c57b800f106e113c4b48e8f16a90bfe39086710f6a109454e883711e21054209876503e2080457240e9926204ec48a8073010e1474002892101d2248c0f7890b071e0bfc48e438f807619c428e867f064230c457b8415082624ac10082fb17c6168c1ce88f1112a2d7c2e18a410aae3b9a17fc073124224c400280870a3a04ec48a80e9124600ec33881ef121637246458e1f0e3a04dc12f81191256081457b8d3b106e20e42d985b712d21f445538b8d1a963644257857110b223446d48cc51dc602ec5aa41ef926204ec48a803b00e6021c38e80050fda2f4c48e892b06720462074c03b01d22d5c2bc858b0b8220dc478841508262d7c0f8820105f6296209dc93100e6021c38e800500761d74207833106aa0d641c780e7121636b47a08922810f249c490807308c632dc497845b0076001430889310e42021c09d891503f60e541fa843b082a104c0f8820109ce23c447b88f512d2214c3f98aa7171a12bc0f785930cf619e417f821e89cf370c10f443b8e4220d441b89c512d22d7c3b28aa7171a16fc3608ef287eb1c840fb80cb082a20d441b89c512d239643b28aa71a3e1644744439583f60e5427d883f1356105420981f104020bec4768798872b1c840fb80cb0aca105441a88371072271449d89691cb21f445af834b154e347c2c881430a3e1bdc1fa413b80e62484002892708c632dc4978087124600ec09b83310c25021e01d861112621c845ea855f0ce224545ab85790b1638945538e3912261a7433c8e410f6900161af80731262248401d83cd07aa247419c80050a3a1c7404389231c3e04644958205072a245409d890b0876244c47189431c2a3b5a21dc20507ba0f7c273859511d62a9c5c68d4b087612bc2ba87cb17d62f3c5a689d10b591656102883f0f46351c0a3814505fa1b9a273c3dd07be00dc01c8c010f7210ec47589ab1a92343221dcaa7171a15d41bd43958f2a2aa2043c3cd07aa247419c803b010e242c5b489150c022d5c2c5857901a617043e78395007230fa1cac3dd07be17ec60040878e4200ec6ff8109150100160398463196e24bc490803b124e0f5448e833907ba0f7c1e686111262165c4918633122a10ec49580051226021c48585a3075e238c4a18e150d7201ac5898da7072a06e2043c45b079a07dc0658087028e2d143e687cf0dee1be443e88b712d216542908525154e197c3b081090d1a29745a74087819607dc1ee83df006e00e426883230696250441c821f0835001622d83dd000a139c27d89ab010e08046298d0d0c97093412386b0810f))))) (q (q (q (ReplayFast.packedGroup 6 0x23744a6810f102225040e289c5107224bc6e18abb1a521052038c155124e00ec0698b9d0002135c39084cd125e01c46d6890b0416105420981c103e2080448e8bbd09cd082e01d80d3106e291467941c1922600ec3908415082607ac0f88201117a139c2b88f8a80e300ec0698b9d12260c3c00086750e421d741e683d507be0f7448e8071121604041d78aa500d61acc16886ed052e1b5a038c0d303ee26642c788eb107e26ac3f4841b00e211420aac03b01a62e7448985db0e4213843048f4716ae026c48c890b0ae2380c5788425038204040aa891d03c3307433f8973064207c410084131022087c41482d7153505564a188bd07fa0842080c3cd07aa250c48e40ad9246000426b892d126200ec080851d0a82078405689191b5a242c0aa891305260ef448e8c2b041624bc38c8461178e2b0424f420b864e244c18780010cea00ec6d687210bea082c41a883714de257c414896918ca15e42c58c471b35082e193803b0e422aec20a8c310402139c10f88f905ae20bc1c2415580761c842ee8a611cda0bec0f88201121a237c47588e50f72271441f879f11961d9409d84950af2138c36385f5119e0ca46448d25041502b60f080010a82147449184d7125a00ec0aa892f0bea36b448586751c5624740568913061e0ef413d835d04ce039a056c7210076298473682fb11d620fc20a813b121a15e427180ac841710d454641e180020f341ea83db123a24641998ba102ed05562308c770cd209c42458491001e110422b41019262249c270803b0bb61c846dd890b15120eac1de891d12260f545308e6d05f6237c47588e505fa20a44e2883f0f461e7c5af8415186216fc48687b9142a2264465810102e20cbc72980c104161ca42c58c2c820313841c4838d051a349462840ad9642233c1968d24813f0f6c69d8af70b6620d441b853312be25a40848a9306c500161ee83df040a0012043c1130b720fd2038c085034100e61d98101001a0d0405a80b30e2214cc307849d0d12175c0f383a0806f05d40cb4005819616245a88e5911d620dc4d587e9083611440428a1c800300ec4908001122a001448e83d50e5a0c841ca892b040a2bdc41a8837107220f441489c512761f4445183871536309c3b287671b2201c434082e30b6e2fa42f48037046a254201bc7890f16161c42c4005800a00e40f0803712261cd475785a70d4e0a6c18782cc806f001401c81e10e6a00dc7b689d90b4d00de0008915055200ec09b8005006e00e40f080871256081427c8743125a093c3a0891901260f3402385650b66242c75a8ae0812713b419c871d13821cd41cc82430d120bcc2d3860f19461d6c1bf86e31aa214b432b40878e6a13b42d0853b13ba1d6c2898ebf09721ad435785cb11b2167408040398076000448a8921000a103c01c891d07aa1cb419083951256081457b8835107220a44e287d1070e2a6c61387650ece364434082e30b6e01c4043891317b20f0c11a85651215021e1548289078a06443c44071817e02b40a14039800a078401d8001122a00dc3ae83b3121607dc0658039072a24ac0388af710721f440a181090ce21aa45368a5d0c722c2c3868607089e119400789cd0a1e1922038c395007200141d88735006e0784276875d079a0f6c48c871d06723ac44e088d508ca181c33886a900e204b4705800e80e30ce438e837f0a72328c03840398002245401d80050766242c06581f70762244c01b851d124224b412783511032205c4a08ae90fce254c41c877912561d0457b8e61028624641e683dd05fa042419c871b1db224bc0cb82b7118d000601b8921000a00ec1ca892b040a00040f084ed149224641ed8039125a024c043891d0e5a0c9c6078835107a257c41489c50a92228c72d8385070e1d9c3b282df02ca16cc3408be9106617a43578571140e143c54540878e6a0ccc7b6835b0b4e144404f403982aa2474396800103c2292448c83db006e13b41ca892b124200ec04388351072271442787670b6e00e20aac0011401024e27c874312163ad4049400180760e544958205000a00dc1d68d9507822474485872d000207842768c3d106a20e44af89c50fa2055448c8e5b152e1d9c3b28257021216cc35f8b6f08ca14e437f8a6c83c30e545ea8922800300141e0890b075a24746ca803b12420e544958205006e24b40008c3d106a20e441e87d1109e228c62f8155007224620aac71d166e02ec07f80eb0286003c0848a5080731cb44e287650ece257c0aa8e5b152e19846e186430d82096c08582fe800300141e0890b077e244c1d6891d1b2a00ec58488390fa220dc4a48835138a20a449681f70e5a00dc28e8921124610ac0668d61028e141401c86f909ca0e141c382b1183200041438ed8806f001401d8927006e247405b8779125502de1ea81e0812703f457e4037806e00ec49380050e861cd41ca892b08a608142dc80931eda15c475a85e3114e20fc61e803b040a16e42f188a70fd20f341ed891906720e6c0b2819b019610b448a4093872a24ac01d80371242249c2318005075a0ec41d989151226242c20c8919196e24bc22d8093071e30f2049c5b90126116c065820507be0f7405b8351049a091c2684093840a00e417e84c700b207f404988a0816f16e4408881910fa271445185211ee21bc454a4037924e00ec1ca892b040a) (q (ReplayFast.packedGroup 6 0x14cc097818b106604642d387530e2218340078f411e19046666f84cf087a1cc44f34101800a010c000853d124e3aac7bc891c815b1c1c42a8730813f1cd41d6875a80e31de40024043800a15dc4914005800200ec498807109f204ec49580050886010c48c83db09522bdc4938e1f106e14f475e89690ae2027c3a786ff0d1a2dca021c931000a00ec09d892b040a01c40008043122a02b40fd841517a619fc4858119123902b60568071000200142218931007604ec49582050e420f5448e8101121619cc08c85b913aa15c40ea4119867213e44938e1f0e3a3af4732825f1ba904061ea891d06720f340218915007604ec0388001000a110c498892b040a13e42c480cb16a2362472c88eb124e387c339883713561fa438e8ebd0c72294c0e2819b04be12f4382891302ca3b1416183a0815b24c4002803b027624ac10280710e42000429e89270b7236244ea890b0ae2020e33984430a16294c28c86071c29010e0388001000a07041988071126200ec09d892b040a1c84000853d124e16e402189eb0b122a1c485404380e20f5448e804308e2242a021c13b125601c4000853d124e36244984005807604ec495820500e213e4498892d015a245409c81551232244c021800503f610545e98d3b124e387c33f890b0b66364c48e88e316b214cc04183fd001e0dbc5dd8e74800b010c01d8931015a24540aa891300e213e409d892b027224641e683d5000a2474041890a808700ec49880ad122a0554489807109f204ec4958139123208143908001026e103c29e89270b7207ec6c480b713aa242c48e857111c60ebc08083391c2a084421e806b001e06e40dd8179045a010c01740ad926200ec09d892b040a01c427c8001041602b448c83db0bba2f4c04389131216387c73189bd1af502b608c8931007604ec495820500e2000453088eb107e089c0568416844f24c409d892b066201c400083cd07aa2474226890b1b12249c38e8ba11c0a3662105c13b125601c4000803b0a7a249c10584a91231082e038813b125624c4000853d124e36244858331041635ec4894211827624ac4988d89121616e401d82050e4204dc20789d5016e15c422f891c841704ec495893100e2000429e89271b12242c53088df138a11345fd891c82770004038813b03c207be221866f0c6907862a3870b0c0a388c49a41d5941224d20e2c03b03ee032c20d835105fa192a0e0c4430ce618d464386071e8104ee2ed807109f224c4000803b0eba103c496813b122a055448981c112320f6c18f86fb1216071448e867f062210542098c311cfa08044c941c58b46151c47183af1c2a2cec587844505e2003a0e0c03b125a24c409d891502aa244c00080710a8e1c840e085a51216071448e867f06420b720e2c5a30106238c1fe8e15042213da0e0c03b125a24c409d891502aa244c00080710a8e0f341ea83df07ba2474041890b03ee032c0e0841b1cc2167c41b41c180760554489890b061e000433a84d7019607dc48e83390e4204dc3ae840f043e01fc04281c111d623e45c68aa70ae21a3437686bf0ec616cc2f8822703ae075403d871b0dae0a6c3bf41c193561fa41a8834b0342065c12983250afa23443ec415590c2194209dc931125a000403885470e4200ec09d891302aa24641ed8b39121607dc67684150d1a20d426b8675061e27145c086ec82ab24b409d8119922601c408c8000827724c400080710a8e00ec53088df138a04ec48c83db0bba2d7c0f581f70b66242c26b888a827724c453088eb107e01c4000854700760dcc48581f7083602b617c86750159046633a830f015b0cc41ac827b01fe03ac7c0407192462f5449880710002248c33786110e4200ec0e08155123202b448a80d304163a844a68927102225042a089c511ca07143b28b8d154e24bc36085790b161a72056c931124601c40e080ad03de244a056c0711262248c0e0803b02aa24646d68721015a24741938119106a20dc4af882912d22a5c1c38b8d154e15742c58c5a8233055448c80ad123a0c9c01d81c115762f8c40f8b17023102b60e0803b1b5a242c000866f0e420ccc1d5835b0176039c3038a75015a18d43468557084a1d2447588e5107e1e7c50d813a82ab070401d8155123a09c448a80d304160782138c1c1007636b448580010cde0cc4138891318fa0ef4073835a84e30cc40aa81c1007636b448580010cde1c843ae82a9164605dc1ac8a410dfe01ec07382a504ce09120aac1c1007636b4485800102aa245410589130d5a2bd418a420b8076034c1058837127625a472c89b31a9615e42c58858841700ec390820b082a104c09d81f104020bec5cf87988417034c04d8b570b16082c41b893b129226d456880231435082e20a841303e2080417d8beb0f3223ac4d589b282ab00ec00087210eba05520e0c721000200ec3ae83d507b6247448c8155122a0704485820b12260c3c3568101075e2baa105c03b01a6082c10082fd0836299c41b824d1cb2162c4da420b80760f741ef872118021ee45cf89b306f62ae20e0c03b01a60f741ef83d50e4207dc4cc858f11d620fc4d587e9083606842bd8da482ab19bc5b48b2312161c7452e89270d1a138443c40ad8cde181c60b8a41093d01c64918bd5125a248c4988721000200ec056891501a62e7433a8155124e1504038891907b6) (ReplayFast.packedGroup 6 0x2d60aa833307020f3427c8137025e2aac1cd839907de07140de81cd017606ac05a8bc300160a74150810300fa06040d481a3093e134c0518031027e1f3c4a489690e961d3c378868d182a141a0eac5810233046449941c5866605541ad41478666055409c401780260b6c17e800107b2051c0e088df11d6239443e87a30f3e005c270811317121494280814501a2351200bc8e9114623943cf81550666005c69787b91132172456d8c1a8383017453981978d361d3a0c5c0170f72017420541558756242a086c76d0e2a249a00bc8e906660f34097810d0f720e6c44c81650b8e02b41bd8016827708ec1b2401786660f34097810d073223943cf88eb002e04ec06884328277237c19983cd025e04341cd816501621ec409d8784802f202c3d18adb002d051e1ec801305b60bf400085790b1629cc47588e50f46202c02fc05f025f1cec499405f8f721ec42c585790b020ccc1e6810d0732217c1bd8723025e005e1428143028e017c15f8017164a04ee118813997860d6a097c0d109fa349464485ff0fdd04663b9890916d2245a086c3ab121e04063b9890880270f345a08101106e004c16d841a82030334080401380262d02085c1c9010a0fba080c58f0fc225a40cd899902ca1c7c51c89128027163c066801300c3106c41b894912d22c9c4cc40138b1e033408088eb11ca1e8c3f4879f028e06842848089002612b403041018b1e03344cc874f164e21ec3d187e9028e0684044801309620182074cdff0de22c1a05bc7e5113a34ba056c7250af21ef204fc05d15261ecc4a3407192d201743a5874f16f21c8c255878e80bb1c946204047865a0a2454d404384ca091201dc2e50ec900ae25d802a807315c475140378042036c126835080433cac3c54015887e03a2002c3311d0900060218001007224b400280370086000401c892d0886001475e8927002a00844954015802a24641ed8087007500e601d801512320f6c002804300e2168449580390b4e011c4898af7106a20a43538919061e0b344ce8285123a0c9c54d40478086000401d801512320f6c00280710b4224ac04389270a7a13e470f85ab17ea1d0c75a8571007230f441b87e1008e068405d8517088a0174065891480bb26f41ad40478002010c27c8015123200ec1ed80050b4224ac04389270a7a1d0c75a8c3d106a257c4e28047125e016402d805d01261bcc4dd409386c20d8c12e825b164901c600a891907b600ec02184f9000201c44958087124e387c29e85150176024c7388914812700140218039000200ec00a891907b601c44958087124e14f466f843d0e621d6c34684f9084a1e744858c3d106a20dc4af89c5115a011c49785f50c46024c396863f1cb5024e000804309f2005448c803b07b601c44958087124e14f40028039015a244c3ce890b187a20d44af89c5008e24bc2fa8837115a1f8470f84cf0462337c21e87310eb61a842ab868d0a2a02ec21282050c52188c12880930216043c49f878d0f161f740ba819b032e161c159885f0bee1b044e4409386c60d9c379863e808f249c70f8a628073005448c83db008613e40028743007600e448a80470df63ad2023c015123200e448a831f07b600ec02184f9000201c449584a9198a249c70f80bb167d00e600a891907b600ec02184f9000a00041d6891d0e5a0c9c01c85a70b421d4c3ac892b09522bdc4938e1f106a14f44af8829138a2a5c54d87650ece042414286bf0b66024c3454039802a246400283ad123a0c9c39683db0076010c27c8001008e24ac2548af7124e387c41a853d0a2a133c4af8829138a0d4c54b8e5b15361d9c0848257050a16cc01c40938dfe14ca023c0010086151c00a8919000a0eb448e83270e5a0f0448583db007613e4607883512be20a44e28a971cb62c5c54d87670212095c4938e1f050a16cc2678b6d00733a0c29940378b32169c3578ab2802b00040028043002a110c35489fe8043151c0f0893509de1abc5b94015800a010c27c8743000200544858eb50042244c1e18eaf0ea21cc421e806b097d0086038892b007608140028743008613e400a8eb5121624b401b8021122a093c749891d0e6a0ce43ad86a109de36a45d785b3079a011a010c92d002a242c0388037125600143a1804309f23ad4000803b0eba008448e80b7124e14f43ce402181fa1cd4548809f0d4213bc0108da90a7a176201bc92b0076081400283c10766245448e824f1d25005602180050e8600ec0fb8071020224540658c09123a00dc01c89131d66169c5cc83ff002a267201cc037125a01c40808915125600ec0fb80cb181224740218005000211a4154824f06a2299c2b2881905fa0bec1e683df1146024c3d0892710c6043201bc92d00e2040448a892b007607dc0658c09123a010c002800108d204dc3ae83b11226093c1a88a670aca206417e82fb07be228c3d08863006e04343ab8038821b16e42f384a5099100e619c873509f2249c70f812f0e3a145475f89a9007100de01d81f70196299c17e82fb0aca0f7c3d88a1506a2206445187e715d23024021800108d214f46888c5f0286249c4c6810d00b600da056c0ad1d5d0406495803b03ee06440808119149104be27c89271c3e1c744e04119866224ac002804309f2000401d8d95075a105448e88350e5a02dc4e289271c3e1c743b385b316b2))) (q (q (ReplayFast.packedGroup 6 0xbec1f781d10e4a16140e6885d10ca05142f38479099106fe102824f0d2e004c49189831ae60d440df86f7064623ac47288e90176033c17e82fb107e1e8c45788a31a1210543148625039a0744212851b0a7a05142f38479124106fe12786971ae63434475883f1016106c20982bb05c2314a088c1f1126208ec48a8013124606fc08887050e0e1c7c39d87390e6e24747718519017625cc4a08ec90c6d06fe00989230b52166c5bd849e822307c44898931047624540098923026e39742ed820502222474393825d0d1a1a4c1148927037e351c5e78837127625a40fd8d1c837f1a6c34983210e4e0bf417d82b51a2a25444ea8811128215d44148839037e278a114c6711b92322c38b84ed1d7a3ac438888d508ca181c0078e151be232142e88ee28223004c4918931047624543388dc9040a0d7c3ae838104be249c01e86930d3604446a38bcf106e24ec4b481fb044f21643928d1c83f723440fd41118d361a4c10282fd05f60ad468a8111102220644a0887d15d2228c41c85e70bc610542ba83ef10ba07344328527028a11cc2644111840a0d2468686f310b215d44ea403d840a00f41148d46807b081417e82fb022200f4408894110fa20e447284150e9233bc1f786f11f05044610286f30df21d2446f88eb10fa20fc20a8cef1f060fba01ec34b0692033c05f82470222342450f85bb0f4e00f41138748807b237c47588e910fa1e8c4518527028a179c239803c84bf13b474c8607001e3854765425d86421c9c3a48ad311be23ac17e82fb105220fc4d581bf12e625443d880cf017e0bba11dc013068e248a0f8c76f03e108b6127894e844f1c946a587490e9e1bcc2c28226845320dc4ed8ad3179e24ec2c285750de61c8c113c85903f70d2c05f802083e339741028913123224c40f88915063e084417e82fb1a9a082c1b18415021e20dc49d81fa842308146a38837127625a44a7894d1a96091c12680bf0f1624fc68e872506f6251c2c289da84170f641eb82fd101a25dc0fd41f18026248c1028471123a0f3c3938415106e25a40f88a5f125907c61e78327040a105441a895f162e249c38a872710520e1c0b280131c3e248c07e8671148237240f889bd0e22181c007894b13ed080612788c683f7253c123894f049a34220f8c7050e0e1ce431888cd093d07864b0841483ab248c0848113124e387c29d85cc838b094c6ae41c38ba630120e0c71704d6101c1bf41bd91c632941cc839b001e0a5c0bc8ba91c9100be020802e80270004009893281f3257420a40b5816a1052032c0cd131d004e03280cd03ee004c20a88370ede1dcc07c41ab960624820d4c1a109621d32032c76f00c9051e2bf896280cb24c40a38064834710041bb41478232051c498418b92e21d220a3c90b0756004c48e872707c604ee0008e5e82332a244854101840a397a07cc9310fca24aa009c013013d03a6044898c8183160c0cd401380261dbc49840138002004c49940b781122d1205ace59106d02b60e18e6a80e301744a34013802601963b989151a8224aa030cd25191204ec3f54013800224cc0388709079a004c38f806100ca249c495894510e5019638486fd06f2373c39b87391cea103c09b8ba1093e2aa455b84d500ca01041ac80a301f208a2009c013123a0f3c48c407180e2027e000893280e3004c48e83cf079a246438b891d0e4e04dc030892b040a16044ea874b0b66237c472876d10fa1e7c36f86dd0dc21b3c369892f0e2e0cc427c807106f2249c2a8846702121384292850108b61094245892080e30cc45548dcb1e150186000802280bf2adc5c740238bb6397a00bc58b032d004e00981f71682004c10281f7000204641e6801308220f5c02f8113000207dc030820103e20ccc0aa839b0732059414280170d361a4c011805d13c5008e08984e107ae081410088df11d623944af887d0f461e7c5e28023185a2434392857901a23494644813b119d005e10081f1002e01746a5874f0b16278a00bc8df11d6257c40582bd0576314c486801b002e322474b405f800207dc102820103e2314c02f890c80c31cec715890e80bf1ee41ce88950b8e0ccc0aa812f07360e640a38165050a08c402f837b00ba02b4474405f802e01746a58ca10e9d005e46f88eb0162202c3c582bd00360aea009c0170b1e0334030801305b60bf400b858f0702017c0e081cd01d1017e16d858f019a23ac3f4819b0342072415b87b1142a302c43c402380020f645e285c510ba224200bc013002e106c41b89691a9620d443e833302aa008c02f8adb0fc9017e4b4805d000204641ec8bc50b8a224444a885d0b1601c2011c017083620dc4b4805d107a228c000802302321604697807103a2350a011c017083620dc4b4805d107a228c00083d90046160469780711a85008e1ec83d7000205540098017083620dc4b48d4b00ba25244028839106a0ccc1e6812f07360e640b282850162051c118805f13b61d2c0c5869b0de2251c06880570a0e008c15c405f86660f340aa812f073224cc0a3829d07361f4402f807f00fa05e40804017802e004c16d82fd05f20e0400081d5016a068c02e8d4b0e961d3c0e086ef0d360ad40e681d11a6202dc44d88a7113a030406888b70f462de40a2837b10ba1ea43ff88c5007a1b2423b846f0c8a0ab4131809e834723a44518ef71a5d) (ReplayFast.packedGroup 6 0x22619e88a8810725a45a9403d846a1e02011c76f007a0aa449880b70e2e03e448a80230ee624ac10281f7123a04fc05a890a80471d7408083cd126200f405b871701f224541af801312461d7409b80830e121c1c38f873b0e721cdc48e849f07a20f4c011892b011202ec06580cf017e222448585a90a323b8c21e844b125a154c28e8379023a04b46f48c4b001d022601e82a9016e1c5c07c891501061cec0de891c810724c401e80b70e2e03e448a835f0eba1dcc49580830196162472c81f1106e106c16d808911d62a4c1a588190fce28740858bcc81130b6c06589ab0fd20d441a58a1d179a0c8c00d808503923422041c77312560f34498803d016e1c5c07c89150026248c1548137121604fc48e872706420f441e98167124e078c05d80cf017e070c50285710b0a15d404183491032250457488a31072106c10f87550b661db4367892f01122cac0a2851f020d020e3a4868d1256020c76d892c810719c404183830c61070e498803d016e1c5c15488df11d623a441f87a31146106c10f808901221d540a285e90b6616d428f85850eda1e4c3678b2b125d059e01e80b70ee6242c09f891d07a60f44498872712561c5c07c891506be004c491875d026e14740b380cf017e047450287490ae216142ba868d045224b46f4837d0f1613ac1258106823b02fc15488eb11d220fc3d188a30836087c0448145012204743aa85e90f8e156444985c882cf00f405b871701f2245415481bc816f24c40098923007a0aa43ae891902ce02dc384873b123a0f3c0fb89151af6242c0df8e5e82cf1d7408040b7923224c40098923007a0aa405b8167122a07dc0f087a50df62474084811304ae242c49383af11c638541878a0b04f6003c3718e4882cf246449880131246105441a88371072257c41487e112d21f443b9892b061e059c0e187ad124d070e38a84ed0385059e0098923055202ec4d2891d0e4e0c9c1c3838501520a140b3890b0b1203243a783610cfa08e416f8bd88387070c48e8727064e0e141428167121616240d0874f00aa1a341674167877a35ec0b382ca83870aa45a081c302ca2f320e1c3a906662694388839f04863d0205bc9191262004c491803d079a0f3c48e823b122a0754495830f016e249c089810d0196242c1d788e3194a003c0348e491856390c35186e3093e3734277859b038601f205bc03d061e004c491823b122a0f3c48e83cd016e032c48583af11c632940078e4918561a8c36c8e95093d02de18f894d128220e4472841b016e20320eac03d0026248c48c823b122a0f3c48e83cd03aa0434065890b042217bc17640b58196162405a41f786421c9c20a8835106e20a449d8969070a0e1c4b98951140a1d2411a867d015215740678254837b0f4c1e883210379078e1e983d1064200f415481bd939e02dc10f413f88021cec19c83af12861acc0de40f98026248c5248331077a0d6448580bb01fe03ac0fb800f04ce294444681e302120f346c3803101f204fa11dc3cd079e24741d489a517623d02108c5a311c611ea0dfc3cf16a625ac61e40e99dc618ba01ec03d01d21dbc498890b03ee244c009892306be1d742078e5f0b1206fc48a80cb1cb202d441b841b05fa0bec0f883ef03922f343f187e7128223a472b41f1940a25dc4b941bf8e2e292419883c9080222340a1cf4106b10446065831f0fa503a63b780e8821b0c7c66440e9807a004c4898919121624c40fb8111125a03a448a80cb045a06fc40c892b15d207540a140e99262044449689130d2e00f448589191cba16243a788eb11d220fc4518c3d079a0f3c48e873b01d224bc38986cf0eda16cc67d40e9923200f44898931022224b472e890b0d2e16243a788eb107e30f41e7891d03ee276c17d82fd195a1e8443183cd0f3223a445188e5115e1fa43d182f9002604dc31d85f503e2084408681131976051406480e8821b2484199873b1246249c70f87150a7a1c4411d810d0a661b344dc860f04860e8211dc5b30ed6179426084c90dda128434186bc842317d434b85890e9e239445788eb0f4607dc4ed82fb05fa19844638b1f027a188c105c24908ea2c940a241f18cbe19d43118625124210bc12482b30f1602f40d04111922600f448589311232044448a8e5d037f032c4a68941107208441058c3c8223004c4918913121607dc4988919081e044434686930d3639743388a411616162431c8a750c6224bc2278ee3001e1c342ab80a501d621643b4835b106a20dc41c83c912be25a43e8886b152627dc084814306ca032412d878a822307dc48c8013124619c472e85890e9e23ac474883f0f46228c61e841b195a0f341eb83cf05f2247409e85e30b66044438a8713124e24bc0898cbb028a0324018827d04ae03a423c8d3282230ccc52081bf02221db417986d9074218e4227886b1dc506fe3828eee82230cd453a86070d563b54388403d8ede00f2041c0830aa500f648981f106be1d74498823b122a0444496803d049e1a5c00989230ae2168c2d4859b17de24ac24f8837113a081412e86771a8e1054352874f05fa0bec1f781c903a21bcc37b86f911be23ac47285630bca26ac4578d0d18de18a201ec1f1122624c411d8915022224b4127869706be1d7472e820504ba00f449381bf1032250456b8ae9114620e44728d47082a1d246a5874f05fa)) (q (ReplayFast.packedGroup 6 0x10bc211847f1d7601140a789271266003c0218245052a0a7c13b87430796075449180b51e610756235844a829f053c02881d5078609e20eac14f13f627bc22982f704d607540928d9883ab280c499846b04ed053e13982bd0896053c1e683f707f60fc420f804b123a09e4133836f06e23c5c5cb8933121602ec0c9837f0e5a160c23d877b12620d9c59088f10ebd053e22582f704e63a141ab8257029e0424092815103aa248213bc77b12610756493845b04ee22fc42981d506f31dd44994277945e0a0c49389e11679053e1ab826704d6095c17b8e850896053c139837914061bfc3808933124211ec493845b032605645cb804504ee01f43bd800f1262038405c890b030a2d4425688df1c5e24b21abc3c306ea054413c42f785ee0c6413c8283085e0db40ac867106ad0dfe0c9892286cf163c0f1435786760ce4198844b122a2474496819312463c4c48586750ef624844988afb10120ae2182c02d19150bde0228c8a84e709bc1828279008a012c6458272851f0dfc14784a906ae0d9c1c0846300960bdc73a44eb987a030c0e28d6887c719cc1f142158446085403e403789e2003a00bc969006e005a274c2fd05f61e62273c319020d137627481150a450c2618486bb04da09ea266c3a306a9023e04785e2803f007c26644db80a2152c0b1408f811e177a26bc2430d1e24ec45689690692357c670822689ab160406988fd0de629dc59341318e1e0cdc09844d38b12274c4c344d18e3a0fdc5c28e08899f1a5c3a744cd8d321a4412489468257002c022822f07aa09fc183827481c304840708f7b025601f201bce7f006d0bae16181a70c6a00a4016822f0976058c6b782eb1595132e1f98398898b0cc479944bf82d605b44a344bb8586069c4f68ade896b253c40b894112a6239456a8628869716245b54325838a185c192879301560d2a254ce8b095112be2b68464895b290477640bd82d602f40cd4437886e211442c44ab9202248a254c26f06e512960e384ca894319c463e42dd862209a416e43db8922123c25a849e84e31c9c13841bd8e5a06f20e5c72d039503a624c80e880bf01dc02f43178a8a0f6a110c221062d125633887b489171dec04f447b8bb6153a23cc5db0aa911de2ed85508457176c11544758bb616c2238c5db0b5d11be2ed855288cf176c26e44658bb6175a111c2231255085610a892a88c317b4495445f8bde24aa22bc5431255114e2a6892a88a3136c495444d8b9e24aa225c77d125511062f5892a887f1ddc495443d897a32e204fc76f013d0b76179832905b9027e04f891e887717a42f180911a290e3e1f2838e815b02b46d542b7856e1a72219c6e3131110be51b826b15da28ea12ac25b0f1107c61908727140a07c45b588df12be20a44e28254885b0c8439381bb036215c45da4419824223fa205c04b1d75100633a8d6287fb0cf474343f584d21aec4bf4167862209a40b343ef8ce62b9a089c32702250fa61108d2287cf181c00743e38886321c285851887bf03dc1ae43dd8a1e0d621edc32904c50f561988e3487a31aec172425f808e097a078c54b01e1017602e82bd1aed0f161f9839a8787107c517812506e90f0655f8782877f09b403e429d90fa22dc6304043867e0a740214317862e2df20c6c00d0532238c0c643b389da0bcc388403b807621b20ccc3f300fa066421143b18b7a30a42f143ad8cea13644704131826214d207cc72101f10eae37986f916350e561d1891c82cf059c497438f8d8624ba1c6cac3125d0e266fc892e8707337449743819aca24ba1bfccb7125d0a3e147892e860b0c144974373937e24ba1b3cae3125d0d96794892e86c72cb4497435b979224ba1abc667125d0d4e5b2892e86a3198c4974347978e24ba197cd57125d09ce139892e865b2b1c497426d84da24ba134c269125d0ca6230892e86471b5449743158d9624ba188c60b125d09be137892e85ff1c4c49742f38e3224ba178c66d125d0bbe332892e85db18ec34342758c7609d2172c657125d0b8632a892e85bb196449742db8ca624ba16bc6cf125d0b0e301892e857f18ec23342bd8c76119211ac72d04690aee6c6894c85731604502414f946e053c51d42b7838a216204dc72501350ad619080348567099c13d414589da14fc28a40f981f20512158c72d13c90ab61ae83550e1a3b3a150c169070d0a4e2c18a5484e30e1c4d0874884cb02fc73b40719cfe01c202ec0510a7e1c740948b70802f352c00b805d10b1000e279852f15821744001426389ea048c29a425f8e5a0e1c54d816902d62f4212ecda1172107361b28361039a046a11ac1bd003e2a6c1c387650d0208d40548bd884ab06f400f83e5152e396c54d8765014e08cc5ed42439dba255c37b8b2e84771cb442d41138e4e1e4a043c24f122101862c087210b721384043811311022f141f683eb0406221c43f87b1104e252459480d100c108a652080b4842325dc4c1420583f236120fdc73d101d07de657874c83c725244b48bca83ab16e429341a38e2e068a0e5c3e9070e072c3b340dd8d2e03720e7c1ff0835072619a83588387033465d41bd87ce0e14171876482cf19ac3898ed0828b352c68e413f84ce361a096c6dd0ed904760eb8132821722c431541078ce20a0a080c1cf10dd03e60fd824d1a1902de1eb82fb082502d628b8f190a29) (ReplayFast.packedGroup 6 0x24cc38b8ebb00962c32046c0b5011304ec48f4063816a247c000893312f62dfc1ba827b024a2ada016c671011209ac046802d042a018c3868c8b06da011479c8158811b018c38683ef191502263388273016a247c00089330e2e0ff40078083808a0bda016c67100c6001428e870d19160db4562804508f618d4016815e80c719c405a891f000224cc75d804b06360a0a017c913016a247c00089330e2e001419c88ff1c0a068c0178ebb0212049412b826f063636644908063054a24b2031c66108b600044998cb1053a237c3b78a5f126100be64580b5123e000449984191f02068a008c02d02c500260178009001e023402280a31242011405a891f000224cc002801100c60ce447f81a31d76042412b826f1b9a33a42d986dd159d0046008829513ea242c002892309c210ac187827904ae09bc4f08c3b117203644a489150a0228ac2c7893080c7004401780b5123e00044998193061e2cdc022829513ea1c5c11780631d762dfc03e870903b604b2031c0631ab21dbc1e34009802200bc05a891f000224cc38b800500120cf4090841907fa070475d8a6b123a095c13789f500960c3411180971216022449080e1032613c44fb818f0932127439c82a701c624b422a89e1159222e4041893081c70a0c31682ce81c3001428e80b5123e0004499871707fa09bc008833d1d76088c4908121061a012c491847b02be02ec06b80a3978224b2044c0b5123e0004499833d024207045358d98802300bc05a891f000224cc002851d00220cf40908ebb00960c3478b815902c2242c05d80e301ca0dfc48a813b08f63a9c0ff858310f61fa40d08055050612245be402f816a247c00089330676102c0704011801e011414a80890022242c78980690782058c01784851b9902260078045016a247c04488ef04ae09bc0518f59166d028e490800508b6147405a891f0112373432f8045122a04ec051892308f605840b181091e260a740ea890a8147001422d8dcd0cbe01143c8819302b20424051829d109502260228295000a147403e81251ae204ec0ac80f508f500460228295002202d448f80011266001409b835f01123aec5bf807d0e1a0cc419c81251ae20fbc48a813b123a27ec4968ea701b207fc270887110f621f44d587e912de0304125816502d6129460681e88113001402280b5123e0c340318dcd16fa0224260848303fe0acc017891506fe284c75340e18676099c4778eba814701dc09f830d0242052c0078063005e028c2128f3681130c3404440d7930a30ea044c06308a2028a02ec70f0e022e1a01ec78b01ae256a00dcc730571001649381290e3a02242a28005057a09bc5288af3001e1aec1ad4005820e249c044853f0a8a017400283cd03be1c7409485390b66052419e8af3053e09ac07080bb01c6000449089231266242c48a88ff03fe160c48e89c7114e22744d587e9129225bc0d0801b0079052649381290e3a2944007892702521c740838539008a004400285b3124e022429f854500ba0f340ef871d025229440008921124624cc47f8b7f123a3c5c48581ff138e22744a488a707aa00f64918583122a036457d8b2701b20c842c189ab105e1fa44b781a1018205ac1c282af0079041e49380890a8a01740ef871d0252294438784df09ea11fc007825704d609bc0228e350f06000470f8921122a24cc48588ff14d603640ff8583123a140c438887b10ee22dc4d587e912a625bc0d080c102da05ac55b82830cbe19c449685f508562c0c1278647154612c415b4089924e041c23f826f011200140ec830102922e6a180c089124e041c7a8871d025228f410b80bb00ba077c2d983011602137c70f88bb12150c060028089124e041c23f826f03b205260bb82bc820f0014493812906d63c3a044c005124e04a40b08ba300a2012c645847f04d609bc083807c80bb0014493871d0252115c02e8c8b08fe09ac1378089147a01f40a4810783ce0af45cd40898096088c0b0405d924e115c002871d02522e8c77e822306d628f2002c9270e3a04a4742870f000a115c6458533174611341118a7c800b249c577891d000a04a41b2805d020e077c000837504d63a14387871d0112294448a800f124624cc0088783121607fc18283010a6617540bb43058b0603642fa8257063a15140a782bd0856198457d8e0d149a21c443d88770f3e16cc12588b70fd2254c44f8647018206842f08aa3094e12fa083c92702520d941ba826b1d0a1c3438e808903be294400083570a8a003c4968933057a011470685d1020e05641828f210c6d041e0228acd020d0d5e742870d19160c041f7892c860304a474283650e1e0af458041df816a247a070cf5108ae04a427a80e1017237c40ef856d095e23fc0c742f784fe1ba413c42e981ca27da159c0f300c600ba152c671045d0a7e19e847f09ea09ac070429586022c5211ac951046a25ca139c33b04ce264415982e9156e0c3c092837507fe290415241dd8e4207720eac8711d4d053e4f78920829301442298160816b0bdc0a780b504d6099c51b814903aa249c139843f0ee23d641bf8f13126224547b9890a84e724cc0a780b504ce09ac0a482f7146e075449380bb0ef60dfc7898c23126107560948f2709a1052651b83e9157e057205ac3c304f2012c1fb8375024a01f40a482f7170e0d6409087010dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x4762718946820f1cb41c38047097d038e28c80e30a350416136827881ff002448c40e78e5a0e3a071c4ed08dd03860f983ed011d035e19383e50e5a0e1c60982b08147162452a4097888a03fc28b408f821e2a642de81d2811b03dc26d408780960fca041c25708c614740e640778e461c9442c406386563a0202fc32b1421017617882dc809f181c0f7404d8b6e1cac61c82e7011e0ec4104404190f626ac5a4403980b60164193825e804728a47a0835c801b0f341f283950845002e00583870aba15840fb400b905a20a43f788df0ab61d32004c05d089600e4499800d0016099c02e8009124e28c4498806308d6248a004c05d04ee00e4499804d123a003402e80090016099c12b8005120a0cc4268807700c6248c2c08b8d11be2714011800f15520f345af85b302ee0af46f840238b022e3447488a311ca1e7c46f89c5116e20a4396807f008237f4011865f01762f0c5908cfb05261be437a8c37037a3e14323404d801a0cc4266805c80731dd402e402391ca1e7c47587e91666242c06681f91849003602e8775000a0024041805d001600344918267120a24cc0118671009a00e4225805f091624c404389271b46013c48584f11b92003a043caa909a21c34562405f889619c44998dfd001e2aa4278848b009f24c4482892708de368c4858e15045100e64998905001a008c02682bd0ce2248c13383f906e20dac1b783f7089637f400784f1091624c401c846f0a7216cc25782051c3a02e201cc9cd124e24cc2dc83cd1262368c5af890b11e200e425b404d8ce200344918443009a0fdc02784d9075a124c29e82be809b099c71d800f001a248c221826b15520afc1d68d9d0dfe07ba011c915125a017c01185f51266095c0438921089602340268074810f112c20e8933012e242c49986751c32021a04bc3a70776247415a8912810f103c0658da316a2249c4758aa909a226ac024831d010e0d3a02fc915125a24cc133826b04ae112c2458931012e19d4051890b0196368c0fc8b51124e23ac3f48a1d00aa017c6e08aa880bf0fdc21084d900bd028e6a9842307f205da04bc5f5124624840268913011a242c6a98e1508460f341fb83f100ce10b448e408d92420af40658da30b1207e46c28b51124e387c2d98d9311be23ac4748539116e1e8c451810917ce050423985e8801b1dd42458931120a245406989330e42112c2c0800d079a0fe41b8836f08d62c840f1892711e205dc15e875e801b122c498844b0b0224144998721122a034c27c826704d611ac5908b8d124e137c47588e50e3a2aa43f4879f011a242c6a98db3084624741dd89131c9e00344968dfd1c3639d415e84790a6902362c080d309f206440fc8205020a16cc612804900820af470684d080eb028c489400d8642197c33a8671124224b42fa842b012d002e004808300ba002c48a800d12460014255807501ae24541f8891d0642038473c808d04f503865b183f6809b198402640d789160ddc38b893312620dd40848915120a1c744938cc3089501d6005800d122a0014255892300ba020c004831d0672247413d80750ce202363bd8931011a160422540a38776242a04bc24f1499023639389210cbe24b42fa8e450856339c63f8a4d09c613943478695056d01d633a827a801b0034011c48b12610036005891500ba020c0048005001a008c1e683f707f60fc4225891300ea1624485821d086609ea03ac913177601fc48e832112661c8450288df105227140e5838517e206f43b28681124e01d457988030522003a011c00d1226245448283750212025c1bb870f191609e401880270052008c28b844106f2023448583bb0b52166c7918e48811b032c0464097801a244c04b891d0e4e0dd4482871d0e2e249c49980a30776242c6d1844a81471c0421181eb03ae04745fb80a30b7227542b885151b8e11bc24284870501028e380845f08c2145204bc339074a384470788a4801b003473c892c801b245427c89050bea1a5c00689270e3a384448e83210e4e025c45588b5115e20a43c989ab11ca37743a680cb019e02fc2ad8a650f761f6c75282890715025e48a824f0bea189432f827a801b2454225800d06ea04241bc86970bea16e40268aa711be21f44e285270c7a3782006c3cd07f60974499400b80ba0cc4041800504f2002c1ac80630662039c013810301660dd420e835480170174198809706aa002c006805d0146107452140a38e3a020c13c827b000a04cc03b867500a5025e64d841d145102360fc8a7a805b00b4482408386320172031cf41166d017648f8005005f007c482402d803e247a011cc8b18222212004c6bb04de00144828009003f00040118932801325fc48f4005800a09bc35d8062800b002448980b5123e00bc48e800112660014016892d011a007c490867500c609ac0418915049e0c846cc807708123aec02e8c8b0782242c04b8cd51245025e75380d914ed020e00f8921016a247c0008933098a05da00fc009011a00bc002802d125a244c05a891f123a0004499845b0106095c135826713c222e445f88ad10a62d8404b8915098a2adc03e80a30096248c06b896517da37b400f40a383262cda04bc9e1117e214c45c88ad118226ac330845b0bea093c19082011c420d3c34c86911bda217c49f82890479020e04b80831915025e05a891f0002) (ReplayFast.packedGroup 6 0xbbc6494391819a163c215896c862f08540114209800a241205cc70b0e1a02e410443038e1204bc18185f880e301c44a7417982be05e418b807c84d707cc13542e39df6136a135c26b05c501c612582531af201c21c7c15f12390e2e097826e86e305e418b837103750e0e41c88e5039e30f417e880c84df0cfc1374381843a0f121bbc32300d606ea171c2e306ed0dfe1ae830d035e32ca0bcc12f05ca05e218bc12f05ce0c5a1bac2d105420c3a0bcc15f02f20e6a1b8c06700f9077e3868ae7137906e603480fb0e1e08f413981df119a097c1c9849f068206e2076c06901da06ea18bc1f707310c5618b831486df14a40dd436d929a03fa13cc91d124e332c482425d84f2097424f4311893e06145d64241862209021b5c3e5105227140de8149008e08ec146878518d10d9648a83b90e5d0d8e16883d086c3151415f41459df60512190c341144909be0af8299031a06041cf41e58a6a0794190422381de088c1ae4191832209ba1afc19108e9099e0c8826682070644081406f832201ba0d8c1b1121506de0db890a836706cc48541b98372242a0dac1b51215088e111890a841b0834485420f841e242a033c067121506be0d7890a80d301a448540ed81da242a07dc0fb1215087610e890a842f085c48542198432242a1adc5ab12150d5e1d3890a86530edc48540ef81de242a035c06b12150c8e2d4890a8303060448541ad835a242a0bdc17b121505e60bc890a834b0694485417f82fe242a0bec17d12150c863ae8464861f1db449942ff8ba624ca173c40312650b96202893285c7101c49942df8ba224ca16cc32312650b5e366893285a30b5c49942a185fe24ca13cc7391265097639b8932849f1c5449941f38e2e24ca047c1f3011d002e392800a840b036410241d1849e07420fdc4f103f5067e2c1819e832b0c9c0ca412b8ce204aa098c7030261063619f818c83af0b0c0eb40158cde00520e5c1d3039508d616f8dd884570b8c5ed41a98b2206a2114c3d30541084e5db893283ab0354061894680530a0c1ac80291379071e4e28829064208d20cfc0cd03f20682074c49b01d106561e7836082e30d8416c812082d31dbc499416785da0a520afc229121504d611e86bb045d01ee0e38bd680f306f40b8838680bb103448a4011924e017419482f305e23d6402889ef06c635bc008830f077e33f2002c15f125a01e40ea893105a2242c09a80bb01ee248c002891f07ea112c09d807b032a248203dc58f15f221dc3cf895311ca2c0c5a9868d05cd001603c81d512620b44485813501ee248c2c780bb02be24b40028919000224cc0ca823d02ce24840b4891d00f639720b4c33504ba0a6439d8213056a0e7c346805502ca2c0c0cf87e9116904d60e480799eb201e4154891e80f301e4403407b8cc217d4393842b0b1e07fc15c8d5514ae21d446f88e90d1e1a5441488b71146217c52d8d671bde05a43dc4079800224cc2078f59000a1c0c38489bd066e0b4411e804504f20a0c35d827500f201ec17a86d31cbe1db4115813482bf0b947ac83590e1a19c40af41bb8376242a1a9c91d0e4e27ec2708353000a24621a9c3270fdd0d462c082768697375c48543479346055a1a0c59b12150cf62258088802f24ec00b413582c60564295813486771aec17043398002247a07ec0fd12150cbe1f98396865713b429e8e28800715140288675068e0bcc194800307b503762c080dc863b2ecc47c431b8ae2162477d851a862f111c1b1431585e60c3a189c1c500ed0c3e02e8317001d0c360798f2e86170144273425981ea2ac466a8517142e09ca10fc2590f5d08461ec83d7063e087c108880c82e305c450a87b081a70c7c48c404181a6163c0208508860b0f7431a40779bd238f403b41fb83f60d0444781891e050c0e1ac80ef04dd0c0619087270b02233a055c0ab0f6d031627280c50a050bde1018c4285df12e425e851285cf084c48e42e58942244a0c6c18d12250b761a9891285ab399c48942d3892a244a10dc21b12250b463cb8912859f3b8448942cd86a2244a154ce9112250a8e15482a2859727a448942c98616244a163c30312250b161c88912856b2d9c48942b39782244a153ca471225019e0338912854b0b14489429f8592244a037c2a900dd0a6e14d8912853b0b1c489406980d2244a14cc299122501b6154806c852f0b4c4894295859e244a148c2d1122501ae035891285030b34489427385aa244a137c2a90791099e15483ca84bf1a8c489425d8752244a11ec30f122508a61d7891284470ef44894215876a244a109ca79122508263868382840b031c5d3420180f6084c78e41e38a7e078a0fbc2971225078e276899b1d7e003a0e8c24b04a62f62080c1d10201077e165891283b30bcc18b832905e20174557800e83af0bbc57341d59302244a0e9c6ad1225072e3388a5c8383065c4a881f10aea063a0d1c3e504b9065e18f834a831f250447288111052257c18f872107ca281449e8a970b0a316a0bbc32f062a0bcc23182e482db38a475b84ef097a127a0b0c81512a1057e4be8912813b119c04e8282829716140cb4149864e0f9454d41418f6a244a09fc5810e8d04ee189891282670e94489412d8b12331a050c589025900462488a23091e0284008412d83fe276a094c78b022e1e62092c5b719ad04860fa82070f61)) (q (ReplayFast.packedGroup 6 0x3fc490802f124603dc1ef8e9f032100be34b8e2711d2228c47288af11d61fa446f88290b1207fc581803d130e0a8435d82d1123a16cc097830f05ca0b9c7c7401d805e0144031801d124627ec07b8d6f1be5007619e892d000605a4498869700aa389c47488a311ca1e7c47587e9107e237c43e88290b1203fc33a805108d2018c0ff84f9010a00f448e812f00fe0a84168801109c2271c09e801d0b1a16cc18783cd082e333c17d8b1080ff19d40288401156e1bac6b7807f175627ba01ec72710ea0c9c1e7838514b608a417d82fd051205ac01e84e8810b24c42c4800901fe07fc05d8f5901820cd41418165060609fc17c826905da21d420b8a21123901fe24983610919018e001833d125a05a4498806301fd01560b4891f00aa00ba03bc3cf0e4e062a02ac92d067a000c48f893101fe018c077807707be376c02a808d0a9606bc28a40558006247c07f892d067a018c1ef8155123a0f3c19387270d2e24f446f8829070a2394457895f04e205940778ddb1242015415588c705421aec168807f08c60d8c16d8257017204241b4407f81de14fc441837f1ba1015607f806307be055448e83cf064e1c9c34b893d11be20a41c28289051a0a1c47288af11d6202c41f827102ca23a4077841703d6081c0fa879900aa0944157878b02de278c2c284c3085212ca02ac8c705820a8435d805503660c8c1a0849f071a05dc231826d0a7e3c7203bc91f126203fc03180ef1246160426788df11ca257c414807702aa24741e783270e4e0e14143807f1242014433a808510ea0be41414085923a0c9c1e781eb040e07d40b181590f32053c1a981090ff217d411a836880ff160426788df10520c9c39383cf070a0a2434b827111ca1e7c2158af901ba295c054825105561e240fa887480ef24c407f85f900c501c612b836880c72454116831f12821a9441c88e50b0a15d46bc8768807f0b941d0400382d2000a00ecc6b0b762a82003c217041a01f2001c91f003e24c448f833d125a08f4482820901fe245418f80071246000c32f801d0d1a1a3c34a861d0692204440c89411276257c3f388a3107223946568d2110be217468c87df02e210541e683cf101a24740488085025e00fc490814d0b121eac50e403f825e348407f866105420b4418785b3025a01fa00ec209122a03fc482801d1242152c01f80710636109425a403f8412245407f874f11be23ac474895f107e26ac451894f129a094c12580a6803b082448a80ff063e00742c285890aea01c41a48941127623946bc807e803b082448a80ff063e1d3c0318c808007001c4918209122a03fc18f890502361a3c34a80a51242152c00185710b1215d43a2839910ba24741e7801d106e207c68c81710829007649d882b129e253452d80a9056d000e0038923014a046c34a868f0412245407f89050006237c47588e912be20fc4d587e91146253c4a68253049600fc0ff81cf187a075410880910339000e490867500a21a54347868d124603fc18f823d140a34843a58077123a125c38f86ef108e23240a681ff003a092c15b827d03aa095c72c8837103e22e468c8b43022a000a00ec34912aa206421b87e701aa007450e414d8a960e641918341093e0b5c14d868b0dda1c3426c8178814b046c34a868f0412245407f831f014a16242ba874510b2053403f88df11d626ac192894e829b1a54347831f1276135c4a68617029a0ada03fc85d106e207c68c8171082a20341e7807f123a05e40af81b90fe9029608d86950d1e082448a80ff047a029446f88eb11d2257c41f89ab0fd2228c4a7894d04a6092c01f81ff039e30f40ea8211098e0676042819c814b1a5434780ff1a4202940d58e5909ae092c0ea41ab9a4220dc44e8d19035630f2052ca05123a348434a868f0d1a03fc1c5815f04860adc13980a500d2003a121cd2110ba0c7c26b8837103e227468c8171082a06ae6f7880c8237082448a80ff0486094c12580710e9e237c47588e912be20fc4d588a3129a029e01f81ff09d60282038c209122a092c12980ff120a162403888df11d6257c4d5803f129901c62c48efb0ae224f403b891d038a0e2c0af80a5001e06e41b8406384122454125825301fe1d3c46f88eb11d2257c41f89ab1146253401f80a1187a37bc108403f8412245407f8905047a1efc0528063014e095c43783cf123a0e2c0af800f00d201140dc827304fa0e4c0bc86e5007d001e104891501fe0c7c482823d0b0201c4003861d06922504472874b0de2267a003c65f0b0203fc18f874f11be23ac472895f107e26ac3cf88af195a253c73f89d70496187c003878d160a1ff43e481cd0236095c437827d07ae01440d5826080e31604104891501fe0c7c482823d06fa2484028867507361a3c34a807111be23ac472895f13561e7c4a78e7f13ae092c310878d04fa2c143e48257039901c62c080ff063e01c4690874b00ee204440c8941092e2174377884712be22dc4518839119234640018171082a0f5c21d4171882205c2001c921124e117400186451ace1b221cdc58104861d3c129824b11be23ac474827d12be26ac45182571cfe21b40e2878507ae04846b489da86fb160418f842b0e6624dc52b839b0d1e1a5415b837d0c810e6e3a78c7f11ca1bbc58c439982be3bec6598370833b1e1c0ce437186e20e4e10b817885df) (ReplayFast.packedGroup 6 0xd603a820f043a0b1c1f9807d03ee02341484029920a02d43bd8905006a018477d8219001601d40138003041224c448c89150e420c7c014892105920f3402b891d00d615c40da836f02ca14fc4938387177236fa035c92d0cc20c7c01380030e4217d450288cf11be23944af8829138a22bc1c38c271b7e206c710807b015e09541b440579df6086403a805f07e60d040338f25058a06c201ac035016a241201ac035120a01841ad800b00ea086477d81bb01da0ddc398875b05aa0a9414f8ac90052086a01ac919120a002c0318091122a24c401380011df600d40058efb00ea086416483cd02760c7c01380030e4224b42dc8b9111f223c447b882f12d2214c26e806b04ae015c0848117172e0fcc48e893d1a4238f463c406b8d7609ea031c4f900c30004013405f837606d4035806902fa060424f805f001d009634a802480bf1cf40c640598016144c1778a17052d012608a8128807b25bc0b581d080773874042403184de0ad439f873d00d6127a013c0030023112c19c400d8ace079429740059c321342000c0031246001448280a701fe018449385810002247c005813b0e4200c417986bb0022245410a82a907ea25fc1538bc304da009c0fc810309ea02cc01d847902a6235c0068df48077366424081db03ce108a008c005120a03fc49180a7125a12ac008842b0075004605389230b0224b4002890501fe0c7c3998003001607c4390853709560d1463a8e4d0d1e1a54438887b1356038401e824b0c2e30cc008403b8b0224b418f873300061c84024824b0c42186409f8d7d11be23ac472881f0f9e2274478805f01c21e7c04581c50f0a080c3cc8c430075012600185810e4224b426a89590d1e185440f88f100c60fac01d40318006248c0028905014e03fc03089270012000448f800b125a17d40188469057a11e40248915042a04c41aa4049925a248c215800301fe029c2c080050e42002c1a284ab063e2be463a887110f61a3c34a805f0f2626ac27182b7007900c60018001123e002c49086750062245410a82a7009228b2018c92d0bea248c0028905000603fc0538721001612ac18f80310d8a1b040318c751c9a1a5443880590f26017c27182b680c71604496831f0e66000c390843100b2092c310813f11be1e4c02f811c80b31604390881312b21f3c44e88f1015a21a2018c92d00061c8418f80310bea0184005806318ea3934347869510e201644e2805f024a0ada031c92d00061c8418f80310b021ccc2fa8061086201641258621027e35f446f88e50f9e2274478805f0f3e022c3b2878505ed01662c087330bea0d3426a8c0310321a3c42c8975183500c60188c751c9a187453b40318c3e186c26a40058006029c390800b000a2454000891f125a248c07f8581063e018c02c842b026a1aec2358b8d16f2295c77c892711be2394426889d11e2137c27282f310521e7c1d88afb15f201d410c80bb05920f345af87650b661afc1c4800f024605645cb853900620fcc22c891d08fa131c03c40638016001448a80ff063e16040018721125a17d402c842b1aaa2e344678a570d1e1a5447284e5115e0adc5f640599242002c48f813b0801015e513836880730124247403589f2000c000891f124e387c03f403386520462014c90504320b8a012c5910852042c3a6400b80160ce4001400b8016112a011c32707ca0524054823a80231e3c4a387dd02e602c2005c92d0006029c0058a6111d61fa446f89c5105200444828da30b1207e4000891f006a03fc014892300460e8c48e83e5017a206c01c804703420324012878d0bea02ac0894029800624b4053800b14c223a445188e50f3e23ac3f488df138a239c2c48011120a07e43908697019a21e41c8819f052630e472983b10756051c37a805b00b213245ff886710c61e2c3d082490516087a012c91d064e0daa005c0350006000448f8329014e1c84496869700222414011892306a204fc46f88eb11ca23a441489c50f3e22bc45183b11ca6002c1fa806280170ca4011892301fe24b434b85f51606248400583330cea0ca403b835d12fe38645e1823f0995002e0018721125a1a5c48e832707ca09c4005804700f21e24128843501a200cc02b8024803b0294498401181fe007405c893100061624390874b11be2714000891f006a00a41fa8f590022248c0118ddb074601fc4938dbf1239004601a80030002247c05c8931003a24b42c487210e96237c01483f51eb223943cf869709f211ac008892101ba10ac74680c504a21be41ae836b072900a618c8003125a1a5c2fa80c11246008c07b8ddb074624740d189270a7e33c428b865f005103064968d550802248205cc1370006000448f8035068a0d9200ec0350006000400e891e81531a0408340a7814e24c201ac915014e24c400180ff063e00d449640a780060296000877b123d024e1a0856d03690246111890301fa0aa2046c1a5072d021607d800e80ff14fc798820102c628bc0828a3680ef1c24514813880c72f0c1ae400386f2000a02ac32707c2024a01ec91501fe12ac527402f9e620a0a00ec3290bf1000e48f806300aa000c19e892d02d200740ff892101fe24c434b8e270b1223ac47288e9107e1e8c45788a3005e2414584813d19f637bc03b80b7079a16cc48e812f06ea17d433088c70c462c7c105402f9262))) (q (q (ReplayFast.packedGroup 6 0xc7c0208b1d16961bc427284e310322504086881f00321f9c472810f033e06a40cd80610102210c42287d700aa05d2022cb5111d626ac2064029826202ec008891506f200965a888eb13560db2008c44b00020042009c06b0052152c77d80b10206048a008c0110652292433a80128023004400ec931122a35044824011924619d40148103009e00ec1a58112800700240018e5f00060042009c3290115002e018806c8007000c06e80a480070074491800b0672247c009890500060a840128044800724c4005891f003a248c00983390542160448c80dd122a0c7c0348921126e000c00b8837103e227465680b71bde0e7416886bb01321f2404182da8007007449189151262002c48f89190b020aec06d80d9017624dc19c801d1246004c48289310b021aec012800700be247415c816111be000c4af8233032901a648c800b123e00744918013120a24c419c806900e6051c4934073803a248c48a801710fe207c17880dd00e6023412e407385420374168809905b6095c22c886d19c60f3410940698016247c19c891905e2245418f801d1246004c48289310b0200940a3892709c22d6c15d8937000e02ec06d805f123a0c040b082370005017e0af805f00e615ac0d8806900ce1fd40bc400b803a248c498858101ba1aec005883101c200cc03b891d010a1a342128727120a1d3406688e50f3e3932005c00b06f101ce07e8470801724c439089150d76007449185811232037441d800b002e11ac6a08b8d103e249c48288df05e60864073891d06ae01ca04cc2a101ba0b4419d40458d76038400e810b02b609a4007811d02360114117847b013238d4068833303220a7204cc0dd01de001c0ac86db0a5a0b6a045c35506ba28a419b80a7001d009615082d90049021600e810b02b609b41348a37001e0c3408e80f3045e011423d8a2f024e0562039c6bb1c960f341f9886d04ae25ea036c08b005609ca00ec48b01320072012c26d01d90076012801d068a01cc042806c80e70094039408581e20a8403680dd05a21aec07482db05c20974231853f09da0ecc120834317160b7c08a4073825e0a8416886bb01ba0b6c03680f1010a0e2423180730765026604c806c804b01b40128099819204fa036c00900d9025602b80fb01c501b60368277005901b63a1802d06f2009619c8095003a0d1418c800b01ba1aec04280e9004a045403b827b05060c242778269009628dc007806d00fa039408f8183062206140ae87090a1a2f940d982671c95025604a8930812713bc1ab81810126236a04ac01d1232241404a8ea9128223945a8844a812b002c48c80dd0d7601dc02b8115068213bc0648319028209a413e80530132025406b8357030206da0a0c0dd0d7601dc02b8115068213bc007815301af247435d872101ba050446f8829138a039c37e80d682a70d5c1514001861600020a7c3e7000105360ef8000828f0c540004015802a00020a0c347000103a60748000827f0a3c000413d96f6000209cc1fb000104d6182800082630cac000412d966a0002095cf21000104a60e58000824b0b3c000412382da000208ec1d70001013e027800082370bac00041198256000208bc1ef0001045625680008007000c3c0411387c60002085c4bb0001041e2858000820b0fbc00040f181e20002081cab5000103f621e800081db0dcc00040e182ae000206ec2c300010346156800081930cb400040c58cba0002060c2d3000102f6520800081731fdc00040b394ea0002058ca8f000102be4cb8000815b2ac400040ab9dc60002054ce7b0001029e6fd8000814b29b4000409185960002046cc170001022e0a08000810b2b14000407f8566000203dca0f000101e64f6800080ef18d4000406b8cde0002031c44700010186001843880b311240004057889e000201ec631000100de31c8000806b181c000403183a60002017c671000100a62218000803b245400e800101ee0b0c0d38ac502b6009e0e4800e803b000419680010586069c5628e0704d20072012c001034e290200ec9bd0285002e166800080071844000c009004e000448c800306721dec01a8915063e24b400e85f5000600a4031802712621c842c48b51119e237c47588e511d2137c41489c5135622bc4518ea9120a00dc49086611c42002c48e83e5037a052411d82b1070e1b040b581d1004a225a005c029004e24c42c480030e420ce4005813b0266015c29f80030672002c099813b005e03d40c982990062016432d8f24805f000c19c800b027600bc6e886e304b100de01a8915005224c4013800316a223ac4d58ea9120a01440018339001604ec47d401d9232000c01a8915003a0c7c49680030052018c013800b0e4216245a888df11d623a44af8829138a26ac4518ea9120a00dc48e83e5037a05246df823b05620e1c3408e1f124e16cc0b5803d0a7e076446b80d5021208ac11c8368806f000c19c800b0276009c09982dd006e015e68d8926806f002c09a803700060ce40c9807e806b000c19c800b062d00c614c82808053000c19c877b001224c448c8027000624b4005802900c20c5c48a806b027601d4018803b00ae083c10e803500fa0fcc79281f703020e5a02bc13b00ea017c02b825f05360a4403381ad065d01ae48e83e5038207c42ba818f038e099446f831280af017c1bb8341093d) (ReplayFast.packedGroup 6 0x227405b85251bde01243dc8039006a232c46780250e461b22005c033018208f4005842502be006c48e40078022249c01b89151232007c014801d004e00ac0098837103e02dc0028011002a09740168919122a02f424f803104fa0be41838ab70826106c003817b05fe0f3409081e90f0a042401a8b428063004412b805100a6065417a891d03020e8438681050fe900ae01680330062030411e807b084a014400d838f0501007e0088033122a39644a688371282010447284251a421d2c3a780c10e461a6c3b44019805e147448c801f1242006401880c1047a00ac13d80510529007e28e802d0076010c55b80548033004448a8033009e009c026831f002620dc40f889d195a02dc6f7839d0f621f243c28035003d003602b8003029e0292005c00d0015001e0038018800300040c8401781de0062009c0170025006e00d801280570034015400380320464001405782b6006202ac4010031014e13a800280a30bb4001404f8576004a00fc01f0399013649b8012809717e400c4047801a02ba022cf590031010e6b7801880831e6c009403d80f2006201dc9ef003100e62fe8002806f1384009403584b6000a019c581002500b602880188053031c009402781b6004a012c64d0005008622d8002803b0364009c923001b00040448001001a027c498400d8032003407b800f800600640ad8119004d003600c800d01763bec07a80e5029e000448f891501fe00bc4a6803d12820e0c018400d8022003c00981ff122a03fc017831f07062504410836d069203540618247004204f449f800d0aae0dec05084d3020213a2009c0190006007c008800f000a13e4009891501fe24840178025124e116c01488df11d621f44d5894f003a2532014c14b003e352c68b82270ed21f0c41a883710fa24ec4a7894d049a37b406f40258006006400982bd049e13b429f80ad04c60c840a78114801f000c00c8011000a00c401281ff122a002407f802f047a04a406081bf0166016402b813d007a2474007825d001a1c340c18189027204240f083cd074207dc176897900f9009600c8031005e03040598057027a00f4007800d0e1a0c840bf82e902a201fa011c209003f007c008401d9bda353a00cc00100590046000891e800b0ce4000c00906f209dc2258011000600140ad8001005e04640a780af001e03dc09683350269004600c8011003a2464482800303f21624390800500020af4418802f0152095c48e827907ca27ac2d980231b3e04242988479020e14e437f87030269008e0fc87210b120f944f58327103e2094410882b114623cc0a481bd0f82028a00ec003000a0854018813b05020bb4054401980660012008c00112410016225800506f1003609580ab006d00163bd8005126224540068009000616045c688eb13560004490801111ca1e7c5f088e91146237c4e288b710521c8448c802f0632006406c81dd01362c84726824d048e1bd4213827b128e095c360864d08da191a00cc31f026e0ec4207804d003224741f28047070e08143c4824d069d006610c83570846021c141400d800a003400e800480232d5c482400d816a13e40018001005e0c64060803104f600ac0b3400580121dec0028922801700bc00540058022001448a8001005e0c64006893112322d4446f89c50032099c48e8031024a08ec04e8a7e80332464000892112620c64017813702662d4447488a311be257c18f8025032e0354061824704f61e343c282570f9221b40e68c430b7207f2006c003000a00bc18c822f0022245400082bd126224643908b510b120c7c46f88e912be20a44e288a31a36249c70f853f001a24741f2814905620e1c14285b302ca14bc2988b9311a61bfc084800f00e20912006c0030a7e00bc18c8019045e000415e8023001a1bfc38180e900de02741af822107e615a2011c53f063200bc0f180b9006a0cfc141804300960662008c005122a00bc069801112610066001803105020bb413d401192320c640088357004624740a289270b72259c71940118e420c6410c8efb1c960f34141804b07e624740118145036a249c0b2831d0449001648a8005126224140658044800b00bc48a80d3002224c448c87210052008c002891d06ae0062002c90507ca00ec0c78039000900ee40d8a831a4100e605f80cf07ca1c840c780f90042237c47587db1052023c62a402386460d040114029817600ec002803512823b2401e40198002025407187f500b20064011c13d093d006606281810702024a008c0030632000403a8031018209cc02b828100ce0bb4029827c80031dec000844a800b002402e40018002000c0088029120e07e4002892900320afc33a814d1c320d6401180bb124a11dc2c18b8910f61e7c3d1889f0386246c4db826b03e636745f9800f00c600e2014c019000a004433a883100462414491892701fe247403284e1064e1c9c43887931bbe17cc346803c8047013c08b870d028500660088005120a245407f8111124d0016498801900460cc433a8004804700a400c851d002211a433a8831120a2464491891d0e4e03340fc8589143227cc4ea809b06ce237c4758425113a23c441487e901220a4c0cf81ed0946016c011884100c100a600c853d09da025c09880eb029e045a00cc009000600442c48469005224546c589051232248c0fc8ca900ba)) (q (ReplayFast.packedGroup 2 0xf40168c7b00a2061c01f4011800e005c007c00f000d002e0118007801200140b480051cbe24c40088919122a00bc00f80bb004e00740148019124e00dc005802b000e004c11888370f0a1e2c65680b7024213a420d400b8022001401b8915003e00740138033063e2484010864f0016004c41b88b910fe) (ReplayFast.packedGroup 1 0x9000e002c0088003001a00040254003800e00140978333001e015c0178003008a053c05980470256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487148 : (runProg 6 (evenMask 217) (s2487148,get4 s2487148 0) p2487148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h82 h84 h92 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2487148 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,Z775,Z1592,(R Z2511 u33 33)⟩,⟨⟨(R u7 Z335 7),Z3719,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u84 Z1021 84) u92 92),Z1853,(R u37 Z2716 37)⟩,⟨⟨Z487,Z3945,Z487,Z487⟩,(R u84 Z1209 84),(R (R Z2138 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨Z635,Z1447,Z2341,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,Z801,(R u128 Z1642 128),Z2560⟩,⟨⟨(R u71 Z369 71),Z3761,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1067,Z1905,(R u120 Z2781 120)⟩,⟨⟨Z522,(R (R Z4111 u60 60) u124 124),Z522,Z522⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨(R Z678 u30 30),Z1499,Z2367,Z3338⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3620,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u65 Z851 65),Z1751,Z2607⟩,⟨⟨Z444,Z3792,Z444,Z444⟩,(R Z1102 u30 30),Z2011,Z2817⟩,⟨(R Z568 u44 44),(R u121 Z1280 121),Z2254,Z3155⟩,⟨(R u7 Z710 7),Z1545,Z2401,Z3413⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3677,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z940 u3 3) u20 20),Z1799,Z2650⟩,⟨⟨Z467,Z3874,Z467,Z467⟩,(R u7 Z1143 7),(R u57 Z2067 57),(R u128 (R u120 Z2894 120) 128)⟩,⟨(R Z597 u92 92),(R (R Z1363 u28 28) u59 59),(R u37 Z2294 37),Z3231⟩,⟨(R u71 Z746 71),Z1564,(R Z2457 u44 44),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,Z779,Z1598,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z340 7),Z3733,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1028,Z1861,(R u101 Z2745 101)⟩,⟨⟨Z493,Z3973,Z493,Z493⟩,(R u120 Z1217 120),(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨Z644,(R Z1471 u30 30),Z2345,Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,Z807,Z1724,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z392 1),Z3774,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1076,(R u37 Z1910 37),(R u120 Z2790 120)⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,(R u57 Z1250 57),(R Z2196 u59 59),(R u57 Z3116 57)⟩,⟨Z683,Z1531,Z2373,Z3359⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3647,(R u84 Z183 84),(R u84 Z183 84)⟩,Z871,Z1755,(R Z2618 u59 59)⟩,⟨⟨Z451,Z3824,Z451,Z451⟩,Z1118,(R (R Z2034 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,⟨Z574,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2262,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z719 7),Z1550,(R Z2408 u39 39),Z3427⟩⟩,⟨⟨⟨Z290,Z3696,Z290,Z290⟩,(R u84 Z947 84),Z1818,(R u120 Z2679 120)⟩,⟨⟨Z473,Z3878,Z473,Z473⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z602,(R Z1367 u59 59),(R u101 Z2310 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z754,Z1569,(R (R Z2461 u44 44) u64 64),Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,Z788,Z1614,Z2541⟩,⟨⟨(R u7 Z344 7),Z3752,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1046 u5 5),Z1869,Z2760⟩,⟨⟨Z500,Z4002,Z500,Z500⟩,Z1222,Z2161,(R (R u121 Z2945 121) u122 122)⟩,⟨Z652,Z1487,Z2349,Z3325⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,Z811,Z1729,(R (R Z2589 u82 82) u122 122)⟩,⟨⟨Z410,Z3780,Z410,Z410⟩,Z1083,(R u37 Z1915 37),(R u120 Z2794 120)⟩,⟨⟨(R Z540 u67 67),(R (R Z4165 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 Z1265 121),Z2218,(R u121 Z3136 121)⟩,⟨Z699,Z1535,Z2379,Z3384⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3656,(R u84 Z187 84),(R u84 Z187 84)⟩,Z883,(R Z1759 u97 97),Z2639⟩,⟨⟨Z455,Z3835,Z455,Z455⟩,Z1126,(R u120 Z2051 120),(R u120 Z2839 120)⟩,⟨Z581,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2272 u124 124),(R u128 Z3186 128)⟩,⟨(R u7 Z725 7),Z1555,Z2420,Z3434⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3707,(R u7 Z304 7),(R u7 Z304 7)⟩,Z958,Z1824,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z479,Z3882,Z479,Z479⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨(R Z621 u5 5),Z1385,Z2329,(R u128 Z3294 128)⟩,⟨Z764,Z1580,Z2483,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,Z796,(R (R Z1631 u28 28) u64 64),Z2551⟩,⟨⟨(R u71 Z365 71),Z3757,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1054,(R u101 Z1891 101),Z2772⟩,⟨⟨(R Z514 u3 3),(R (R Z4047 u60 60) u124 124),(R Z514 u3 3),(R Z514 u3 3)⟩,(R u120 (R u84 Z1226 84) 120),(R Z2168 u122 122),(R u121 Z3039 121)⟩,⟨Z674,Z1495,Z2361,Z3332⟩⟩,⟨⟨⟨Z159,Z3616,Z159,Z159⟩,(R u1 Z823 1),(R Z1735 u33 33),(R (R Z2593 u82 82) u122 122)⟩,⟨⟨Z436,Z3786,Z436,Z436⟩,(R Z1097 u30 30),(R u101 Z1937 101),Z2798⟩,⟨Z547,(R u121 Z1274 121),Z2222,(R u121 Z3143 121)⟩,⟨Z703,Z1539,Z2388,Z3390⟩⟩,⟨⟨⟨Z261,Z3665,Z261,Z261⟩,Z928,Z1765,Z2644⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,(R u7 Z1135 7),(R u120 Z2056 120),(R u128 (R u120 Z2887 120) 128)⟩,⟨(R Z593 u92 92),(R (R (R Z1338 u82 82) u92 92) u122 122),(R u37 Z2278 37),Z3204⟩,⟨(R u71 Z739 71),Z1559,(R Z2433 u103 103),Z3443⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3713,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u84 (R Z1017 u82 82) 84) u92 92),Z1837,(R u37 Z2703 37)⟩,⟨⟨Z483,Z3886,Z483,Z483⟩,Z1182,Z2117,(R u57 Z2928 57)⟩,⟨Z628,(R Z1390 u92 92),Z2335,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z771,Z1585,(R u57 Z2497 57),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,Z776,Z1594,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z336 7),Z3721,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u84 (R Z1022 u82 82) 84) u92 92),Z1856,(R u101 Z2732 101)⟩,⟨⟨Z488,Z3951,Z488,Z488⟩,Z1210,(R (R Z2140 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨Z637,Z1461,Z2342,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,(R u1 Z45 1),(R u1 Z45 1)⟩,Z802,(R Z1653 u92 92),(R Z2562 u58 58)⟩,⟨⟨Z386,Z3762,Z386,Z386⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u120 Z2783 120)⟩,⟨⟨Z523,(R (R Z4137 u60 60) u124 124),Z523,Z523⟩,(R u57 Z1244 57),(R (R Z2193 u44 44) u59 59),(R u57 Z3110 57)⟩,⟨Z679,Z1527,Z2368,Z3339⟩⟩,⟨⟨⟨Z180,Z3632,Z180,Z180⟩,(R u65 Z856 65),Z1752,Z2613⟩,⟨⟨Z446,Z3816,Z446,Z446⟩,Z1111,Z2022,Z2821⟩,⟨(R (R Z569 u28 28) u44 44),Z1282,Z2256,Z3158⟩,⟨(R u7 Z713 7),Z1546,(R Z2404 u39 39),Z3415⟩⟩,⟨⟨⟨Z285,Z3689,Z285,Z285⟩,(R (R Z942 u3 3) u20 20),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2674 120)⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,(R u7 Z1145 7),(R u57 Z2070 57),(R u128 (R u120 Z2896 120) 128)⟩,⟨(R Z598 u92 92),(R (R Z1364 u28 28) u59 59),Z2299,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z748 71),Z1565,(R (R Z2458 u44 44) u64 64),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,Z780,Z1603,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z341 7),Z3739,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1030,Z1865,Z2748⟩,⟨⟨Z496,(R (R Z3977 u60 60) u124 124),Z496,Z496⟩,(R u84 Z1219 84),Z2145,(R u121 Z2942 121)⟩,⟨(R Z646 u69 69),(R Z1472 u30 30),Z2346,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,Z808,Z1726,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z396 1),Z3775,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1077,(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨Z531,(R (R Z4150 u60 60) u124 124),Z531,Z531⟩,(R u57 Z1251 57),Z2203,(R u57 Z3117 57)⟩,⟨Z685,Z1532,Z2374,Z3372⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3652,(R u84 Z184 84),(R u84 Z184 84)⟩,Z873,Z1756,(R Z2619 u59 59)⟩,⟨⟨Z452,Z3825,Z452,Z452⟩,(R Z1123 u82 82),(R (R Z2035 u39 39) u56 56),(R u120 Z2833 120)⟩,⟨Z576,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2264,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z720 7),Z1551,Z2409,Z3430⟩⟩,⟨⟨⟨Z293,Z3701,Z293,Z293⟩,(R u84 Z948 84),Z1819,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,(R u71 Z1161 71),(R Z2086 u33 33),(R u128 (R u120 Z2905 120) 128)⟩,⟨Z605,Z1378,(R u101 Z2311 101),(R u128 Z3245 128)⟩,⟨Z758,Z1571,(R u128 Z2473 128),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,Z790,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2545⟩,⟨⟨Z360,Z3753,Z360,Z360⟩,(R Z1049 u5 5),Z1870,Z2762⟩,⟨⟨Z503,(R (R Z4014 u60 60) u124 124),Z503,Z503⟩,(R u120 Z1223 120),(R Z2164 u122 122),(R u121 Z3036 121)⟩,⟨Z659,Z1490,Z2351,Z3327⟩⟩,⟨⟨⟨Z152,Z3613,Z152,Z152⟩,(R u1 Z814 1),Z1730,(R Z2590 u82 82)⟩,⟨⟨(R u65 Z415 65),Z3782,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1088,Z1931,(R u120 Z2795 120)⟩,⟨⟨(R Z541 u67 67),(R (R Z4166 u60 60) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 Z1268 121),Z2219,(R u121 Z3137 121)⟩,⟨Z700,Z1536,Z2382,Z3385⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3658,(R Z189 u67 67),(R Z189 u67 67)⟩,Z884,(R Z1760 u97 97),Z2641⟩,⟨⟨Z456,Z3837,Z456,Z456⟩,(R Z1127 u82 82),Z2052,(R u120 Z2841 120)⟩,⟨Z583,Z1320,(R Z2274 u124 124),Z3194⟩,⟨Z728,Z1556,Z2424,Z3437⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3708,(R u7 Z314 7),(R u7 Z314 7)⟩,Z961,Z1825,(R u84 Z2689 84)⟩,⟨⟨Z480,Z3883,Z480,Z480⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨(R Z623 u5 5),Z1387,Z2330,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z765,Z1581,Z2488,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3570,(R u1 Z41 1),(R u1 Z41 1)⟩,Z797,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2553⟩,⟨⟨(R u71 Z366 71),Z3758,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,(R u101 Z1892 101),Z2773⟩,⟨⟨(R Z515 u3 3),Z4048,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u120 (R u84 Z1227 84) 120),(R Z2169 u122 122),(R u121 Z3040 121)⟩,⟨(R Z675 u30 30),Z1496,Z2362,Z3333⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3617,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u1 Z827 1),(R Z1737 u33 33),Z2594⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,(R Z1098 u30 30),(R u101 Z1938 101),Z2799⟩,⟨Z548,(R u121 Z1276 121),Z2250,(R u121 Z3144 121)⟩,⟨Z704,Z1540,Z2389,Z3395⟩⟩,⟨⟨⟨Z264,Z3666,Z264,Z264⟩,Z932,Z1773,Z2645⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R u7 Z1137 7),(R u120 Z2057 120),(R u120 Z2889 120)⟩,⟨Z594,(R (R Z1339 u82 82) u122 122),(R u37 Z2281 37),(R Z3209 u122 122)⟩,⟨(R u71 Z740 71),Z1560,Z2435,Z3445⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3715,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u84 (R Z1018 u82 82) 84) u92 92),(R Z1839 u44 44),(R u37 Z2706 37)⟩,⟨⟨Z484,Z3939,Z484,Z484⟩,Z1184,Z2122,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z629,(R Z1391 u92 92),Z2336,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z772,Z1586,(R u57 Z2499 57),Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3528,(R u1 Z15 1),(R u1 Z15 1)⟩,Z777,Z1595,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z337 7),Z3722,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1023,Z1858,(R u101 Z2736 101)⟩,⟨⟨Z489,(R (R Z3957 u60 60) u124 124),Z489,Z489⟩,(R u84 Z1213 84),(R (R Z2141 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨Z638,(R Z1469 u30 30),Z2343,Z3319⟩⟩,⟨⟨⟨Z61,Z3578,Z61,Z61⟩,Z803,Z1712,(R Z2563 u58 58)⟩,⟨⟨Z387,Z3763,Z387,Z387⟩,(R Z1073 u69 69),(R u37 Z1907 37),Z2784⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨Z680,Z1528,Z2370,Z3341⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3635,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z859 u82 82),Z1753,(R Z2615 u59 59)⟩,⟨⟨Z447,Z3820,Z447,Z447⟩,Z1112,Z2026,Z2824⟩,⟨(R (R Z571 u28 28) u44 44),Z1288,Z2258,Z3166⟩,⟨(R u7 Z714 7),Z1547,(R Z2406 u39 39),Z3424⟩⟩,⟨⟨⟨Z286,Z3690,Z286,Z286⟩,(R u84 Z944 84),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2676⟩,⟨⟨Z470,Z3876,Z470,Z470⟩,(R u7 Z1148 7),(R u57 Z2074 57),(R u120 Z2897 120)⟩,⟨Z599,(R (R Z1365 u28 28) u59 59),(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z749 71),Z1566,(R Z2459 u64 64),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,Z785,Z1604,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z342 7),Z3746,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1032,Z1867,Z2753⟩,⟨⟨Z497,Z3978,Z497,Z497⟩,(R u84 Z1220 84),Z2154,(R u121 Z2943 121)⟩,⟨(R Z647 u69 69),Z1473,Z2347,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R u65 Z70 65),(R u65 Z70 65)⟩,Z809,Z1727,Z2568⟩,⟨⟨(R u1 Z398 1),Z3776,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1080,(R u37 Z1912 37),(R u120 Z2792 120)⟩,⟨⟨Z535,(R (R Z4155 u60 60) u124 124),Z535,Z535⟩,(R u57 Z1253 57),Z2205,(R u57 Z3118 57)⟩,⟨Z687,Z1533,Z2375,Z3373⟩⟩,⟨⟨⟨Z185,Z3653,Z185,Z185⟩,Z881,Z1757,(R Z2620 u59 59)⟩,⟨⟨Z453,Z3830,Z453,Z453⟩,(R Z1124 u82 82),Z2048,(R u120 Z2834 120)⟩,⟨Z577,(R (R Z1312 u28 28) u58 58),Z2267,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u7 Z722 7),Z1553,Z2414,Z3432⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3703,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z950 84),Z1821,(R u84 Z2683 84)⟩,⟨⟨Z477,Z3880,Z477,Z477⟩,(R u71 Z1163 71),(R u121 Z2093 121),(R u120 Z2908 120)⟩,⟨Z609,Z1381,(R u101 Z2317 101),Z3263⟩,⟨Z759,Z1572,(R u128 Z2477 128),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,Z791,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2547⟩,⟨⟨(R u71 Z361 71),Z3754,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1050,(R u37 Z1885 37),Z2770⟩,⟨⟨Z509,(R (R Z4031 u60 60) u124 124),Z509,Z509⟩,(R u120 Z1224 120),(R Z2166 u122 122),(R u121 Z3037 121)⟩,⟨Z665,Z1493,Z2356,Z3328⟩⟩,⟨⟨⟨Z154,Z3614,Z154,Z154⟩,(R u1 Z817 1),Z1732,(R (R Z2591 u82 82) u122 122)⟩,⟨⟨(R u65 Z418 65),Z3783,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1089,(R u101 Z1932 101),Z2796⟩,⟨(R Z545 u67 67),(R u121 Z1270 121),Z2220,(R u121 Z3138 121)⟩,⟨Z701,Z1537,Z2383,Z3386⟩⟩,⟨⟨⟨Z247,Z3661,Z247,Z247⟩,(R Z887 u20 20),(R Z1761 u97 97),Z2642⟩,⟨⟨Z457,Z3841,Z457,Z457⟩,(R Z1128 u82 82),(R u120 Z2053 120),Z2850⟩,⟨Z587,(R (R (R Z1336 u82 82) u92 92) u122 122),(R Z2275 u124 124),(R u128 Z3198 128)⟩,⟨(R u71 Z733 71),Z1557,Z2427,Z3439⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3710,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z969 u67 67),Z1831,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z481,Z3884,Z481,Z481⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨(R Z625 u5 5),(R Z1388 u92 92),Z2332,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z768,Z1582,(R u57 Z2490 57),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,Z798,(R u128 Z1636 128),Z2554⟩,⟨⟨(R u71 Z367 71),Z3759,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1060,(R u101 Z1901 101),(R Z2776 u56 56)⟩,⟨⟨(R Z519 u3 3),(R (R Z4062 u60 60) u124 124),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1235,Z2170,(R u121 Z3041 121)⟩,⟨(R Z676 u30 30),Z1497,Z2365,Z3335⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3618,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z833,Z1749,Z2600⟩,⟨⟨Z441,Z3789,Z441,Z441⟩,(R Z1100 u30 30),(R u101 Z1939 101),Z2804⟩,⟨Z551,(R u121 Z1277 121),Z2251,(R u121 Z3149 121)⟩,⟨Z705,Z1543,Z2392,Z3401⟩⟩,⟨⟨⟨Z267,Z3668,Z267,Z267⟩,Z935,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2646⟩,⟨⟨Z461,Z3868,Z461,Z461⟩,(R u7 Z1139 7),(R Z2059 u103 103),(R u128 (R u120 Z2890 120) 128)⟩,⟨(R Z595 u92 92),(R (R (R Z1340 u82 82) u92 92) u122 122),(R u37 Z2285 37),Z3211⟩,⟨(R u71 Z742 71),Z1562,Z2439,Z3446⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3716,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 (R Z1019 u82 82) 84),(R Z1840 u44 44),(R u37 Z2710 37)⟩,⟨⟨Z485,Z3941,Z485,Z485⟩,Z1196,Z2124,(R u121 Z2935 121)⟩,⟨Z631,(R Z1392 u92 92),Z2339,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z773,Z1590,(R u57 Z2503 57),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3530,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z778,Z1597,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z339 7),Z3724,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1025,Z1859,(R u101 Z2742 101)⟩,⟨⟨Z492,Z3958,Z492,Z492⟩,(R u120 (R u84 Z1215 84) 120),(R Z2142 u58 58),(R u121 Z2940 121)⟩,⟨Z641,(R Z1470 u30 30),Z2344,Z3320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,Z805,Z1723,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3764,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1075 u69 69),(R u37 Z1909 37),Z2788⟩,⟨⟨Z526,(R (R Z4144 u60 60) u124 124),Z526,Z526⟩,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨Z682,Z1529,Z2372,Z3351⟩⟩,⟨⟨⟨Z182,Z3645,Z182,Z182⟩,Z869,Z1754,(R Z2616 u59 59)⟩,⟨⟨Z450,Z3823,Z450,Z450⟩,Z1117,Z2029,(R (R Z2829 u39 39) u56 56)⟩,⟨(R (R Z572 u28 28) u44 44),Z1296,Z2260,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z716 7),Z1549,(R Z2407 u39 39),Z3425⟩⟩,⟨⟨⟨Z287,Z3691,Z287,Z287⟩,(R u84 Z945 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u84 Z2677 84)⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,(R u7 Z1149 7),(R u57 Z2076 57),(R u128 (R u120 Z2900 120) 128)⟩,⟨Z600,(R (R Z1366 u28 28) u59 59),(R u101 Z2307 101),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z751 71),Z1568,(R (R Z2460 u44 44) u64 64),Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3550,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z787,Z1606,(R Z2537 u97 97)⟩,⟨⟨(R u7 Z343 7),Z3750,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1041,Z1868,Z2758⟩,⟨⟨Z499,Z3979,Z499,Z499⟩,(R u120 (R u84 Z1221 84) 120),Z2158,(R u121 Z2944 121)⟩,⟨(R Z649 u69 69),Z1475,Z2348,Z3324⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3596,(R Z87 u82 82),(R Z87 u82 82)⟩,Z810,Z1728,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z405 1),Z3778,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1082,(R u37 Z1913 37),(R u120 Z2793 120)⟩,⟨⟨Z538,(R (R Z4159 u60 60) u124 124),Z538,Z538⟩,(R u57 Z1254 57),Z2217,(R u57 Z3124 57)⟩,⟨Z694,Z1534,Z2376,Z3382⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3654,(R u84 Z186 84),(R u84 Z186 84)⟩,Z882,Z1758,Z2630⟩,⟨⟨Z454,Z3833,Z454,Z454⟩,(R Z1125 u82 82),(R u120 Z2049 120),(R u120 Z2837 120)⟩,⟨Z579,(R (R Z1313 u30 30) u58 58),(R Z2270 u124 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z723 7),Z1554,Z2415,Z3433⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3706,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z952 84),Z1822,(R u120 Z2685 120)⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨Z618,Z1384,Z2325,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z761,Z1579,(R u128 Z2480 128),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3568,(R u1 Z38 1),(R u1 Z38 1)⟩,Z795,(R (R Z1630 u30 30) u64 64),Z2548⟩,⟨⟨(R u71 Z362 71),Z3756,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1051,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2771⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R u84 Z1225 84),(R Z2167 u122 122),(R u121 Z3038 121)⟩,⟨(R Z673 u30 30),Z1494,Z2359,Z3331⟩⟩,⟨⟨⟨Z156,Z3615,Z156,Z156⟩,(R u1 Z821 1),(R Z1734 u33 33),(R (R Z2592 u82 82) u122 122)⟩,⟨⟨(R u65 Z424 65),Z3784,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1092,(R u101 Z1936 101),Z2797⟩,⟨Z546,(R u121 Z1271 121),Z2221,(R u121 Z3142 121)⟩,⟨Z702,Z1538,Z2385,Z3388⟩⟩,⟨⟨⟨Z259,Z3663,Z259,Z259⟩,Z917,(R Z1763 u97 97),Z2643⟩,⟨⟨Z458,Z3854,Z458,Z458⟩,(R u7 Z1132 7),(R u120 Z2054 120),(R Z2858 u103 103)⟩,⟨Z590,(R (R Z1337 u92 92) u122 122),Z2276,(R u128 Z3200 128)⟩,⟨(R u71 Z736 71),Z1558,(R Z2432 u103 103),Z3441⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3712,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1006 84),Z1834,Z2700⟩,⟨⟨Z482,Z3885,Z482,Z482⟩,(R u71 Z1175 71),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨Z626,(R Z1389 u92 92),Z2333,(R u128 Z3300 128)⟩,⟨Z770,Z1584,(R u57 Z2493 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3574,(R u1 Z43 1),(R u1 Z43 1)⟩,Z799,(R u128 Z1641 128),Z2557⟩,⟨⟨(R u71 Z368 71),Z3760,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1062,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2780 120)⟩,⟨⟨Z520,(R (R Z4076 u60 60) u124 124),Z520,Z520⟩,(R u57 Z1239 57),Z2183,Z3105⟩,⟨(R Z677 u30 30),Z1498,Z2366,Z3337⟩⟩,⟨⟨⟨Z178,Z3619,Z178,Z178⟩,(R u65 Z849 65),Z1750,Z2601⟩,⟨⟨Z443,Z3791,Z443,Z443⟩,(R Z1101 u30 30),Z1957,Z2806⟩,⟨(R Z567 u28 28),(R u121 Z1279 121),Z2253,(R u121 Z3150 121)⟩,⟨(R u7 Z707 7),Z1544,Z2394,Z3412⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3670,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z938 u3 3) u20 20),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2647⟩,⟨⟨Z462,Z3873,Z462,Z462⟩,(R u7 Z1141 7),Z2064,(R u128 (R u120 Z2893 120) 128)⟩,⟨(R Z596 u92 92),Z1341,(R u37 Z2291 37),Z3225⟩,⟨(R u71 Z745 71),Z1563,(R (R Z2456 u44 44) u64 64),Z3449⟩⟩,⟨⟨⟨Z334,Z3718,Z334,Z334⟩,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z1842 u44 44),(R u37 Z2712 37)⟩,⟨⟨Z486,Z3944,Z486,Z486⟩,(R (R Z1205 u20 20) u56 56),Z2135,(R u121 Z2936 121)⟩,⟨Z632,Z1393,Z2340,(R u128 (R Z3313 u124 124) 128)⟩,⟨Z774,Z1591,(R u57 Z2506 57),Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487148 ok2487148)
