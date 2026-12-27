import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2487461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (lf 2886000675) (lf 106115691405487) (lf 1044961022799544484)) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (lf 32438613270563) (lf 6241787981) (lf 1135037413527748780)) (node (node (lf 47832447000599) (lf 138550545711156) (lf 47832447000599) (lf 47832447000599)) (lf 3288719405) (lf 972895731106496662) (lf 1711436586065690716)) (node (lf 8117288054694580748428) (lf 34638576050203) (lf 1826911) (lf 3358995))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 9371810785588751548590) (lf 1908841)) (node (node (lf 10403094675) (lf 3473791) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 1712209) (lf 7449747505)) (node (node (lf 963870386419859607) (lf 125356808634426) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691421747) (lf 6376087579) (lf 1720444884026638398)) (node (lf 12819112095) (lf 9224227824150620029082) (lf 1008928926708973726) (lf 3277083))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (lf 125906229502117) (lf 869299194305052832) (lf 15906726059)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 130304812884133) (lf 14430134419) (lf 1859795)) (node (node (lf 88520954912905) (lf 1884262) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 68725718605909) (lf 141304224555201)) (node (lf 35736342732817) (lf 139101174472885) (lf 9445746397716005191840) (lf 3440941))) (node (node (node (lf 112710479093893) (lf 3506535) (lf 112710479093893) (lf 112710479093893)) (lf 1035927981531652258) (lf 125358017388676) (lf 8389500973)) (node (node (lf 86321931657349) (lf 1409068) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 990910679573217428) (lf 8523833435)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 139103053766869) (lf 3482023)) (node (lf 106113677893777) (lf 35738356244511) (lf 1876069) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 11476967587) (lf 106115691372703) (lf 61029942616103)) (node (node (lf 5436219409) (lf 3277179) (lf 5436219409) (lf 5436219409)) (lf 10994520702001000833058) (lf 5167947789) (lf 8523735143)) (node (node (lf 10256777044239291965458) (lf 1490998) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3288702993) (lf 14564384981) (lf 208915598770268)) (node (lf 8117414157133615890572) (lf 11585104751532957843482) (lf 53332690001951) (lf 3227927))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (lf 11611185315) (lf 9371806279240076607646) (lf 1908967)) (node (node (lf 14161207443) (lf 94568200896536) (lf 14161207443) (lf 14161207443)) (lf 26941055082509) (lf 15034097868) (lf 1657385143260282928)) (node (node (lf 13745439023113) (lf 1572928) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 14832853203) (lf 1153061709118554334)) (node (lf 14966579355) (lf 106115557187765) (lf 53332690051105) (lf 3522845))) (node (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (lf 30239724199971) (lf 1153027620096835744) (lf 15772442795)) (node (node (lf 29139004465157) (lf 1277980) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488486564) (lf 51132995624981) (lf 17248887001)) (node (node (lf 972865490711134344) (lf 123159530176596) (lf 972865490711134344) (lf 972865490711134344)) (lf 29140480991253) (lf 68725987057749) (lf 3187075)) (node (lf 53328528744465) (lf 103915996946589) (lf 6913040483) (lf 3375413))) (node (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (lf 15637815463) (lf 1753287) (lf 68726792233005)) (node (node (lf 117108257235077) (lf 125355869110316) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 1761367) (lf 114248139091603012690067514)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 1396149973036613654) (lf 123709890928797) (lf 3178761)) (node (lf 123705863905425) (lf 69823350956087) (lf 13134568226422340206660) (lf 3244351)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 15235113123) (lf 105015911309487) (lf 13208364209366475784230)) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (lf 102815948431523) (lf 14027432133) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 125356540198966) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 14564368537) (lf 1153060609606779068)) (node (lf 6375612447) (lf 138001528627387) (lf 12913288357932669026334) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (lf 125906229436579) (lf 175926223028272) (lf 7315742763)) (node (node (lf 1220629) (lf 116558433779736) (lf 1220629) (lf 1220629)) (lf 11068532859376786292748) (lf 6107603027) (lf 1007667)) (node (node (lf 1261025489527685128) (lf 125357211287616) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959840787) (lf 16846151899) (lf 1148555359906676926)) (node (lf 1318945) (lf 103916399665325) (lf 1585320401457348640) (lf 3211559))) (node (node (node (lf 24740957921293) (lf 3424613) (lf 24740957921293) (lf 24740957921293)) (lf 1324114368627269666) (lf 1459212463857246212) (lf 8389501035)) (node (node (lf 83417800140907063963435012) (lf 125354795368476) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 1900760)) (node (node (lf 32437539397651) (lf 139652204838996) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 68725987057693) (lf 3260675)) (node (lf 88521357631641) (lf 7084401006900703232156) (lf 6913024035) (lf 3506485))) (node (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (lf 127555161342116) (lf 876635) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 1540282755446259734) (lf 16980598971)) (node (lf 88521223397517) (lf 105015642742935) (lf 121510330736797) (lf 3195149)) (node (lf 8265006124671624773784) (lf 69823216705591) (lf 130307766132963) (lf 3375425)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 55528357404707) (lf 140200551866527) (lf 1071984270166999206)) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (lf 129205167022243) (lf 15906480325) (lf 131407344877742)) (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 6376104027) (lf 69827243663455)) (node (lf 6375596055) (lf 102816351084699) (lf 140202833862871) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (lf 12148056197) (lf 175926222913568) (lf 7181459499)) (node (node (lf 29139004465171) (lf 126454038577176) (lf 29139004465171) (lf 29139004465171)) (lf 130303739125925) (lf 14430150867) (lf 1666398938913718322)) (node (node (lf 119307280507029) (lf 1736788) (lf 119307280507029) (lf 119307280507029)) (lf 12148170899) (lf 1810525) (lf 17249067233)) (node (lf 53330676293663) (lf 139100906021037) (lf 141302345490653) (lf 3195179))) (node (node (node (lf 86321394720901) (lf 3359079) (lf 86321394720901) (lf 86321394720901)) (lf 12282355879) (lf 125907840311429) (lf 8389501029)) (node (node (lf 117108257235091) (lf 98967589650476) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 121510599237829) (lf 8389615723)) (node (node (lf 87421711769747) (lf 138552827412566) (lf 87421711769747) (lf 87421711769747)) (lf 99517749035156) (lf 68725718491165) (lf 3350935)) (node (lf 123708011454623) (lf 9298023808193998979228) (lf 15772475619) (lf 3424567))) (node (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 127555161325704) (lf 1925339) (lf 1135037413930598604)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 122610110881943) (lf 16846250171)) (node (lf 121506840682637) (lf 100617260679318) (lf 8265136760400524181660) (lf 3211535)) (node (lf 1335331) (lf 69823216672799) (lf 128108474179749) (lf 3506497))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (lf 6644097059) (lf 106115691405471) (lf 1062975421309026468)) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (lf 58826892337187) (lf 5436448781) (lf 1957999)) (node (node (lf 47832446984211) (lf 139650057355316) (lf 47832446984211) (lf 47832446984211)) (lf 4362477615) (lf 999917878962077846) (lf 208915598884972)) (node (lf 8117414157133615939732) (lf 11584834533905444192282) (lf 53332690034775) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 9371810785588751548574) (lf 7047274597)) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (lf 26941055131685) (lf 6510223437) (lf 7315529777)) (node (node (lf 963870386419851410) (lf 126456320278586) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959857203) (lf 6107586587) (lf 141304358887647)) (node (lf 14966595743) (lf 9224227824150619963546) (lf 1144037465621479582) (lf 3326235))) (node (node (node (lf 145136608681988) (lf 3408225) (lf 145136608681988) (lf 145136608681988)) (lf 125905692565637) (lf 1153027620231151792) (lf 16040943843)) (node (node (lf 29138736029701) (lf 100066027552796) (lf 29138736029701) (lf 29138736029701)) (lf 130303739076749) (lf 14698569875) (lf 1859763)) (node (node (lf 720660063086346376) (lf 2064508) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824083) (lf 51133398294557) (lf 17248821441)) (node (lf 53328528777233) (lf 106115557073053) (lf 9445746397716005126304) (lf 3457325))) (node (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (lf 11879637157) (lf 1630279) (lf 7315497005)) (node (node (lf 99516339658901) (lf 116559775957036) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 972894631594852500) (lf 8523833403)) (node (node (lf 120409073868947) (lf 139653010145376) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973036711974) (lf 121510733455517) (lf 3514795)) (node (lf 123705863938193) (lf 69823350956091) (lf 55531981545509) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 15235063971) (lf 140200686117047) (lf 61029808136231)) (node (node (lf 10805715085) (lf 3375485) (lf 10805715085) (lf 10805715085)) (lf 10994736874783114616866) (lf 7315628109) (lf 7449927727)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 4362477585) (lf 15101272279) (lf 141304224522429)) (node (lf 2214846491) (lf 11585104749883086422042) (lf 69825498701855) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (lf 12148056227) (lf 1581121) (lf 1908965)) (node (node (lf 12013756563) (lf 98966247473176) (lf 12013756563) (lf 12013756563)) (lf 11068262641749675245580) (lf 14027423888) (lf 1657384043480219696)) (node (node (lf 18143619768329) (lf 116561118134336) (lf 18143619768329) (lf 18143619768329)) (lf 3691405347) (lf 16846135515) (lf 1153061709118554302)) (node (lf 12819095703) (lf 106115557187757) (lf 53332689952801) (lf 3178785))) (node (node (node (lf 10268844169) (lf 3539297) (lf 10268844169) (lf 10268844169)) (lf 56628540137507) (lf 1613893) (lf 9224444023324234498218)) (node (node (lf 46731190509573) (lf 116558702215196) (lf 46731190509573) (lf 46731190509573)) (lf 8707655931444491223180) (lf 1531274456545771588) (lf 17181769944)) (node (node (lf 972865490711117960) (lf 125358553464916) (lf 972865490711117960) (lf 972865490711117960)) (lf 169328347856932) (lf 53332555767837) (lf 3195139)) (node (lf 53330676293657) (lf 139100905971885) (lf 7181475939) (lf 3391797))) (node (node (node (lf 385041) (lf 3244399) (lf 385041) (lf 385041)) (lf 15637733513) (lf 1884359) (lf 139104127639781)) (node (node (lf 117110136316053) (lf 126455380754476) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 1540282755446358086) (lf 17114833147)) (node (node (lf 10477894764999764770828) (lf 138553901154406) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 11437260579116744491030) (lf 139103322218701) (lf 3211529)) (node (lf 123708011454617) (lf 69823350956079) (lf 13134568226422340206628) (lf 3277119)))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (lf 8338730055520019054755) (lf 105015911309471) (lf 128108608643239)) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167038635) (lf 14832771277) (lf 131407411994799)) (node (node (lf 118209782161559) (lf 126456051843126) (lf 118209782161559) (lf 118209782161559)) (lf 12953460911) (lf 15101272217) (lf 1139548160517701820)) (node (lf 4228112411) (lf 103916399648923) (lf 12913288357382577635358) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (lf 12148121765) (lf 175926223028256) (lf 7449960547)) (node (node (lf 15944596496403) (lf 117657945423896) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786243596) (lf 5704933395) (lf 811091)) (node (node (lf 1261025489527668744) (lf 126456722931776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12282405043) (lf 14967070875) (lf 17249067261)) (node (lf 18144022470681) (lf 103916399665309) (lf 12986944728738600452128) (lf 3227943))) (node (node (node (lf 24740957888517) (lf 3457381) (lf 24740957888517) (lf 24740957888517)) (lf 11745419427) (lf 1459221259950268420) (lf 7315742765)) (node (node (lf 83418980732527781374738436) (lf 126454307012636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 1531274456545656852) (lf 17181769944)) (node (node (lf 50031738724379) (lf 123159664394326) (lf 50031738724379) (lf 50031738724379)) (lf 169328347742228) (lf 68725718556749) (lf 3285391)) (node (lf 106113677910173) (lf 9298023808194401697964) (lf 15504023779) (lf 3522869))) (node (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (lf 1044931881714614408) (lf 181426532859980) (lf 139104127590573)) (node (node (lf 117110136283269) (lf 102266661453876) (lf 117110136283269) (lf 117110136283269)) (lf 16040452267) (lf 122610110882003) (lf 17114816747)) (node (lf 121506572230805) (lf 855784546461073558) (lf 139103053717661) (lf 3244301)) (node (lf 8265006124671624773776) (lf 69823216705583) (lf 128108474425541) (lf 3408193)))) (node (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (lf 55528894275619) (lf 140200551833775) (lf 1044962122311188646)) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (lf 1053937981860438178) (lf 13758931085) (lf 139654017663150)) (node (node (lf 819742003801809042) (lf 1523770) (lf 819742003801809042) (lf 819742003801809042)) (lf 12953460881) (lf 6241869851) (lf 1720444884832075870)) (node (lf 6375858207) (lf 138001260044443) (lf 140202833862815) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3293535) (lf 13221798021) (lf 13221798021)) (lf 15369412773) (lf 106115691421873) (lf 109412288176133265261609002)) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (lf 103915460059277) (lf 14698586323) (lf 2056419)) (node (node (lf 88520954929289) (lf 1753174) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 53332555817045) (lf 17249067201)) (node (lf 18143888220177) (lf 139100906021021) (lf 123710025212065) (lf 3309867))) (node (node (node (lf 95118293082253) (lf 3408231) (lf 95118293082253) (lf 95118293082253)) (lf 15503581351) (lf 125908377182341) (lf 7315693645)) (node (node (lf 99516339626131) (lf 100067101294636) (lf 99516339626131) (lf 99516339626131)) (lf 7449485359) (lf 121510599237781) (lf 8389615707)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 3416479)) (node (lf 88521223381137) (lf 1564735) (lf 15504007331) (lf 3473719))) (node (node (node (lf 1140957193) (lf 3391859) (lf 1140957193) (lf 1140957193)) (lf 1400875) (lf 15705260236) (lf 1135037413930598572)) (node (node (lf 30238247673875) (lf 123157382692916) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 119311441649815) (lf 16846119099)) (node (lf 121508719763613) (lf 104465886920854) (lf 9298167940976811344028) (lf 3244303)) (node (lf 2617548835) (lf 96111964126363120197550110) (lf 130307497435301) (lf 3522881))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (lf 6644129827) (lf 140200686117051) (lf 1062977070777794724)) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (lf 58827831877675) (lf 6241755205) (lf 7449960551)) (node (node (lf 47832447049751) (lf 102266795671606) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605713) (lf 999917328870719638) (lf 208915598884956)) (node (lf 8117414157133615939724) (lf 11585104751532957909034) (lf 69825498701915) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (lf 10773132750418740527108) (lf 9371810785588751483038) (lf 15638257893)) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (lf 59926672416811) (lf 6510223377) (lf 1657385143260479568)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 104576584825608357357961242) (lf 141304358887615)) (node (lf 10671579287) (lf 9224218816401005428890) (lf 1843297) (lf 3391773))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 1153027620231151776) (lf 16846282987)) (node (node (lf 46730922074117) (lf 102265050841116) (lf 46730922074117) (lf 46730922074117)) (lf 130304812884109) (lf 981902380739747986) (lf 1728691)) (node (node (lf 972865490711134356) (lf 2080894) (lf 972865490711134356) (lf 972865490711134356)) (lf 6863008549520194945170) (lf 68725718605853) (lf 1157564759124213952)) (node (lf 53330676293661) (lf 139101174472877) (lf 9445746396616225063072) (lf 3522861))) (node (node (node (lf 918820095555379332) (lf 3359083) (lf 918820095555379332) (lf 918820095555379332)) (lf 11208532105) (lf 21878194247) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 117659287601196) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 990909030104334484) (lf 8255266875)) (node (node (lf 981871590655615122) (lf 126459138850916) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149973036711958) (lf 139103053766813) (lf 3547567)) (node (lf 123708011454621) (lf 35738356211759) (lf 57731139018789) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 140200686117039) (lf 13208364209916567371846)) (node (node (lf 10805715081) (lf 3391869) (lf 10805715081) (lf 10805715081)) (lf 10994736881380318601250) (lf 6241755149) (lf 8523735087)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 11215908654132681342992) (lf 14564384921) (lf 1153060609606910172)) (node (lf 2214846487) (lf 105016045559987) (lf 69825364418591) (lf 3326231))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (lf 15369281699) (lf 35738356162593) (lf 1925227)) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (lf 11068532859376786292772) (lf 1728595) (lf 1007715)) (node (node (lf 1261025489527685140) (lf 117660629778496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3691405331) (lf 14832853147) (lf 1153061709118423230)) (node (lf 14966579351) (lf 106115557187741) (lf 53332555735073) (lf 3178789))) (node (node (node (lf 83572548509828) (lf 3375461) (lf 83572548509828) (lf 83572548509828)) (lf 56628540203047) (lf 55531042086981) (lf 1941613)) (node (node (lf 46732801187861) (lf 117658213859356) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486540) (lf 1531274456545771540) (lf 2097384)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 169328347856916) (lf 68725987057741) (lf 3227907)) (node (lf 53330676293649) (lf 139100905971869) (lf 6778806307) (lf 3424565))) (node (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 15637717129) (lf 745549) (lf 130307900350637)) (node (node (lf 99516339626117) (lf 138550008840236) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 1540282755446358038) (lf 16980599019)) (node (node (lf 10478164982626875818004) (lf 139653412798566) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015642841255) (lf 139103322218653) (lf 3227913)) (node (lf 123708011454609) (lf 69823350956063) (lf 13134568224772871192612) (lf 3326271)))) (node (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 140200551866551) (lf 131407277777063)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 102816082649251) (lf 15906513101) (lf 140203773485231)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 12953460909) (lf 1008925627905638552) (lf 1153060608667254972)) (node (lf 6375596059) (lf 105015911276715) (lf 123710025195735) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 11611185285) (lf 1441187619047604256) (lf 8255299691)) (node (node (lf 29138736029715) (lf 123155503644696) (lf 29138736029715) (lf 29138736029715)) (lf 97318390292645) (lf 6107619411) (lf 811059)) (node (node (lf 88520954929301) (lf 138551351017536) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 14698569883) (lf 141304359002337)) (node (lf 35736342749213) (lf 139100906021045) (lf 1585320401457250336) (lf 3260711))) (node (node (node (lf 9887797112474236461060) (lf 3506533) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12282290339) (lf 125908377247941) (lf 68726792478821)) (node (node (lf 86321931657363) (lf 138548935098396) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 121510599237843) (lf 2056315)) (node (node (lf 10404368998033204142098) (lf 125358687682646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366241173668) (lf 51132995575837) (lf 3293443)) (node (lf 123705863954589) (lf 9298023808194401632412) (lf 15772459235) (lf 3359031))) (node (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 127554490237064) (lf 1794253) (lf 130307497500845)) (node (node (lf 6641530511650192507012) (lf 1474612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 119311441748167) (lf 17114816731)) (node (lf 121508719730843) (lf 104465887019174) (lf 139103053652125) (lf 3326221)) (node (lf 8265006124671624741008) (lf 69823216705567) (lf 130307497681093) (lf 3440961)))) (node (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (lf 29140078338053) (lf 140200551833759) (lf 1071984270166769830)) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053944579064430763) (lf 15906611405) (lf 139654017630382)) (node (node (lf 963857191877664914) (lf 117660227125306) (lf 963857191877664914) (lf 963857191877664914)) (lf 864788446912544912) (lf 6376087635) (lf 1720444884832075838)) (node (lf 10805829787) (lf 7010609527555859234970) (lf 140202699612375) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369281669) (lf 141300197744829) (lf 16040960235)) (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 130303739125901) (lf 14295916691) (lf 2056403)) (node (node (lf 119307817394327) (lf 1835104) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 68725987057755) (lf 17249050849)) (node (lf 35736342732825) (lf 106115557138605) (lf 123710025179297) (lf 3375405))) (node (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (lf 15503646887) (lf 125358554316997) (lf 7315693613)) (node (node (lf 117108525670547) (lf 102266124582956) (lf 117108525670547) (lf 117108525670547)) (lf 4228243499) (lf 121510330671253) (lf 8389615675)) (node (node (lf 102814874558611) (lf 125359358771296) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 105181121531399715726917660) (lf 3424517)) (node (lf 106113677893785) (lf 35738356244535) (lf 15772442787) (lf 3506487))) (node (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (lf 32438747504683) (lf 1679437) (lf 1067481769849749676)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 999917878962176198) (lf 2072701)) (node (lf 121508719730829) (lf 855784546461073558) (lf 9298167940976811278492) (lf 3260687)) (node (lf 2885984291) (lf 96114251522628260181950494) (lf 1062977070778040516) (lf 3547567))))) (node (node (node (node (node (lf 141839281831940) (lf 3342663) (lf 141839281831940) (lf 141839281831940)) (lf 11208532131) (lf 106115691372719) (lf 1892455)) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (lf 58827831861283) (lf 7315497029) (lf 8523735147)) (node (node (lf 10256777031044749778962) (lf 105565330604086) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4362477613) (lf 123709622509781) (lf 1711436586065690716)) (node (lf 8117414155484147122316) (lf 11585104751532957909018) (lf 69825498701911) (lf 3211543))) (node (node (node (lf 78582687194285503361908741) (lf 3408215) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10773348923200854310916) (lf 9371810785588483047582) (lf 15638257893)) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (lf 24741897609229) (lf 1513262256791060496) (lf 1657385143260479536)) (node (node (lf 18143619768341) (lf 139650460008506) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 14967087323) (lf 141304358756543)) (node (lf 12819095707) (lf 9224227823600260169882) (lf 53332690051153) (lf 3490077))) (node (node (node (lf 9731907717) (lf 3490145) (lf 9731907717) (lf 9731907717)) (lf 1368103) (lf 1153027620231053472) (lf 16040943787)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (lf 6936768500368374268044) (lf 1744981) (lf 137454121795762)) (node (node (lf 972861642219094152) (lf 117661971955796) (lf 972861642219094152) (lf 972861642219094152)) (lf 1482805) (lf 53332555767885) (lf 3162371)) (node (lf 35736342700049) (lf 139101174472861) (lf 1859683) (lf 3178801))) (node (node (node (lf 918828891648401540) (lf 3391851) (lf 918828891648401540) (lf 918828891648401540)) (lf 15637733541) (lf 21878325319) (lf 68726792429613)) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (lf 11879702699) (lf 990910679573102740) (lf 8255135803)) (node (node (lf 981886983952621714) (lf 138553766936676) (lf 981886983952621714) (lf 981886983952621714)) (lf 1396146124410372118) (lf 139103322218709) (lf 3383707)) (node (lf 106113677861009) (lf 35738356211743) (lf 59930162274341) (lf 3522875)))) (node (node (node (node (lf 10872832132) (lf 3260747) (lf 10872832132) (lf 10872832132)) (lf 12013854883) (lf 140200686117023) (lf 13208364209916567371814)) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (lf 102816082665643) (lf 7315496973) (lf 13503584176538450182190)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 15101272277) (lf 1153060609606910140)) (node (lf 4228128799) (lf 105016045559979) (lf 12913153249393756520478) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (lf 99517413499043) (lf 1441187619047604256) (lf 7449976939)) (node (node (lf 7748434236364146507923) (lf 1245208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 90673421184014633310388236) (lf 5839167571) (lf 1007699)) (node (node (lf 1261021641035644936) (lf 123158187999296) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959840803) (lf 14967070931) (lf 1153061708313116862)) (node (lf 14966841503) (lf 139101174472891) (lf 1585320401457348688) (lf 3309861))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (lf 1324087980348203042) (lf 55531042021381) (lf 7315742821)) (node (node (lf 46732801122309) (lf 123155772080156) (lf 46732801122309) (lf 46732801122309)) (lf 8707709974640019669132) (lf 1531270608053633044) (lf 2097368)) (node (node (lf 32437673631771) (lf 138552693194836) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 53332555702301) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 139100905906333) (lf 7181492323) (lf 3473717))) (node (node (node (lf 148437157003280) (lf 3375473) (lf 148437157003280) (lf 148437157003280)) (lf 96768164659336) (lf 876621) (lf 139104127639725)) (node (node (lf 117108525670533) (lf 139649520484396) (lf 117108525670533) (lf 117108525670533)) (lf 11745452199) (lf 1540278906820018198) (lf 16980599003)) (node (node (lf 10478164982626875768844) (lf 139654889193596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 100617327796375) (lf 139103053717709) (lf 3178765)) (node (lf 8264866511433774596240) (lf 34638576148511) (lf 13134568226422339960868) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (lf 29140078338083) (lf 140200551866543) (lf 1071984270166999238)) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (lf 129205167055019) (lf 14832738501) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 11879686289) (lf 1794139) (lf 2089087)) (node (lf 4228112407) (lf 105015911276699) (lf 140202833862875) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (lf 15369347237) (lf 1441187619047604256) (lf 7449960491)) (node (node (lf 46730922074131) (lf 125354526933016) (lf 46730922074131) (lf 46730922074131)) (lf 103915728511147) (lf 5839151123) (lf 679987)) (node (node (lf 84122774184073) (lf 139650862661696) (lf 84122774184073) (lf 84122774184073)) (lf 12148170915) (lf 9224371956933029675162) (lf 141304359002305)) (node (lf 35736342749209) (lf 103916399599773) (lf 1585320401323032608) (lf 3309863))) (node (node (node (lf 9887797121270329483268) (lf 3539301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15503515811) (lf 117111747289221) (lf 68726792478765)) (node (node (lf 99516071190675) (lf 139648446742556) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 119311307530437) (lf 8523849851)) (node (node (lf 10404369013426501148690) (lf 126458199326806) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366241173652) (lf 68725718556701) (lf 3326211)) (node (lf 106113677910169) (lf 9298010295745849426076) (lf 15369789603) (lf 3408183))) (node (node (node (lf 11678236816) (lf 3482023) (lf 11678236816) (lf 11678236816)) (lf 127555161342088) (lf 1925325) (lf 139104127393965)) (node (node (lf 7822122132367603810436) (lf 116560312827956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 119311441748119) (lf 17114816699)) (node (lf 121506840682645) (lf 104465887019158) (lf 9298167940976811344076) (lf 3162383)) (node (lf 8265006124671490523280) (lf 69823216672815) (lf 125909316706469) (lf 3473729)))) (node (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (lf 55528894341157) (lf 7084410014100092207262) (lf 1071983720075411622)) (node (node (lf 10134659219) (lf 3441023) (lf 10134659219) (lf 10134659219)) (lf 1053944579064422562) (lf 15906480269) (lf 7449976881)) (node (node (lf 963870386017198226) (lf 123157785346106) (lf 963870386017198226) (lf 963870386017198226)) (lf 1466419) (lf 8255168603) (lf 1720444884831944766)) (node (lf 10805829783) (lf 9224227824150620029098) (lf 140202699579551) (lf 3244315))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 141300197744817) (lf 15906726115)) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (lf 130304812916909) (lf 14698602707) (lf 2056371)) (node (node (lf 119307280507017) (lf 1867876) (lf 119307280507017) (lf 119307280507017)) (lf 12282388627) (lf 53332555816989) (lf 17249050817)) (node (lf 53328528777241) (lf 106115557138589) (lf 123709890961569) (lf 3391789))) (node (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 116561924366468) (lf 8389501005)) (node (node (lf 117110136283283) (lf 105564659515436) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 990910679573217476) (lf 8523833451)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 139103322218715) (lf 3449251)) (node (lf 123705863938201) (lf 35738356244527) (lf 1053968771944571042) (lf 3522871))) (node (node (node (lf 2214731785) (lf 3539315) (lf 2214731785) (lf 2214731785)) (lf 58827026571307) (lf 5436448837) (lf 1135037413930401964)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622125) (lf 999917878962176150) (lf 68727732019293)) (node (lf 6936696433977169445004) (lf 1531963) (lf 9298167940976408625308) (lf 3326223)) (node (lf 6644080675) (lf 106115691405495) (lf 1062977070778040484) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p2487461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdda09dc13b04dd2cf633b8714967709541ba480f906a1d4e2398753101d2ce603182d0966f0bbc106829e966b06940b34b3390921e5a598c37906ea03e41ed89a1825a10bc3b0c9a10f251d7e3e687cf0ebe1d8444888530e0e1ab42f54b2f87720a4c1674b058ba6189c5824b2d86660de2594c3070cc22ca2551c6dd07e22a8c3814b2b8c4217a42f785c9043e18a44754b298dba0f743818b27935a10c2592c5eb0d5a1c0a51bc6b1146d2c8e0e58a150e05202625184a508e6015440488850edd2c462b08b109643159c28784e6963f031c1a948259136209258ec33b07fe0e8258dc49d0c8211ea58cc0a10a5a059258bc1e70636111a58ac3a9147d1fae03783fd0efa21b43f54b138c5608f413a4783812201da069c00701a61d1c4428782962312ec2724b0f87821c42586c45508f52c2e11e845b0c0116562ca84bf09f92c260878076960f0fa42184b05845a17fa44cc89911361f22581c9a311152c0632286c695ff03a42714afd8bb6095c30d4afb81220bb403b47498e9220242394af98d12161c3904af7910e1d2a57ac30b15e712943554af1874214cc3984aef8dae1c0a576c32306a226e43814aeb910622420fbc63d0d360be4179839e83e307c403881f695d3020403f843695cf06a429985a295cb12bc2764ae38b92183a570c6e307092b7e358871e95bb26641a54adb85ee0bb413b4ad98dba0f7438289ad08692b5e448881d9106207256ac3f106c92b4e358870495a31e9c03b815b08260e823d3c28f0f4d2b3e258854109a12b3634486a495971934159480b901611ca564c32907ba0e1a563c3b107411e9e208839e8ec71d8c3d34ac58e661c42561c33306ad2b061918350957f105c20c8076957b1cd455dc5990e592ae614883a494cf10045334ab78b0e1c7a55ac19d07420e94547c1a1151d2ace187807695630eec3884aaf882a0dda556c25908220dca555c2ab056618c41464aa981b60d5a553c9ed12f60d52552c6ed0dde11ea551c71f154327dc4454a9f881a103c03b4a9d8a9216da517c73f0d992166517885895370ffc1bb4a9984b201da549c51115252a5e4e884ce952b1ccc3654a9381ca051a548c9d106a12a3e1788076951b174c2fe4a8b8ce617fa540c22f15011e9644787a49513174c3004a87883a0dda542c499092e1c32541c25d04e92a061e5835494ff1bac38647cb86a61d6e3ad87ca94fb035c1ac4a098dee0e9a3adc75b141129ee36b86670e0529e62ab8a778dba1c1253ac6af0e0929ce43b889294e3095419e837894df0c841a74a6d8a2229ae39f86ce94b7296c4294a6986660d52533c40300ed207e4298877103d299612c840706f5298e424889494c30bac52fc1a100ed2976189825904ed296e1a887610f9d1ea63b287a88f8721dc3e14a59862601da52bc871109f223c4274a5584560d52529c33706a929461e08354949f1d6c42185b6949b15440b74a4b895e133a524c6291281291e3c3879d910e1e723dfc88f0f7d29161e0835694870ce406b8356948325f43f947b9910e1ee24d8c9b10f4928fe19a8354942f285c47a4a3d897a02ba428c88310a128ee3af881d09a528e64a4873912a11ed643687b4946f27fc2184a358c561b32519c9f7108128c628486ce945f226c4374a2d86ca28ae09687d511361e3a514c68b0d0a289e03784730ef2221c4054a2588f215f2511c37506f206ac08e44d78d82135c3004a21886626941b24a1f8ad2138250ec5730e21286e375870e943318943664a17847624fa50ac9ad0871284e2d88a118ff2211e42488468bf31b242fc84e2941f14443684a0d8b62282e446888f108528263f98438940f12e42804a05935621c2501c9f710dd280619c80df06ad27fe38e89dd93ba226242ec88310b927f608583768fbf1d943ef49fb8c5617fa4fcc54b038a16c24fbc89b113127d606f897a93e70ccc1bb49f18de21b1a4f7c5d30c4e18624f6c33913d70cdc00749e9913e1f6644187d893cf0ccc12e83750c3618742ec82f90d3527864f0847a93cb13b44f1c89f1053220c41449e188aa17f24efc4bb0d8d277644d87f08fa71d943e949db897213f24ecc7cb13af223c3c849d58c9a1c0a4e9c6b90e0a21e444d888a93a326dc3e849cf81b212f427049cb8c02272c2ff49cd8aae1c124e5c49908bd272643c86b88ed301bc0218777110a1da24e3c0f106b51dfe403875980de1d643bf49c58aa216c24e1c21f069527061068260937f12bc35c49bd8a1a24ea4ddc3230e0e0d344dcc981112126de3b18820936b0c8c1a649af839626ba4d9c9ad086526c644787f2935f10cc38289ad8fe626ae447888c9353144436749a7913621624d2c7f11347226c3ea420b8416177a4d0c8830fe9267e0b7816d00a605440a7899d800e01bc3a588870ef11d3e003874d8e9e1d324cdc5eb13331f3c4cbc87710a52656191834a93270c841a5499186420d323fdc7650ff5263e2b0856f08f52636447881a931701c4039841e931302c41ad4987800e11cc3a68881101926162b3870c93071fd4190834b13031d7c3e64757800e1d643ab497f8dba1c0a4bec88f0f951f1e3bb88850f8d078e119835483ab078c0ea807692f708ac11c800e92f31ad41b149778aca15d423d4975849a1a2c307454f8946153c2db453f8a7e160c2d84973860e10c24b8c22b001d) (q (ReplayFast.packedGroup 6 0x19ac23d4c678dc60f8c55b4c658c7a1a62631c09f0239318647088c91502315a62fc1cb037a233a62ec8250f1d316e52b86a698b304642d184fc98af036c0074c558182152c2664c538dc62ada628c5d30c4a17fa627c6e3188d31361768698989714ec2a3847298931b8c1f1843113ba311e344871c988b1d5440284668b53040425787c90fa2209459989b7183a16a42664c438b0a162c513409d896603ec04e4c418966133261fc73f0e6624da61ec66f08f530ee19b822f06a92aa619c8aa89873128c5134c378c6e1eee00387bb051530d60aa8a47020d30ce38887150dda1bbc33b847a98632dec60e83db0b021cb2617c1cb172530b613e899c985718942e989ca98531d840994c278aa207140b64c25834a02940914bf5876e016c1634aed92ba086c4ce4ad1860619445134a098eb220fa44dc315088119e622d803b0cf20b42447c291181611ea444c34317ea11ea443c3210f5a0d344be87d6910b1bec29b48838baa1b1a440c33b082a282243fc3430682003a43ec325064e1d3a43dc33b082a1bdc1cf4877808e024a43ac5cb139121b603b815b073921a629686fb02c7058c433c3410749219636284e48f5b0c841b2466586420d8a0b1c6fb001e058c1a183a482c7058c007422797761d3c3d6880d0cca089a424c29308f520f61db8ad090771b7457647ef85f230923f6c7ef0fd91e8e3f787a28f1b1fbc3c647758fde1dd2003c83d000d202e41e883a8ea321b43a847b391021eca3c4c8810f11201644088048ffb221c405474b910e1d2a3c2c8870f091dc6443877080df2214037479b910a1e6a3e2c7fd0f8920be441882e804f220c0134781911e1e023bbc88f0eed1f8e44787e290572124415485f90ee21d2418c87710bd1dee44d877a8a4b226c292409d91360272374c8890dd11ae643f86b8905f21f435c478190f61ae231dc8690c751dee432863a8eef219c31d4525905e14923aec8310a4902763c0809c80df1ddc03747558ef601ba013c75d004d001e3aa80068ea31d440034c258e4a18f434d4ad186762b42578c6fb15e1300e20e8c02982f0cec1bb4b2f8cde2cba3d3c33b0f4d2ab619d8aac95ab0ca456a4bc5882a305a540c3371501270617789c096330bcc5e2417382e62c62571c68915c5308e5c78704984309741384c1f8b32170260ec4af020213b260dc78b07470e8c0374af7800e2bdc3c3477d8aae1df260cc6830e61305e37b87309513189c544474b8e96001a60ac04704dd0bee34182fa8fcf1ff43f347e191361f82530c09114c1304e18b8ab29823045c1bb4747800e089c3a388850f59272644d89c8981f05541c54c0d85220e7a605c6f9073d1d3618b807688470554003874d0f3d108621180750841302627f86c10c31301e0248148980b04641bb4c038b362a1c35f872c8a5714ac293872c970f2e1c1a64c018e0a2ffe4dc835297fb1afc1ba4bfb846a09ba5fcc33b076e2fd25fbc33b17eb1be4149839e97e71be431e872a97e3012c0a14bef862a11223d5c06f0eee22143d54bed846e18123e6c6910e551df606687cc874721b43be439d87461afc1ce4beb8b0e2ef25f4c52b0a5a0e825f3c05b02fd2f9611a827897c71b5c3824be180be08d41674bdf846e2a225eec4af09992f6e1bb8375021e2a625ecc25906e92f5e341871c97ab14a429384fc97a71024203807697a30c6c52c4bcf8e5e1cb435f864506ea097434c4bcd8836107403b4bcb8baa17fa5e4c6610e112bae382857f8d5e132a2bdc57f08ea15ea3e6c34d0f9a2bac3824bc781f2160427f4bc58c8e0a6a5e1c23d0bfd2f061148291058d2efe1488212977b1b5c38f4bbb910a1d1c0034801910220023b6c8810ed92ee62ed86c696371af4388870f0a522c6a527c5010a0612fc2d1488d949e22325dbc31508850506046802b028201325dac9a711152ece1a689d193a213325d8c6dd102315443824473902211ca5d7c7450d9d2eb6098876108712eae0638ba582661e5e5d2879697530c845d3c0c706992e9642487d106992e8e1908366974315cc2704a5f86f20ddc17a8a5e86e70dcc1328358904320845ca4b9f8d8a0d6a5cec33306b12e6e1ac86c509c52e6635886b50e0e2e5e42985ea972b15242664b9387ba0ca42178b91934a2dea5c7c6af09992e361e4835497171334410c821109222543824b89869e2e1e35b84cc970b1c1c5c1cad709992e0628586ce96ff21442f44b7d8e0628143554b7b82020d925bcc62b0c012dde12a8a228f8f0c641888076861b0c343e3806e94e71c0c2f4885394e6214a531ca630f2d2dd632c87028f27220c3c947998c521b2a3b2c7650f31288628786ce8ef31de403747d5820228823b3c7d50ece1fc42194b738b9218325b8c0f106ad2dbe0d4816696db018c1674a2d837a03045164b398cee2ce25b5c3cb03c52da6375894489271254249871496cf027c1ab4b6584760d525b1c7f512e52d8650885b696bf1cf44b14b5d842a0d62406c80d08e5275e0de84329037275c40d49bf895e132a43cc5c9095e133c4df8819113621e25adc1130a0116a62d4812c96b3031c5abc1cb02592cd60528b3496ab0c1c21c4b53839610ca5a8c3db06e92d3e28686ce969b04b45a5c0f906ed2d2628986ce968f0f1439f8714968b186c30b82f70d352d0e08b83789683031c2674b3f8226) (ReplayFast.packedGroup 6 0x1de43aa874b10fa02d41a649d1818e274444b88910fa620745c349d1818e2b4c3828ba70d5e274265cc68319713716193874a9b8708541a94cf5866633d26e0c3eb07da289a6dec6511b7936fe1818ad1144e36f636c87029b771a343438a26904312bc2a488209b73193450a4a0d941a1c126dbc02b006e09d26dac02f007609d26d9c23500be0b441638641053d27160df89c49b6318a430e4daf8e4a0be42124dad93561c226aecd5d108536ae28586d09b53311c32c8da49b4f1a2432c871b1b4b2a845774bb5976a2bba6d1c5131b0d36860898b5b0a061b14393837694171c0450585ae96e7188c3448b7295c7188c5714d9f8c561b426cec8530e11366e2c385890fd5366657783e913652e6e0758b9a9b2f15243844d958e261aec2ff4d938bae18042ff867108bd28ae51587ac9b23140427e81ad013e046a6afcd5f16a5363e62386ad0c1935ae3ee87d91056227c6b54a4f8a06140452786c5035e30126c6c37506f20f6c07c89e50e41362e6288d690bf93626037876f00a9361e31486d09b0b0c1c21b4d83861610e26bec6731af934a621b8d290d5136063fd84309aef1b7c6bb4d7f895e13aa6bec23718a135ee1f58303086d35e625c84de98871a2462387210dbe310a6bbc6e1144d35d607c85029ae717643634d718dc21c6a61cc4a5187135be0808b7b0d6e13b26b6c6b30bd935ae27686af156d13c623184f09ad300ec22f4d67817e35963cb812c8b530c842d44d638c521b324d2c9a50f5935860e280cd0872357e520834c9867197435346ef8dde158438848dd986623726aec98d099933663578cfa94b3356c66c8bd303a629642214d5b83c2356618d84488b53031c2d48ba69aaf1cf43674d558a1e1b4a6a9c97d174d35460638886903f17a440f84ca9a9f1cf4510481b837a133440d812c9a9b27243e44d4b8e7a28d26a4c6ef0e2131762768c5d025933ce39e8cf29a8f0cdc5bb4d4584e209d4047804c9a871bac3634d41837e04b269fc7330e5534f65018cfa9a771ccc3674d398486003a699c35917360ce419b8d329a6f174c30d4d358d8a1382699c45b001d34c648286dd122934be41788909a5b0f9c695c1b908652eae0e58baa9a53217c3fb4b838182155c5c18a789a4f10cc5208c949a3f14244ed42f785ea0bdc3954c298e722e0200bc0c30f9610e400b8c2885df0bbc68f4a9781862a5c099879112fa26341a78d25804a2d0254bc01700322a5a691cd21001e30361a08c0c9a430d0c0ae83a099d72dec6758c1c9a3f083414d4d1d86420fa41b24d1b84660cd41d883549a3327746434d17806e03da68ac33306e92a6e19d8a9a952f2a5c1a74d1382da05bc0c980570ee21de25a8c24716a1344623288051019343e0cf811a9a1b1384685c03908c1029e053812284bf2f4c1ba837704be2c22684c4b5096e261a683c33d1a0b0cfc0074d0386560cb43a54a15942a1c22462c3bf1189340634a872a940b2bbc50286a699ff1e4c4224cfd932e224c3814cfb8b0e1c6a67cc703140a1a9267bc70313720d2a67ac3bf06ad33ce28586ca99e317a435984ca99df0e141c3863102aa1e8c2394c1f8e72142c60f4ced8a0a13f408d86c9035611120ccc3bd033133ae41587dc99d322fc554800e98af234c0768c5699cf32b44614ce5995a2322671c3c901b60d6a51dc54914761c0254ec4a503922a720d9c14f036605b2514c6ab0d4e12942518a2899c315242578587172a13b409385b099bf0fc41948c5313d22dea66ec73b0d99336e2a4870111222074428833314d20d5c10a80b10bd61acc5ca4cd997a611124d7c549135d28ee51d889099af224440e84ca98af315c4694cd58b022ef20ccc44508920c6454f418d831a06642d8418b87c210cc0c5838687df0ca407e83ee99a70cbc1c54c0f8d6e12cc6074c8f8ffa0fdc6478a268b1b20344028a270b1a1192668c7b90ef1333e1aa835d06720cdc6564ccd87e21c72665c1c70871332646783c911cd203e343871c8ab7203c2ad4cc7995e233a662c5530cbe1c02661c339001d33060e38c70997f1a143064cbd838e1d52327c6af0dca1b9c242847287df0fbc1b245ef990617bc32d87fc8bcf196c32785e708e61d5c25980b7099d32ee2c0871e9973091c30743f787f20fdc3bc4cb790fa20320e1c1c30b6d32d60e284329967325c2668cb1890a3282657c0db195b03b40074cab8a7616c2654c48108fe134a653c3cb079a22fa652c4850ff9328e25185470b5d12162668485099d32863a988350ab9149625881530a86325c2924c9f87b6311a64ec1b707c210ca64dc6730e2532660db81990259325e25885190999325606389b495ef2bdc0844c93831e064438f4c7d8dc6162c63e4c918dc60fcc647c68d0e3917be64185ef089a1ff2646c0ed191708fc1ae47b58dc60f7419484330fe2268c3f089f715aa0d8c5708387190e1c7c38e80fb01fa0b8c100852102aa09443da87a098eb031c63a4c898c9a1c32643c3e3189d2d9e1ab8207006e315a21ec33306ea0de4511843d16cd3216344871a9907193c2e585ea990312c429d84cc98ff1a1c32786a698fb0fd438f4a0394061a9a63dca410695275e1f189d698f30f343884c7781f20df263ac9b507c631ba639ca41086131c63ad89b498df29042194c5998b21402636c3eb07da1d52635c67118d3))) (q (ReplayFast.packedGroup 6 0x1b1427e4ebf843e19745054a598e7e0f1c52c4bb7878a2eda75ec659122219343308c51046e236a70bc443088a0c4c70b4ebb857e18f433f4aa19542313a75cc5db04ae186275bc3b514a92dde0068b769d6b2e747398c5695072a0c3684eb3876e05740c34eb18caa376a757c37903560dd2756c6d70e353aae46880ed1ce13aa637b84150e553a5e1d98e969d4f1a14142863a970b12bc2ab80c117093a96375872d0e520be434c847708f218f4386870f079a15e2751c65d043e296c5054ea1867e0472678c707112220744288cf09d3f01640bf4e9d897a25ec362835895d726344d58aea9d37085467e4e859616116c74285d51d3315c42b1847a9d2f39fc3814d9d89c6138422585391b3a17a274ac4e309c2125c2304e9386ba3a4652a8ce69d1f0ce406d8358911b06fc2a8888c9d1b09c4047831c9d17096420d837499fb196467e8e529d1309c4016827696ef0cf45bb4e87862e011c5f24b3b867a2cea742cb0b01de1b04272485990b21a9a741c25d06f13a0610b874e834b198457740a5814a069269ec6230d1234f2350c1c50a961a826ffcdff06b939fe36e891a9cf71a243118e7a954f2aa473e8aa694ab0cdc52a4e7d81da39b273dc659140939e618e82789cef0ecc1ab4e75842a08ec505895c9ce703042ab8b8a9ce3003c06d88d09cdf1bc419a83b5074139ae46183cd155239ac19b800f19ce39b611c835c9cd7230c554835506ae08ac6734c798a72152c63c88c29c8f391c44e4e63925a0c1c4724d8d895e161c7318689048e3632734c92b060e238a733c933060e23aa732c931060e23a26d2c6611b49214e32c88531ca5398e3448e4310c2217407c889f06ee39861ed8af89cbf0fc46274e5d89c2037c0074e5b912229ea72cc64905e20a6a72bc3ff0885392636b85871c91395639986cc9ca7196450543f787ee1de46aec58b0e3d282e2e486230bd51a866ae85b08d3f1b5c2c38e5319f61a8434f8a0a9ca7227445189ab108e1c0435185ae99b3196436b8cd89ca302c44104e4f998e2e72726c6e31465336666c87009c970f241ae4e498aa206fc5064e47935629ea66cc6891116269c72148618b0e1a24721886110ba20ac44f8cd909d9391632c8bb58d122ed4721c5c90c46183a720cc390d421dea16ac1cd085a0e140fe82d5133906960d2811c9847165c37a872c96031f444c089b71122308a047c271011e09d221ec25d0c5210f458083750d862eaa71fc0cd017e22c2580c6291602097417c8b43175711a430d4b439ac609745d54b0184ba11a46d848118dae2042392c33f06ea0be4392837901522eac580869a887b097421e8adb867e2d0a21ec6290da22a0c6b1825d087a09d413b8adb04ba2eac30d84fb06f20dec19e833b087e003c6d7823500e20c725d5c6c30bb20dd4392869a950709743148db10c3213ec361837893ff08f4116800e887b18a4368850b0a1a142421e8d6304ba00fc54184fb06f20dec361831f067a0cec1ed8619001e246c3418725005a011c1388bd305fa38fc4ff88a7118e232c5d588c093ff251437189fe9c7f22d4497894911f6317c69349ff925207144ff8434950709743148db10c361b0c2ed837906ea003c0d582f9008e01da21ec6290da2358c12e833306f20dd421e8a8309f636c439289e69507097419983790c521b44511813f12f62a0a21ec62904ba0ccc1bc8d630216045c21e8375013e2e7411983571c7e1ccc20a83d49c7f11a44f34ac7866a2b1a71ec6af0e3538ee0ce8782997712b43578cbb0a6d38e637d847a9c6f0bc417a821294a708c45294e35971e1c024e3c3c9138d195636c86550e0538ce35985e89c630c6c1898bd300ee38be087837a9c5b2e5c53d4ddf8a8a377a715c21f0cce0d2c714c6b10e0511465dd87ff08a107060e08d829c4f043c0a44e258296067c0a34e2385b216dc2d8808903361d52710c2db05ae183a70fc3030ef1387612e83749c37086c111887d0e9602e41a64e1984361d3a70bc1e103a601da637c08101061aaa03fc08300fe16d2446c88d0e1104ae39d8d63062a066411983bd06aa0d74221833702821034130826e825304a40958c6f0699385617e82769c2707ec1a54de589721424270465f87ce197c29e8de49c231b6432b87028cbf1c1438486db0cbd383e0e584389c1b1ce43654e0b8a121b42704c8390b25381e6b186989c0b09c413b802d0099380e32c8aee9c0315244e8485390a62bba53ac9ab131a152453a8b949bff0d5c19c897a9bfb1ce46b1455b91162bba28cc3210dae04045bd88870fae1f6405f89ab113e2bbc3828bbd0e3a1464245862f0ab537ee5de89dd16a52b46185865f8cbe2b426fcc1ad023537361a68dcd0e0937de2cc84fd0a061af4260811b03561cb26fac1cb1be715242d84a338e3e28cc2d84df18972142468f8a071b2206b42708def8a4e168a4f4c71d13d20da26f6c89d109e17a26f5c0b7018a1d2a6f4c541144d2e7e1e480f1173e287a501cc470d12280a6f3c0e509cd37962a68dbe999f0f246674de38ba6175c1304de183ba03940a24ddf8db61c126eec65f0e11376e3828703091614f4406444187b606c42204dd9886210e469683e5039a289a6ebc6250da1375639d89a89ba706b40914dd18b12160c5134dcf8d0633ea6e6c0b10a7213826e5c35306963726061887c9b8f) (q (ReplayFast.packedGroup 6 0x356a502c3070cc228127a1c73914693d0628d8ad09e7f07ec4ce4f3d8ab21c223ddc1fd0f753cee3308702880310041d0478d8f1a312a79cc64d055d3c4e78983529e6f038c5614d338d5e32122fcc6f10e2509160758511141e34cc2fc8231048a3cd625e800e9e67039c1ae4f3195ae1c02797c10b06f13c6605f83529e030ed41ab4e17839a1d626c9c2351e013606119835c9ab70ca478c4cf581e233d268bc3c118e729a468b8ac28883161c55b84410b6127ee01f8b4b0261266619083e906c51a760de8b9289eb0ed41aa43f9960e26b4577429983963662106c999132907de4a181f7041908b61fc8c42841b24a439f84f483ef250c0fb822d0e2e10ac37883bb068227ec3898575041a177414c864b0d3a0e7a12bc5d704ad1a7617c869c93f710ac4fd820d0cd60b0c6ad49fb85860eec37889fb0aea1c4c3388c729ab727ec639c93f10f6250262dc30710cd21ee34488f50a52219c4704529860e2382106c2c307761bc41a0847b02c215941d28713041a0a54294867c845b250c3788341058621ec62d89690bae08b431585ff0ce219ac23d89df1b25316e37883bb068200343998f211e521c3c38885651ab611ea43dc5e10856250c1dd86f113f607dc1a08c5b11d623fc733896d043e1ccc790870f0cfa0a64605887b07b6244c639899298b717844a183bb0de227ec1a0800d18b6385c6c0890311de2b761908ebf043e2b7262dc25518b5385e2f083bb0de20d0400689171b031ccc7908f290e1e1c4433e85651ab7177431e86c70e52131427986ce98b727ec1a0837507b6105448188ef060e3afc6c0885690cf197443349fb87662952433cebf0c46316a294c22d0c563a3227ac3ad1ab6299c70b4257845a27ea0fbc8670bb6095c314861b0c320d0400689430de20eec36886c71ac63c8c27a8733144607dc2944f2d9c1611a2787ceaf082201da702c50b08d12eae3a28d6290cf176c12b86290c3618641a08cdd0da23c8c43384f50d8e1be479782ed00e63812433c5db04ae2eaa349c549142914a62ed83410d7a1c4c294857508f60a64433864b0d260e7c0ad84269c7310c44d68a7a9783065c0964b899e1e282a520ca4113212c963e78981132e224459249d9818e1524380889711221f4c40e8b88865b276409642c3876e0b0c5e083b705220b0c19683411e5a056c1ce83a514c238e424e81849e5f1be437b869a978f268c4fb8d1d15732f1c38f42ed85da1a6a196c3b705220b0c11482ce8587002c55c83b700c60b0c1964bbf84ae2efa3a6c29100162ae41db874d065a0e74031815b1e5b304c5e04f2b859a0b1c32682150bd53ca63788a1c8e9b0b0c7948a6105d63cac0d3874c9e570a440058ab9076e0614433857108f538de1908b7a85870a440058ab9076e0d04031805b08f6299c55f85dd10ce1be40d3883d084e38dc17c82c30c953ca6148800b15720edc1a0822917822fd4031847b0bba219c71b81a700ed271e11789c69e4f311c47f4f25817e06f43e54f238a1a11a2790c7330dd63c7e387849d0e213c7639c88ee925f24dc39c892e9e37245c39c890e9e330fc41b14f1792fa26ac569834c9e2b0cd41ab4a2588ee2892789c0c910f92ae61db81610df621fc55c4f11816e3102787c68918b53c362b68b690e213c2e25684cc8a0b11ac2824f0987b62ef2783c21d10f9396e4c08e5a9a93352423d4f0582c20612781c2f504dd3c0602f82d09dff1c7c172871a9c6b26344d58e349dfb26345c448678df2219a77dc28f058d3be637d81610741302e3208c0a9def0e8c3c581089deb25a41f489109de715343844dc992fa26ac1a9834b1b923ac2778c551038a161c5194eef9d5e0dd410982f108491eae0718e76839f1eac0e74cb38d0e32ca776c22f1dd708fc0074ee987b60f7439686f712352efe1a085db04522efa4edce9909c1046e25c89db1b2206b474a800902353b0e0b08186910b05844424c0f96d21584386481b8182206a541c4b1181d19e622b86788d0318a4541409d816e0272233c5490dae1c1444589f719f62094257858709d622544238ab705ca2b940cb85b10b5e021c3aa88050d12119a33dc67b08ee1a026dfc30b1b7d303e3578c0e8cf300d433c45258dce14926d9c6c11d85364e0058d929a8f002c6d94d23801a351a0ccc73b0331223e1db8d22865b0d04447409d865a027260ac3171829338e19c8ce2956b01c455a4e398df238e2773c3b70312060c02f815d001d3b96218843907be07343aa4cbf896212cc3ab880708e6119465f4ee3877e2a9a35ccb7b0fbe1ae240dc55710352c4e0248b131dc309e417482609dbf039c11c83589dbb38940914edb85260e9276cc3b3154d3b5e1ee88868f2f1e5c6a04ed58cde1c3a6a0c1011a813b4e2a887088ecf1d9c3324ed1860e2e4a767c9b90e113906038804b024605226d6c6611b591a8e3518e408a5f39f400741af835e14bc2d1440188020e94104829a9a6f097469b4ecd8ce60b42765c3ff06760dd260ac235182934462c385851a2134de3138d3694bb19844b3485d90ba227c627404d8d8a0dbc282402d94ba0964189804d005a09c2764c65d1d7e295c5664ec7853e0b2a6c5c5d30c2e2d1423b863d1b150136039804d14b930165e98c0500ed104619d825908220dd2762c0ef001d3b0e26f84e10072027c0074ec186ea) (ReplayFast.packedGroup 6 0x14fc5134a61822611ac5274923811216d23d5c58519550e465c387f2812302444a242d18452304c1374091927a3e6c04889bd1252161c28882d1173a1eac1158233047208ec4a6800f07223f9408588d3165a27cc0e2854b12360f6c72647ab8a222e7411d8939066610921c8c3331e6e1eac7f2891b11c6252c4a78e4718cd0b4606b80e7027b04e4538800e8123024409c8a71125214442868fdf027902464948091072104f617588f481233e6c4a080910a2226f449c8587027a043c08580f9095e2b94413882510522634420889f18ce246c19d841100ee01e41688b3b15f2119c007894318da004402c83bb1002062429c8d8d1946114c26544259b1a24fa168c0f90b0e2b94414889f1cc102464948f9b01220b441c8c8f50a221434175cfe112710b4619f837706f2096400485111ffe400403b814308260564132826b015e1b0425689cb1282246c28682d1064623d2168c6e31276319c44e87810b9224fa048ca710a2214347cd82eb001e012404888ff129a255c6c588d281230bac538814305a20e441bd837704b21b0c18f800f12361b8c288850d155a024449185c9137a319c44e8781095e24e2048ca350c5609e4048874515160c721c8c1a11f521092168c14305d629c47cd833b06ee297c530808b001e14442868aad007a09e4315845d124611d423b8499098a177c363839105a221ea556c5110a1a08f411a887b124723f47ee894a85d729c4288850d1f362ab448d86e307c60bac47f894d12ae003c19184af1fc6161c63380111246229444e85470a761f9c3c08387070a18e4102809b130d0bae53882eb1913012400742eb94e22ab448d8fff0a1a050c0d88fd703a20c7c35f8a99084a3fdc1b682eb0c421b24315826f127e003c2e4821507c61b8c11a80332012161c6338a33114a227429c87e7109e0e1c0a6818719120f4a804c87b12a9401e12c826e955b3ffc5568c17082601da802c97311cd40067ff90008f631d2c3d8824ea00700840694ffd809203847fe500183a201da699c82513ee34cc2764fff8096076c0a14ffd82863ece0e88fb295332a641bd4ff786760db4212827785d609da38cc6ad0e32183a491c923001e012437183e3028606c45194b2d86660ed41ab835502722cb41038ff68efb155c3be4fb18de23ec25c3c97d131a2e1a7fdc1d102fd2f9e0ae8be700ed3fe62b281829fef0ed45618ff581ae3fce073800e9e9b152c7a64a1d879e2872668c7e113920e1c1c585cb07be33441454ff18772326a7e9c5871afd3c4e789834a89ab15842b784d51fa611ea7f7c05f001d3fb616a84309fd715d403081889fd306e42d84fe78de21c3a7f2c46712853bc636b8ef09fc7161c62989e315c90bb630d861d0bb20bb27cdc25d1e4618a47cd4fe19276362c4644fdd92aa23446c5c5871fb918963128d8a9faf04f47eb4fdf81aa038400749dd996a27746334fdd895e3f323bec0cd0dae1df435b8b8a9fb7116401e4fd9831200f42ba845c9faf076c52f4fd586b208e474a4fd38dda35ca06fc0df1fa303cc0074fcf82ba02ba7e6c0cd0d413f2e33b82d09f9300e43004fc785ca1faa57fcd0706f1116e22d8afe9f8b097471847cd8de61f327e1c25d1c6209da5cbcb970e053f06024814a9f7f09741bd4fbd809605227ddc1e703ae01da7dcc4e3005e3a527dbc01f1a253ed62ce84be951708dc5454111828a052c088804b00ed2ee61f28bb89f67076c03b4fb187721c3a69fcc3d11cd1a5e3758d3e8c3f1a5c30f4de78ae6379a7d7c6f51619306660c86a89f5b2f345ed4fab8a1a36866d086ce9f5301cc0f94fa791062c327d2c0e1008a052a16ac1b905a93e8e2d08730980f0124603814714c200dc1374fa18226293c7cfc6d11f3b18a42354f9b8c361874361837505f22d0a7ccc6eb0e6a1ca230fc4690c3d3a2612e8e891a0d3e5e37988829ed7131c4c78f6a9f2b1bd458686009f27060c0c3819f011607d27c8c3bb07413e3e2b0847a8a0f141c5868d788ceb15ac33a4f8d8ade19d63388a7e8c0b115433a86049ef715c47bd4aaf86762aba592cb2506953e2e37b833b0d8d3cc62a48f30943b2da450e4f89929215b44654f878aca11ea497c92f1f0b1d0c39d896296bf3e145af896e9f0b1ccc39c89608a6f02941d040ab8dd619c46a1847b015614da7c1c3071c1d322664485ea9f03159c5424f7f81623dfa08dc4b9023614027bfc5391bc937e66fc84fc9efb0d0c00749d5912227524cdc99b06952ee618184308a5b1bdc1a08bb882cf05fc0c4852d02cd3dee077845709cd2fa65f4847a9ef32fdc23d4f778b021c82794c3bb1e51342e26f803909c12a1626f84e1150a342a7bac3070eb62e9a7b9c5490cb23cc67988b949ee318a470544bf897e2212523c09b02aa291c0844f6f92c2142c4ac4c7b98f610e27b6c5b1090216d27b5c94f1d3223527b4c3e3086538563b287fb06f20dd407c83db026210dc01f8e149ecf0cec1bc4f6587d21eba7b1c629141d35ae2c38d6a9ec31cf45c04f5f909e3afa7aec73f14693d6e2ef86c69eb31cfc1d7870e9eaf144c6ab4f37879a3cda7aac7b318d93d4e10d8dc69ea307346c141c3894a070a7a7c0bf13213d3625780cd09993d2e0ee889a9e6708e47994f4993562f8a7a3c50d1b3d1ebe0808d50844b1b7467e4007800e1ebc1124f45848e)))) (q (q (ReplayFast.packedGroup 6 0x9ac44840238a922f8c44a88470f0e224440e83e90dae222c4fb871d112e1fec4d18b070ea20b6c06887790d6e340c5ca8023099501b67fd812500da04344a1426b90a220746b684ca80db15241f4832108ce09245f1888b112e22544d189f70ff61f4c4238d1d13321d446968991019e01b20d7ca43001d0446161800e821b24e4494810d1ff604440d78d8707d2071468288f50da2367c1da83cb0c42246c371894111c224fc183865d140506be1f481c51a0a143447a86a10b0e24ea088c10d1ff604441fb8125035e21ec7f041119ff604341358d8701220fdc6cf86d102220eec1dc88d311a22b7445f4111864213a41f48125022109ae092850d1e4609ac1fbc8f505f70f34464426b87d206bc48d83bb0772233430588be835f0fa41908784821b15fc7fd83e9021a071468288f4821b3fec04883f711ea3fec1f48125064204347f088411ff602440d78469183624ea0d7c8e105862794281410d9ff60c841f48091024a13a4368810d0223108448d86e310521f243f889b51ed210c405881b105fa052c0a2826b01f204443d687d70fb21f8c44f83850e3a09ec17d410d9ff623243688f9d07d206bc07c87ad13461fc4086897311c1043608682c30a07003c11a8fca835f1bc428085030d8a2b9c0d78f9087ef23d41f4812506420fdc420c91b0f0b21047d08c67020622943fd87d30fce26d4067878490831b8c1f4832110521f243f88841136a26547b48d2d0862033c05e81cd05aa1f943f187d9113a3474036899887ef3c8c4de8c1b07ee232260dc3e90c173e84082810320120fa42c389a3104a27dc4cc8fd30e42091c341860b167336c44a04a118fe225ca1fbc3e91f4203e447082c313ca3f7c0078e6107ed17562ea866b0bfd03461b180d106c920a6371832107d2268c3f089f71a3a0e1c63e871f0136148461a478b895a1abc55c47878b163fa23c2c6e31ed23fb44ca4249817a3632036c06d020e092460d4751839a10dc04485b68aff29545218f33001d117650889f881a3034426686af1e1e1c743c582e30745034604a81070f0e1e2c3c283a301a20b8c011857e87ef08d4024805f007a1174414406d8eae1d443a5878b020e01b4034818d07ee1b7c625445da00211741878b38a0131f243f88991132610c40678217060a0bfc4ce4971877625c2801c68910cd0436260810d0da23e742804fcb879e367c02480e100be38940a5803d03b601dc1878fcb08b93fee04889089df70c3c77d4ff991860f345548e929fef21f410b834a9fc7233c6638aa91dd73bac1ae4def9bca11ac68f8501035a37ba55cc9a313ee2ae43d64fd983f6040c801484991161c123a6c74d076e1b1435e84bb097a003c1cf8f7b10913f3e1e7849b00cd05961cf81650749126624c867c978f0fa45e345db8bb60d044f84fa9838a15444d941f38d1207ca604c7d7113a1eb4332871d01f2091c3418c089f4335ac3d646a18a96071451986af0d413e1e6dd8d770e393cde390871f0dc236ea787c4af0966041a620c0bd188105960d38164841308240074c8b81ce322a4f2c6f1077603541a1815d1a420e94149828f13ca05fc0c180631f0d3b6e1a1815d1db611ea777c6251281398637883bb193615942ba805f04862cbc23d4e1781c60cd473b4d8d89662eca6bac4631ae934160668c5b948210ca5fdc6e312350d6e11f835a8107020c2db46a18dc61a8448d80b1149d2bfe0668990837306e470b49b393662f8a530c33504820d522bfc57f0e39297e01a8460949f0cd478040e9868603a24f2c1a1084d25c60b08ff892470cd44f8487b8776246a430c085124520a602f8fd885a30fa41f1890481d313047e740d99d2a00ec2714091928a024406c80e91b3e361c2358a4f127e24f449d894105a224e2074c333105203a41754829809203ac1ac822b04760e3e79a8e9485d703ac1ac8edf12e10b461998d8c83e7269c4fb860f0d5a321209bc2551676175c777838f042503a606b810b028d036649480911b0e24f447a80911b3e0364024804b05d6283c135826d15fe042c087813700ee3a5420886c10d8a3bbc00740d9905202446cf82eb14c224fc06c80f90216043c49d80e91282218443d800f048e0b42074cd9f127e0364087893b01f203a40a581f31282218443d8247182903660a38a7101b203a400742eb812220a47d082ea9053024441480490096279402580491b3e283c0728fa91d2a09ac136810b0d821b140078f0f1ddd27960488a6113ca03e408780770822246c7fd893a93cb29c47ef81451a0a297a414c0911cc229846cf8829135203947d48e25029603e43a281db174201dc256825908222fec48d858713ca319a414c09114c23f8c08780f91cc2367c804807703b6052c7fb858701623f7c79b825516760b44416882907b623843e9889f127e087c62d500984b2104448d8bfb1ff7161c63388a310563cda5fdc95720120b441878bfb001d3fde08789571fbe095416890089fc7051c5388fde9fbb161c6424fa981ca051c0a28fff0092341c52f4c5b95be0d425e1c68918b5117e5e1845f0bf92e860728ba09e6f2b9449c4e61821603540a3499b8d621ab44cd4e4d877223625a8c689134e27dc7218b5115f1391e21987f10fe627dc4be8adf0695293e0898a4e9957065c27645358a6a1312596c3b111d92ab60ad8ffa9517) (q (ReplayFast.packedGroup 6 0x311c341858b11721a044568991010a264a15ec1011f41058e49c8023069e22d415e81628abb12c42598154857b15741dc83cf123e0f8c15e455d91ce0c1c2ae891b0776233c62f82bd1e4a3dd421c83db07d20fb41f58215042e087c10e831f064e1fd4487895d133a1e4c3158079082227ec73c455d992a0f8c4c08b62895b121428d855c82c7008c1a788b502c60f6c1f483e3121e246c19d86f107420e7c0a6827b095a2d544678c5f018e179c3c88b4c8bcf031c3d2897d170e05ac5d38b1f0a72150c2aa801d0d621ad419283270e261d3c32685e6895b0f6c1f4890f07c6246c378833b074205341f583ed018e239c18384ad119e317c7928f750872085c10e83270fe626743d2805102d512b6473830707c6246c37883db07d2243c19d83a102c2239c1cf80c7095a1fcc21c81c718da1c2c3e889b710521bc41cf8c0b0c9217e436385391e151c2e5d38f07163d12b6063897d170e2c7c29c821f0e2631ac4ae416380460d3c45a80c7057a058c48f8c951a4e1b8c19187c90fa226040e381b70fc227dc4db87f5070e313c648871f12e614844af875911ce3e1c6be883f12ba163c2268a4a857b233c62f8d050866243c3f887f313ee25f45d386b1188e10f44af416382d21bc437e84ad11ce1f9c0b18169018e1bf44be898d170e2e9c58f86b7064a0c9c10a8b41090a0af401285170e9e20cc2ae44ad818e0c1c4b987f10fe627dc4be898d174e1adc56f8cb3146d058e3f987d710b61e4444e88cf0de21f9c256890f1a3a03ec07e877703621c2c2b281610ed6058c389477786421bc40638d7b086e0c2c38585170aca058465d8f871936121454b8aed10461f4c537470b8de20b0c38544ad919e1bc43f382c3018e0cec41e805b095a06c43b5870a857b1bc4161847b1db63fbc597416380be0af40b1476b8aca3c12256c437025a0bf407c8379048e09744af86891c86257411b8ecc869f21040e58c7512362bdc1a783b907760fb41f483db018e12b43f987911ea23e0c5ab8c6d117e1e243c244ad818e25f45c38ba70a960c7c46188bf1f061fd43c984ac869f2bdc1f683e907b621040e58c751236031c1a787770fe61e447a88b5718da03e43c4876b0f0b362c2a587868eef1bc4063897d131a2e1c5d38b1f190214e42a3831f0d621ad435b8713073e2d04326827b004a21f42f3c77710190d3e57b83eb07da0fa41ed8841039631d448d86f1018e34841a787f30f223d447c18b57026603e42f382c3001e00443b4434f9082072c063897d131a2e1c1a78ba7163e151c7c1821f0fea1e4c3c281328ed7305c46145e7982e236a256cb4b16ad0d3e42081cb18ea246c57b83db0de2348401183e9018e179c03c84a5095a0b0c3f3800f0022017c1a78215165e25dc23d81611f22061436281f5034622121a7c98d190225f4378876b069e14e42a3831f0d621ad443e8713073e2034326827b0eef1a1c3bb44ad931a1bc406388db06760e7c25685390e26302c414c2ef06e912b60e584cd0b6e12b442586c70eca19245ab82ef18ed179e0e58c7512360f6c3788d21018e263464083eb07da23841618b1316aa003c0088e611dea086c4c683eb07da31b43bc87b90bce0a243a788290a8e3c425aac6f10fce0cec7c881611ef12c4e4c68c8112fa1bc43b5834f0a72151c18f86b10d6a1c4c6dd839f0c9a09ec3bb8a2695ef210455bc1cb018e10cc6af87f10fe61fd435886b706420c9419389f712fa26343c98ab70e3e2d0458f8b570b16009457b4afd889a134a573c547094616da549c629184127966dd8f8713ca3cda53ec68918861c844f2c3030b4e34a24ccc58b1b7521ee2a5816d0f4a1fcc5aa4841804622ba414cd77144e36ec2e587768fcf15d433b87128ed725f477e474b8e961dac02147878212092619382488f0b1adc1928327168200645dd87ff08a51c2e76d847b001e19bc1498be08d831b842c2871e8d430f243508a431dd91a860718e4a8ccb270c3338ece810b00843d680950109008e01189448c1718a457e4085886210cc332808505ae3cfa14ac00b052915860da806c8a071a244d389f71b1d094e3718c871892229418583030ff61f4c3f38433069a062c12943f7867229f2011c02312790bae1838c48852b18ac5894253819a073a048ce5b1385008e4948023135202443a242138e8a28c2048c0230122144447a80eb03a21b144d48d9f09c20364385835c83a303ac17584bd01930d6411d8fd48123008c0488511021a24241f4832103a223240e28cb50ece1fc43f987f9134627dc4be88471a3a24ec2c38ab702061b7c3708e47132207ec0648f6d130d074628880e51742379c2b98213097a3094091807103a238940c1818100923f3a109c51101ca2e8454981450d821b1425e804903624004507800f0866094c13682130fe209ec14a87e115c2246a086cf9f0972347c5038d9f035a168c23a85611a1a35e2036c7790eaa386c7894023804624ac048890b07d204344a7806d11ee0fdc4a38beb113a26ac2bf8ef111960f244718a7b129610863a28a3480db008c495809112160fa4086894f024a0c847d4806d128e2fac45287d30fbe26441a583631fb23472036c10d07ed008e0868023126a119c1fb892c80470434092842100da008c4a1442181222454233890d07ef14345d7402387d23ea4233802281a3) (ReplayFast.packedGroup 6 0x317c487891b067203dc1838c490866257c3f8862913463d146db47ab84ee042438b842b098e021447d8023116a2a9c3b5427782121c5c21584c7010a23ec1ed83e307d2247c487833504ed00ae38b842b098e021408488fb11ce08cc01188b514aa346c5348aa71fc60b443b5802b12c11e360e3877889870f2c1e4876b12c10abe0ae8f931d6602bc03186bd09863b6a13bca6913e62b0c414837482131c5c21584c7010a042447a4163839603042a589b0821310ac38b8023021209dc48d88af02c61e3410a8943055e29a47fc81cb0f690abe0848277123610ac38b8023115e0abc4a142a991aa3a3c1ae8a55195a235213bc2a902121e3410a842b0e2e008c19a84f506aa22ec1d9827711a90aa6084878d0e2e10ac01182a889eb0cd427a42a987d20f8c1ed891b066a08541ac835501620ed41d883b3117624544768c5f11aa27cc2a580f916ae1e443c987a50fea05bc154843888431c5c21584208f470fa448a478d8e2e10ac26381a70212250a34ec33507662d9c1aa427584662e32084c7170856008c45782750a921b5c0e5878d0b6e0424044869c821337d42c3854903960fb41f486d70e0a225c4488765103a3c44636876d0f120424021cb5702620314021479f9236346c470478d8a923d24421469d8e0a26b470742758e2e10ac0118275115d0e2616b82db13d10cc64f18ade81a3034438042758dae26ba0d3c023108222e40d38331071200ac18381bd08661fc44fb87e11346109c4878275076a1a723a8c101134109d60de84330fe61efc3f889f70fc2268c13a869d923e1b8c1948d5b07de2b8434e8c8719220e1c38f828102a609442c7880b0f6d09d63788335149e0d544bd823b014225741d2865d04f60ab2015c1bd084e243c0b488e70796346c5b582331bfe247c18f83390dc603dc01589d70fe2268c4fb8363188e091c4af862904e9109e0b489b3087a239c4af8307189210bc48d87f3076a213c534823b1cea19744ae438987b60fa41f18833121d0cc60d388b90f0e233a171c0c5016e049c1b283690d620cac38e82e313390bae6588b8e834f22e442081a7076a246c157c2af02c7152c06083e302c50abe1e68ca7076a246c1f186e3039610cc3f887f913461f844fb884718fa1c743d582af11860ca456a8d5b01f62b841c382e304020a140aa879f0f421e8c3a783a31896031404142af876a246c65383cd087a0bac46942778a9603040b1c1cb02c5069e42081cb11721d440d383db07d20f8c48d8e6f029a09dc060887a84ef0cd4378839f1cde293c0508ae91d21069e0e581a70182152c0b1ccb50106058a0d3c1cb034e246c37184330fe21fcc3fa87f90fc227dc4c68793108e31f462987ab04ee0d7c56180b1025a291c1c383890d6e0cc414284cd0f1a042213bc1cb0f6a39aa0d3ca4f016229f41af83350de2072c18384370fe61fd43fb87bf0f26217c099803f13ca2c4c03d8539146e1c4c3268af5055e188413d83a5034e109c17a827693cb072c05887f50f2604b407e87f9108e2b9c3d587f113ee1bc40b185390e2619344f24a7d949e02c419a86f103960c1c21b87f30fea1efc3c98133025a03e453e8b13094a01ec29c87130c9a34a4157868904f60e940508a5518ae339c12e8f6694fb072c05887f50f2604b407c87f9108e2b9c3f889f7066a1bc40b185390e26193452a8e6b14fa0de412e8c5682c71fe442381cb02c51d4645c875107b60fa41f1891b0de20cd4737839f149e02845748d1b11b52ba65348ab1806e08223a8c84111721d442a58b2e8ea3072c5588af701062ba4576875081071fd43fc8793108e020c0994b13861612945b0843695632ac448d81cb1626275c597cdff119239f46304b138ff2211c0b18af7816237fa576ccff02652ade4c68b8e95630cd4378835714aa346c1aa8037001e02840518e6f074a396449141638b6e1eac3f887f313ee26345c78ca902c529be0098d88946f1bc419a839f0e2609ec79c49b1887226c40b648dd8e221bc446e49b386662daa3b0c0c1060e2d5c3b08e0e933318ac3398bec9173021447a4777846e1dda00ac0150ed112fe2b284be8f0f0f343c38dfe9067246c19989f306ea0ed478083551053027c1038795806e003a3c3c3cd14aa32ba3c2c2e10c1d1dde31586731b29175631585d4810b0214494462f8de22ac2245c79d0ef1058e38e89990e3d02160428163004622c44a4894f09160fa448583e312360cec1ed8745146a0dd44a58d63048e19645da894c89171b5c5a98dfb0fe21fcc2c289f712fa26ac38e8aef17c618bc245880d1b96085432686d7188e19644a68c5112951dae4678c5f0bcf155c4d9434f848e00fc139408582c6008c1a7891b0dc60f8c0428c75192a2adc0e381b70f9226044b089f7112229dc6488cc50a823e1a1a7c163069e0f6c1f485e70e8a2584487833b146a358c4ae837512be19641238bb48c9325f478b834d0a8232da2fcc6d7018e2c7c3e58981038e22445f18cc51b7a37a22f3c163069e0f6c1f485e70e8a380448a833b146a358c4b3837706ea25ac07c82470d122d6472188310f29179e3a28023116a22ec4568549067628d46b188b706ea22e41238cd8869f058c0118085156e1d144b086d7146a358c4ae8da912bd021645a88bb0dae119c2a488b317c6222c44b89a313ee1fec3e9871d0e3e))) (q (q (ReplayFast.packedGroup 6 0x1584464478d92462332392c02b03221c9439e877d9ac62502392c1910efa00ac39e8b8100561c9449d84af0b92181c39e878d11e21a2431183e90fb61ac43718b7b1236268c50887d88fb70fa439e8f270d722284194885f1236130c3ecce4d13411e362e4890907d21a2431187d90d621b8c5bd891b0fb6346c3c6463f8c7e177a3ecc3e90d721c7418f88a116d61e3642f84c311c11c96015873d0d9a188447a89b30f1a2384183865d1712280c10a86e30e491e3619983db07c60dd448d826709e91df601581910dfa163c457475192123d9449d460b87d21f644c845f98646353464a4369934627dc1b4871d048e1a0c6d842518cce09440db8d98851317e436b8289188e226464a44c9899226421c4c3db07d60fb41ba824715c6218c3fd87d30c1506461c48191127d1a364c889810fea22443db4289818e1b5c3448c47114a22743fd89ab1e2e10c41448432832306444a145039346140c6ba8364879b091c57142a7836e1e320c8c3cd02b2196436b812500561c5c577888b112e27dc3fd87d30efa1c745de84330d1a06443a88d63054e23d45d489088efb049438b83e907d60fb43a88d63054e24223a8c8ff0c172c7c5d38223043621f46e388b51b050f361e689428ac303342948823114a311c35886af0dbe1b841a689810fea10c4219830b060606d4513844d0aaa1342294c7fb0fa610c4219830b060615821e6c1590cb200ac2d2871715de25046b18d870a2622ac153877d115a0fa440541598d12196436b8aef10a639ec445830b0606269c4fb8ae30e3a07ec1f4815887130f3401587170ea2246c1f1838912ce179c468852912ca0a946c389111c0a2ca430588e91d56148a294c3e30bce10ac6438c49114a227473287fb135621043db89108713246c1f186e30056169438b82a90a5225ac31482a51b0e24547028f6f065212bc1c48b7a8a53246c1f186e30bce2dd4445889713ee1fec38e84310d0614a41198941119218a475c83c91d1e14ba154c91b0dc61a246438623114a227445087fb1356217c4eb84c316ea23b446a823307920aa23a8c42b1a360cd43a8896711d239940d2866107f2225c48887fb086210e41ed81bd167623447558e768ea327a468d85a50e2e291c76c88ed12d6235418382a51b0e06f406089150ea23dba523cd1b0e2e19644a082a511c2242418383f893d3346c523475187d21d421e6c02b13d2246c1e6802b115e22de28983ef9b0e25021e6cc87113a26ac1f78967116e069453c83cc87df321c44e89ab0dc6294c4a18a7907dd294e5ba88ba93d3346c4f48d871282291e4a1893f11c20c1c73d4a3792d60fe448949e98a2622ba4f3c3b911c1279648d89231191278e61e88e0936315ac59e49a191b20dfc3788fb111ba3c7c33788b8924715b431748b98abe11ea3eccab90f910e2635c87d90b8e227c5eb861684a304041f486d71c7229ec1c4830511161d544d187b316f60da419582508f5706f406087ab139922d60db8cbc90f70e141008250908323441e48a69158608fc1178e70907f375c702862490171b5c445889713ee1fec38e8bbd086210cc34681910616073a144ccc50a820c0c0db82888bf31a2436b83e307d60fb42fc830b18da202c41f828995a20c2c3bc87b9060e36fc3fe888b112e173c3bd87d305120c945d3480b818e15044058c008bf317e441fc55313a117e606385f9038e205e21c87f3002e19222fcc3ed07d617e434486d718da1d6440b880b1b8219446de889310be129e25386a89017031c2a08705112e22443e9881d174e2b3c012c02510f91ede36b8cc507d22c1c5dc84330e0a36f418581b71bd11ed676d86f908f50906469824107920d745298c568f57298c0964649935636f432445e7837a179a3b5c9ad1399094e19183e304a505667aa824e815f04540ac80ae8e4b13d448d471f9c661342350cee11b69163e2898d571285148e1e48dfe8a3b012c0a544c3860e30ca213c5131b3d0fbe49f88c914f61a8447043cd91a21a8447442ed8aa61ff2171cd63054f09743148d870a1638146d882ed0e4a3a2451142a58c52361c70289e684ef150438240a3924613d452780a30f29069e03a829a826f148c259815682130ed4596402b821200ac38b842b098e021447d813712c20ed448f86e3004622d41e68c5f119e069c261827711ce1edc3f887f313461f844fb87a50e3e0a94213890e854b0304371832907de0e1c5bd8ae102a6163c14282a7106e05bc2aa87fc826f04241528137121d0a9608487170856131c04288fb0056008c45a84c30ed60ecc48f81690dae0ca415287f10fe6268c3f089ab15aa0fbc1c387050e0603ec28d855319dd0a9608487170856131c04288fb0056008c45a84c30ed60ecc48f83290dae09dc47384310866327417f83050eb220fc15287d7113a2dec5de82e30b1e14742a08b8a854b1b5c3f189ab15c20a94381413782121c5c21584c7010a23ec01188b50056130c3b5816904ee239c19987ab0fe626ac53d895d047604dc72747ab8e2e10ac2638085021223ec0158023116a130c13b900489870f6c1f183e9123e243c19a83b5076625844678c5f0dae155c0608705112e1d945a642778762130c1f1891e8057042438b842b098e021447d8023005609dc3d58961034e08543da47b798be10ca3dac8b5154e29a41ae84f506aa) (ReplayFast.packedGroup 6 0xfb638b8d4b0109094625c85090de20cec4f885d308d60fb42b382508be31cf428789850d9619c433585f113be11ea29ac6f10e2e0b4429a85b90a1212e428c810c8c170c1c10f8f248b731c5c21589d71ec2021229ac2d10de20fa41ed8125005623d449f890912720cec1be843d06ee25040528bc30a691656378833b06ee029429ac9e707410b4637e853505a1146639e8f8086fb1f9c19d86f10ae60eec3c58713073e029460582ef06f9141e29e84218cd2195c23943f98df2220a109c54109622e2a00ac015042610821f6c4b9067611ac6f78a071a3e316404f85270df6342c36382e38bae003a128c4b90b2a220c2834213834a143c6cf8014834b00ac49c4015802a250a0acc1bd017e316a07ac2e309c100562138251068e0694092871708561b5c00a85090972182c0ac89111b0e1b441098a3112ca11ac3108a071a3e1a2408b85810b72281438d8de51a1623a445280b101ea003c3e982c3136a246a0acc1a5002a14240ac4015802a24fa1f5c4bd1d2900561288427002a0fac49d8909127a0fa41fc43eb8b4a24ec48483e90a31005612886d7084e234c49d893d0396161c1fc8a0d07b60f8c1f683eb0a9a246c19d8e1d06ee250407c85c9002a26ac6e48eb10caa088c10d887d1a121e0200ac1cb0fe61e444218e0f026204b4430801491d738744af48d3834a143c0accd8702b22502128c94304a224fa1b4cd0b1cb90b8e68580dd001d09460d2842705c60944092829993ba3dc4235425185c60694213846902b2094421584270e2e19643a28d6312260a644af42518dae094447c88f111fe0fa4080836911162dd2128c50f1b0e255c489865904a2366447581bd04662e7c46942e3834a109c171846911ea05644f4894085c71c5c21581590426049438b82e30972142423588ff140e347c19981170b02032432c80f315de003c4458b3b13ee3c224f4c42b0666358c7418e1d087a09740d58b711b620ecc6d749dd8a12046a38fc33316e10fe62c38dfa834b109c092871708560694042802b0b4a253c4a58159129a18a438f890b07d214644a3850b13ba26444c980b50186086c3a7865907f2366418188b493bb1b5c3e4897d13ee3354604471f8e2e10ac1718084855308cc66742a58cce38b20d2c427005623dc4a7894b0dae1964152890b07d206944718d1b12360aa45ba83f91b32222c181871e854b00ac4a7871708560a944ee48498de23fc22f9c03b001d109e38b842b115e21246cf84268b1f137c2f986c6884f109c45787170856163c0114983930625ca213c93f02b2109c45789e59ec62502213c8af00561c5c215802313ca109c4a549e58e2e10ac0118da3005610ac38b80231eae253c4eec1591299275e01588f69093144c011460b8dae12e43058bc70a722122305c6d709723794058860a938f037476247b5855e15c43d1c5630f690b4616887a2906713d44fa8a4e8e3308ec3158e8506b23a3c4f541f393ee269c123825d11fe3c9c38c81f28f2b0ddc1aa835714aa045c3ca471f916a268c3f087b30e3d14d61ed83e310650b461ed82d1041339bc19a86f1076a13d4527839f006e028410440ad815a14d24d0cfc9139503a608b80e890f73e6c6c342a5854a2eaa38fc3290dc621ec6ad465b889a196c38f48b787760ee445f48ab895e32fa14ac23d052920fe329883e8a331ebc28c40ab8cd602aa451c6231711020e0e48082821b1424086489980f629ba431c3b717cd21061618ee6907f1b94753480b8c463b223f3c3bb16a91f6e1f189dc815f0cfc05747d9879e1f9a3dbc3b114c11ed61db87b48f171bc47c847518c4e2f7a392c1e717e119d639a86748d1b0f0452a4625877a36022ffc6f11eb117e619b89c68bcf126c52f4561809609ba281c3b51c9902f605e8327864e0d32277c11900ed0bae5548a22851306f4060812c84a7326464b8a268483311c2e48dec834b0c1c59381a483231abc175402b832200ac6a582890e2e00ac0c884ef024a094c4b582e3122a0fa412080c70c56169426389910f5e189423487c90fa226047b7878b136e1fd45a0897308962f7c476428989de090406382530322140c346862b1226174c75e8aef112e1f4c5d38b1f0d6e0854144450389de0494129802b0e2e140a120c02b0322094c27784c70e2e17e42b083e9085620fc4b588ff0bce09044758e670cc228da2fcc1250c561c5c1718dab12d623fc4ab8b770dae08ec2578eb48ac320fc48942898bfe1804326844b15de2b5c5a04253805606446a584ef04a600ac2d28289128513be01585f90321094e0c8802b1a960644315802b1b5600ac0c885610bf2094c39289091286040425786d7188e229444e88a30ff626ac4158433177233145f18dbd183a13bc0e385410b191c962b083e9121117e621388ae8ac318ac2f086d1084e250c47a88af142e142c36b8d23173a24ec2578e7311923a3c656425392b2243436b83e9188e229444e87fb13561eda0c8c93f0e4a0644015871704a615842fc8a4919e517e601588b70ea222ba2b0c73d1692140e17189408713213c595425380560644392838904a6031c2b0850b19e61884484868907d20c844c887c913ee3ddc281456180560e243a882538e7a169448483e904a615844f243898b9200ac39e8b49170224ec45784af0712246c37185f8871300ac19d89230712)) (q (ReplayFast.packedGroup 6 0xc408a432b8a1637da143ce8b098901a60aa828719a500c601886bf07b601a4263812516760dd41bb80f90a5e19c42f8861506560d62338c6bf06ee03e459d811712f62e742f886148cd3198434946158162331c53a879116ad14be1ed806900621afc1bb837518523a2c09284c58e721b345e782670b36318c5ce406980d2129e48d83dd1211120e13b84719b7a16541adca271b7e332a018c03102290cae13385150da104560158944806301a448d83dd07b60d6c4f980f912360cac08a803101521b7411985f1173a233c72888cc806327cc19984c70856049408b897b14d22e741e480f703e200c4005c00b1d1613bc18b88770952125423b8ec6822b0ccc1ba89f306561bf4215848301520f54561882914d102a64f983331c3a2cec23880a9022a3a3c363823b0bbe11e43218fa289130ccc1ba89f30e5a1cac36682f7035a18542d084790d31120e4f986fd098e10ac092811709060f54639448393e6045c238cb3b001e32b4236c23917390df64f9872d09f21b3a1adc3db07be0f7419586dd121e072c2a48705112e1fec21c830711b6123c46182330792338c749432b824a175439c872d0b36242419989f30d9a318c1ba82671739094e076835a834b03e4557409d8aa61eaa034c069037a02740d242118dee3be4690872b073e131458c82110d8d0276034842d0396071c0db81bd00560274129405585ba0152176c3b31a422cec29742538cc20dfc3f582dd040609dc708859500ab1ff43a488150ede00743df887100d5007615882ad003a0152101c2dd05ca198444b88930f8a217c15882ad0d52007424180550ee22054035409d80d210b40e381b707b60f9404e820304ee38442ca8a2684070f940e581c7036e00ac4458825183a0e8c41c859108da11c408084af07ca072c0e3888b112e22444d188250eca207460e87e704a60a9c36d8541018a37ac681820313a5027601581bd05da072c0e381b7116a027415342ed8dee3b6446b409d8cc20cd41be83a1073e053413d809d05da09dc70885950ff90bb619580030cc2222c44b889113461f1440e82b1055a36240fd855309120d9c09384d2813b027413b8e1105da1c2204ec88b112e02743e2874f05620074156406b80d60b94253406980d2155c060878b0ce101a63bb83db00561e2c21c87f10fe620943df89ab04ee384433486610d261c0c36a87db0fce01a41d988d7119e230c4f9873901f21cb42c08ae480d30cd41bf83db073e09ec15882ad08e6007403447e780560f9c60e85910ffa20da3edc02b08721fcc3df833507b60df41cf827b05620ab400e837f0fb611cc034c7750fda01a402a47db88721fcc3df83db06fa1fd43c983e507ce1f6a1bec37f07660df446b85d5119d1f6e19a839f04f60ac41568899042a262409946698aa619a450a406980d601a41fe47ab8cd21c22101c20306cd17b611085ec8f170c1c3bbc3db034a1ddc3f9878b05b210e23bbc557018200ac4c68a7517ba1dda3c5c48f03491dde2ab87a5135605b44e6814d0daa2b1c477871391ce239478e8aba891f155c060848f0ce310e43f9898d13562e3c4e6448f8aae0304247889711221d943d4881d026605bc269808100261224689448f8aae03044e68709171e208c3b287a9026605bc0408013091e344a2f8c7ab0d5e206a2edca75108637ca2eac739157506960d28d1b14aa33a473e88be8b7326ac13b87050e122bac36c84870ea516562a98ddc84ef1b6c13b4025804a2c7a26ac555090a04dc0b6443780de1dbc1d187a11a26015c2a1816b0136055a197c32f05022b821f1c6f907c5104e1c483ed819e08741a943899fee1d3a1bec91d07662332198c21f13050bae5c589d3065e37aa086c1010b0e043215ec33305d5094640880bf17fd0906311824083e7069446083b711b106961d983b1117d04366b58b7b066235ba00ac0150e2e06940f98f61021907ce1f681a504a2005421381f306fa0e2448d82bd0c5611a469b86d1086e104c470899909b21ddc1e788c90fb624f221bc95312ae34645a94389857a18ac2348d370da20e24470893b082725cc3f889f7127a2be44a0438993321364424437d83e618ac0d280150e7a35520f9c3ed034a094400a84270b2a07cc48d82bd0dc611a449e8b530fe227dc6438c670e3a255c341825d1b6107ce23481f3057a1bc419d825d087a358c6c38e1d09aa36c41dd87ef0e2507ce0f982bd921223d449d82bd127907ce49f86f1024a104419d8b770b7218842ea88c90ae60df479483bb0e26104c364864d0c7e01dc07a89df097a003c51180ef1ef601640c484e708f606c4225866f11c20c1c21b87f10fe60e240f945d5867624fc49d893d128232d45a887f08b730cec49f893b127a25040e58af9114a228470a8831079916560d28d4f00290fb60d280150e2e353c08683ec8abf0ed4527853589b61c421f6c015034a353c12884271066246c49d893d18ce072c45287fb07da26cc6c288e087db337c48443e98de20ed419a84f5149e1c4478f870f12f6157c050847b07c719041d242d19bae11aa128c015084e049438b83db07c60fa448d85350c560b441f685b919e612e41288df108d6174c2ed8b0b1efa27c21f6c909085623d41f686f1024a0cec1be8b3b08220ddc2f88c5f0b2a232407c80a5054202fc09683a70f220a6c4be8dc30ba9) (ReplayFast.packedGroup 6 0x26e399806b9e421c3c5f9847a80ab015448d406983ea059a02ac03107b60154034820912b101a603483350062010c1ed806b076a1e52035c03107b625840e5806b02120ecc7c188d50fea03043c9812d01f227ca035c335073e27cc5618a69022e2ac202ac3350062010c1ed806b076a1ccc02a4083874620e464081330b2616d43b48019099e1abc35986a280d701a40188043122a25841f283e7039601ac08483b31f060c1c46a87f50ff203042a581630f26211c5ab80830b62026c290848b02ad01ae0188961066a0f6c1d0814d1db2346c46a88ed060e058a034c03100860f6c034833512b21cd41da8f1f0e1e1c441cf8641117101a6018804307b6175202ec54b02d901561cf872b1e3e1c443238be880871bac37b8924806300ac0188043120614bc01580430062240c7008963018e249c03586d50df21bec23d847d00ba0d7c034895b095e1e2c3bb8203171639cc10982d305ca0b7429c88d703aa194440680550fb623bc5ba870305860edc03189690c9a06141cd815d1a722db2035c02b00860f6c0188903124e38044b180c7024a01ac27484af0f1603a448b833b0eee274410185390a82154c2ab82d311ae075402a88ef107a21040388c6306ed015616c805481d300c401580431206031c257878b1c020f941908ba902022ecc3e487d10a8220945998c1d025a16440e38a0880d7010c015895b00d300ac0218031120638044b1850b00ba1ddc4e88553124e0cec1af80c707b6367c59d8e1d06ee0dd44b4896d022e091c31185c9001e0044324885b0f22183c30a8fc680bb00ac02180311206245c1f283e70edd010e23880430dee017470080c7123e26d41ef83e10eb5017601880430dee1bcc37a86d508e201ac1af88fb11e611ec0e5854907be0f8423e8a0d0e0a222c44b8891112a1f843fd8765103a211c78885b70872017404484af1042160c1d187791ba22e0c6f587a100d101760e5843901123bdc0968131018a1da2021c043095e0174063878b01d21b741ef8c9513021fd4448869281d311c4035805d008612bc063878b1c0213a41af83db123e080c4e882d30aae233c19d812501d22cec5578731014a06b444083a10b420edc23c829a81d30cec0928b3b155e03e4052881b11020e8446783b71631017602184af08e200c447d81cb0a92017436e83df07c2208438280b7018a224444a881d108e132c2db847f153a1d543bc88010e9e114c2e682ea80bb00c423888fb008613a403583db11e615240e5833b024a0ddc07c80a50be20e840f983070cc22852021c0430a5e11c4021891b1c02254c4e885390aae233c088805d1f6a11ea02ec471008638044e88557119e154c3bb806b12360cec4a980c706be0f6c01580e90e62167c24788e7107a0b0c1db8d21001e004432487910c2a1fac16c87ab036201746098d93092a21da247c4711c021ddc035835f07b600ac18387ab036e1fac17288eb10ce0ddc4ae84f91b3d044623880431c0227442ab88cf0aa615043bb806b12360f6c015862d17f2203423987fd0e261c2c3ba83070cc21f3c3d587c3054e0b7400e40e988e238044e88557119e01ac48d833b07b611dc08888e7107a01cc074411188e238043bb806b06be0f6c01583070f5606dc3f582d301d31a6430388ea808700c423888fb0a92072c035835f01d21b741ef83e10e0a225c44888950ff61d9440e88471c1e3d447888e231dee1db402140e9923600c423888f911f615240e5806b07b600ac074858103361cc424784390fe626ac2dc82771c1103a62a481cb1bea176c4258843016203043fd89ab1182383c7c1870901d20bf446c81f30c9a364c088461180261da2238c61108e21bdc48d852f87be0f8429744718c2201ac1af83db102613a439c872b08e20b4c1ef891b1bfa049434c8647110202945574471818e12bc3c5820393a215043bb847080ab19841018dbd00a91e2e0cd878a88e300ac3f5847113023252409c3db0baa24ea3f7c6470c8622040568f8a8fcf01cc7458ea115311e9e78b87f288e31fd444884708ce322446df4615831e2f02247c03107b60b64183848f06760c1c46c81f31c3a1e9c5fb869880d700c403583df07c20f74478852f992a260444880c714ee09dc2a98dbd1b7e3304513406b806201ac29783e707ca1dbc308c03111e917463ac880717521f4459987c9134e0c84063812d06c203ec30886b30ba22a5c4ce461188ca1842297c8f11c02243a035c91b0dee185436d86d90d5e1ac42d2803107b600ac29788f11e36031c5d385d50e5a1f443e78981121a16044db885f11222f742ca878b0dfe19c43a48dbf102601aa297c6db0db200c41ed83e507ce14bc5d4898111221654338435b8db61b641ad46718db61b643bb8a268a5f175439c88f90e5a04042c08ae50a5e20b42ca8dbf0ff61ff433846159236185448447db818e225c44887d3103a2e9c0128a4a8ca336f4328888b112e1dec3e986b5174d1eae4e88553018e205a3c5c18f032e31723bbc9d10aa6031c0e3830b102d185601883db07ca0f9c39c86148edf2ea43adc98109071fd444884828d2736f406389d10426154c1ad46158dee2aec39685810a5e36f42ca82770e06185460e882d0ff61ff45688671854e10e230ac8f9144e2b445d481c70eb50cb6080832c8a5f225c3e9888b104a30745d488f88063))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac084872c84eb04bc47a82538e722e040008433086227440db85410aa624ec1818dbf0fb622d203dc12f1212000412988f51aa22ea407e89811772120a035c07b00d5094e3f9897d175223d2097c12f1285084e37b841505d904be09788c8842310541ba40838dba020a097c12f042213a4092801900020f240f188e08423000455383b312361b744d781a51992078e1838661086226b474b41a5985224ea097c12f154e0ecc48d80010dba26bc0158909010712bc080832906ca33ac35c87d70fc626341c28083070d0656183866108621fc43f989a31356055e7148b7a825f000455383b30792246c36e89af025e30a44868b2911c904be6648b29121d03a66d687f281370ccc0f140838a42065431c82050b2220dc6f58ca480f700040e589af08661ac45c8406b800200ac0e58549135e10cc35886db0fe21fcc3fc89a30b72211c1b288391bea03f42c9401994d22b0c00c82bc80ab0c8c5d940199552081c65640018056251400084af09d200ac1ed809b16d21ccc39685810d2e015406384c7024a0064018891b192a0c8c3e48bb3104a14e45728a7f01f218f405b8c03042100c6399872d0d2e2abc10480a5035a0ee4440811d001a2c6200cc02b0062015404d8b69000209d4484400180560f6c04d8b690e661cb434b8055024a03a4035891b07be0f8403d81bd039610b40008953119a166c2b6821314fd00060e581c7037a32543e787c30fa226dc59987c90fc20d7c34b802b16d21ccc3968abd0b3a167c62f8157054e0f3c3ce8713050e0c8c063800108f618f4129870d025e14e41248bb309a62a0c00c82811339000623e81a50aea04bc53f8ef70c9a00046c482b280f70154035891b192a1f4459983e107be03a41af83db0136020c03d893a825b15ac33b8a7e80f700ac5b48697157a1ccc396859d02ae167c48d8c950f9e1f0c3e8876316660d7c063812d0266094c23d82d30e260f3c33b88cf0e1a14e4124816f00f63bda169c733068e10ac1508287060e06941e842538c7a1a5438680770a7201e41248ef6834b05a423e857511322b2c53f406b80560f6c02a80c701362da4035873304121cb42c081a504a622dc2a58b870517210c2d84253834a026c1ed802b16d21ccc10483bb00d61cb42c08055018e0c1c7ba87cb0d6e087c7e68a3511a1069601583db01362da439984c701d2094c10483b90e260f6c04d802b16d21ccc1048055050e2c7c3e88b330776233c0d28288850f087c51a895c84a71ccc3968697024a2af4084c59b0fde0842074c055013600ac1ed8b6901d2246c1ef83dd192a24343e88abd1666094c0e5808281d3015404d802b07b62da4399872d0d2e031c0358287121a2af42ce890f02120eec1dc88c311b6152c5c387f31f0501ae39981bd03960a2c62f895301d20eec035428b957a1e32143c055175226043fa84390fa2211c01583db01362da4399872d0b020a1c4fc85b10a721c4418388b6850f0a1c02a8ba913021fd421c80c706422e9404083e707ca0f6c04d86970d0600ac5b487330e5a254c2e8859d12be1f3423d8f751e420ee4389428780aa2ea44c087f50872031c1908ba501021f44599812d136e1d8c1f383e506fe0f6c04d873300562da42158abd1846248c46687790f3a13547ba8e63086e0ee460689b1002222240074083818e04cc0968615050e32541918c710f921f447ba8081136e1de43ac8ef70106193c3dc800509660a2c31c89c8850f00ac3f583fd1ea201043f487f310fa354a13acba90f9220944d183210b522d7c618408383961f4442389b716661f24063802b0105094e48f83dd121d058e25285b68223058c38840b78a2a34ea02ac055016e044447a41578e66055a109c63d042337f43f3869884131cac388852b0211075632382f30d3104460158b6909d20f6c09281f30e6600ac5b483db0e5a1cac25383351cde0ed41cf85331e3e191c23d41099e3e044205bc0311202015427483db021227cc07c81d50daa1bd4379804308f60f7c23e8209039602dc46a80c10512152c3c887930f4a26343fa816f09a63e0c7a88fb6816f072c1f083df07b627cc07c8333006212bc0b4827511da3e0c18387f30fea1fec5d687bf0f2622645ab80b1016e03145ce821505560a141c08281130e14ec2c1875c841300c41ed84e906660dd40928961040727cc199828683ab049401883db13e6029407c833300560dd40ea81cb040624941ef820900620f6c015812503aa1694054420380620f6c34e8ac711aa1d8447641d586660dd44f9896116be0752084c02b006224541f2810102122d7c0e582030413235406082890a961e443c987a5131a1fd4422816f09a63e0c7a8854f1f6d080e01883dd1db22492084c03107ba249419a8043020213a41ed84c70e5a160460e882d0eca0a2446a83b30422094c447405580aa0f741ed802b024a026c5b4810911f207cc48641f58e6a3c320f9c3330e6627cc244837503ab0bdc26241098136015447a83db07ba04220b3c4b10999058e55e8f1f0a5615e2084c02b16d204240158b69157a243c0e587330d2e1cb463c85810b3a16c442587fb1f06236c1e581579e420446387863d08f50426399837c813700c44a140558062010c02a88f9013623ca074c59d097d026e1ed803112022af447d87330e5a16042ce809b0776140c460845d1f05) (q (ReplayFast.packedGroup 6 0xaf417b88e311da3b64219891b0fe61b744d58b7505da23a217bc943057a072c21987f313563b6448d82f38dba3cea176c0f10e310bae4f58358857b0f7476c891a850f072c70787f312fa26ac4c989911c22085c10e80b50e9e1d5c6ed86db0842261c2a68a1483eb0f9c1f283050cbe26e415e41878972138407a8d910a5a11aa088c18703621c5c0008111123607d448589151e3634c446d890f0ad2143c6aa8661060e171431084a116f907d614381f512c10a1e000828703e6238a158ce3716062dd2143c001165207cc4a741118e2e000476c8111129e23b448a896116be0a1c480411180023b640d887170222242c78d88db121e23c42b4850f1aaa198418385c50c4218ac250891116fa087c4cd411191c23b6437b837f022223ec15882d312e6049c52042b1838e06dc1f2842d0ef21ee415e87cf13021f0c3fa88911c221984384870306b6123415882b303fa0a3215ec993042e0b92088c1b10e72044415e85691aaa307c3158195034b069447c42bd800223dc15e8c29128d0af60808e37110e1f5c4d180b5018625f415e41118e72071c0db800107b60f9421685d50e561a0c175850f1aaa1e64310862b0cc20bb447f896506420442176c62b11ea219c49f42eb91ee251c3bc832102021ee47a1894b0cce087c4e187c90f9e26044d187c311220d9c1568e1104020a32172c993043a371a169c9a512e50af63f8838908620bfc45a42878a1e35543cc862b050e25aa144c2a307090a1e56e896684a7087c67e41a5866225520c3c1870e2e246c0d281f312c2243c0facb2911cd07ce39c8a20834b00042158a39121625247348b811726251a0c3c71700023b640c3890b1e36236c48788f1060e355421c86290c561fcc4898f5f1221061e37b8717022a061c4b088fb11ce19841908307142a10e429c87f10fe61fdc4d1897d1356217c4c989911b7a1c0c10b821d016202d436d8de50e9e261c4a9886b0902065408086ab0d520f941b386090d1d061e09287391aaa143c310862b1f3a046c470830708721fc43fb89a310be23d40c386830e560f6c1988e3712a9061e18384c314ba1a9a08ac0011271044610f8b2482130cb44c840ff934a10ca05bc2231c3101ee18b8bf480d7061c0458182808f04045154031808e08d401e400180020452015cb5312c100963f887f3134626ac1b286b116e900060008031004a131c09280b702110006035802502d210f4012802b01fe152c06081bd000210cc3f98b8711e900ae0008025037a0304018807b00d600ac0888733128504461998169098e1b3c51a894316d23a942ce84f909e629c46a1863f0bbe1c3423b857881ff00c449e406b81fe01ac6b140ff81fe0094000890902b223d203cc58100f103fe0188025018206f400084c700d601ec4a18ea50b0224f42a58079942610ca035c0310e6624f4484806b128501563d38432806337f40d284af09d201e408887390056009406081bd0002049451a81f312862da4018891b128224fc47a85c900aa325419185430aaa1f243e8898113922ccc3fa86e5051210bc3fe80ff0616387a0f9c079004a03042ab88f50722094a03cc7391ac601e20c8c8e10cee278a03cc111005630a40128125034a06444a18b6903e600c45e6891b00f212bc19980c1037a00046a589b31282238449f8307085e2cc43f887f30fea091c4d3898d0f26390c242852505121a1434580ff144d064601280c1037a000403d41118e72358c09281110e7211ac195893b03ea2422088c7391ac6049408882870e7200946a5893b121200ac5b481911236028e1da8eb7014618fc38742878e7211ac19541f580021ebc47a419180020ca40808a2c82230094084c0c1037a00044a1807b8aae10cc03d8ab70fe501ee3b58432804b0094399807b018e00ac0128b690002131c092828703ea06444678c5f16a604243f987f50ff21054018897d0f26211c3968111017a2c7c0998581116e087410b807f0e9506460fa828700f600ac0128b690dfa0004153891b192a26043fa8b530322239c1e787d90e1e1c442b28d3e8323000464a89810fea2d4c3e889b70f921f84063830703210a9e1dd8209882a08220fac1f5119100c620a803083eb169403d80c70056009437e800103ea248c1e7891b192a0c8c3e487d10fc226dc61482bd095e2f7424282a6857b01ec64a89810fea1f444db87c90fc2169406380250dfa000421588e51cc6064621781b7038e0c8c0c88385070e09f41d187a1106a15742568bb2854f06444e48385070e18e428d8ca083231b943738190850f01ec0128001050e230c5d487af130223343fa8b531852233a143c2bd0a720a1c0638001170e1fcc15342bd850e0004317812f174e26043fa82a796a624f2143c02b16d20004215856d124629fc062893b0f5e2422140c67518d109d62a38afc818b2af42cc80c503423e6417c841e825f0c841918904818b2af42cc80c482130004693891a80f701ec47a40c58b86262c24a84aa80f723243c38025928604bc03d80c5018e00943f9897d131a26ac58f8ba70b2a1adc6928648804b00042198431036e0c0c24188b5130220745d386b7004a2d02062c00111f6072c2a489af08661b6436d87f3135629d45758709018a121c3a487ff0cb2114a03dc12f00f623d439c84c7024a09d43f9897d192a246c37b84150baa) (ReplayFast.packedGroup 6 0x80e0de80a911e907de101890912360f7419481f70faa23920fbc30703ee24ea07dc07f037a00042158125121639a44a381f701f602a447b40fb8e6634ec1f4851480ff04940d38114802f048439980190002049446588bf118603ec18381cb034e233408081f7040623047c18bad01fe005c3fc83e507ce3ba4423858100fe1da2101c7330dd6157c69d41f79726246a0fac0bf06421e5a0d3c509152a18ac7ce89dc834b0c846b2413182023592090c019024223240988942832b127433f40439122010a098c55101d22382090c15f022903ee46581f3119d02a608083211acd01e64a4850912a5009635d8f948033009400c87870dd61ccc153891b146a23843998d63000201e40f980a91f0623d43f9884f127e3afc4a040a992ba23ec035895e80f3252c47b894d00d7087c1068ebe80332384012801900d6198432e896680d71934215862b0156095c0358e8500f21aec37a86f313c101e6215813080d70004090894e8033009400c806b01521afc36a80791f061fcc4d58703128501e60f9896112ba0c1c381889711221fec3e98851086201e41ed88fb11d603c473a83588153065407d8025003206540e581f3066603c45b88e9d0192142405483db08661fcc4d58e971285065600c815f83e624f2035c42b024a18ac0558e851c162ddc4e3800f026212f419f80af0dee1bd43798e8b00ee0a7423d857100d503ee47a80fb128504c64e3800f097a0cfc05788831d1601dc14d8e9900d712f42728b0d02be22041e9806a803300044a78025024200044a5842b024a39a400c894903ea2c8c47b86dd0426246a00cc94b1bfa25343118019043e266c67e4019985223dc199801903c60f6c10183748243000438b842b146a28e405580fb11ed02ae315833304763a2c5ce8e8d04aa32ba03cc21f0cce38ac6e588970ff61f1421c8431055a0b7445a404790fa01e2012c001004a1bac3998787008e238c46d88d90ae63ca4386891b0c9a0f7409088e9015623940808e371dae1f5c4d180b1109e1fc40988b5311cd04c66aa8b2108962caa090c00111c61ccc3158a951aaa142447388e5018b072c0ca404792120094399878702d203142b98f291236011c09083dd0ae61ccc37580ab0262072c76881a482631bac3998573015604c471b87d712fa00ac49f413192a625542878add0f32255a090c78711e902ae28484b91509011e37587330e1a3e34335847b0242069c0e587331f1a1bac386866b08f612ec19483dd0c562a54284893b020238dc5c980470fae1f7417e80b112fa1f8c599882b162204c42fa85fb007e277c139820f068a02ac2c084ed0d5e0a244c941a78c56145c1ee8733152a35542848953060e040471b8b930fae06dc0e3897d0fc60ca41ee8ed71326030c05a8217133a108c13e838282431ccc3158307152a355428488fb185e23e2062c001004a1e1c47b80c5022204844a541118e6628d2062c00111ee1ccc375816908563e244a4870d0c5e031448d894707ba39a471b8b930fae06c44be802b129619d414085971846170c4c584aa8057087c4c940258222009446d802b034e23c20fac6671f060c1c3f98b2312fa1ac44e141a7922a236c07dc1cb1f06198418387f3142a2c8c00b897d0a9a14f435886d9101a01e61a680b5071100ae48a8ed90cc20c1c6988b22804b04440e58001057a009447188ed11b20c84015843301fe1fcc07c810112fa26ac4728509097203ec27f8dcd0dfe01e2015c02511da044415e88d9005623a432c81570fe625f44d58991132619545ba8709018602d40c3c21b0db615344c3415787ce0f947a88043112e1f4c4c8899301863d4a07dc97d135626447bf870880570f7448d802511da044415e88d90642000447181cb024a17843158e85005623940808157112e010c3f887f3134625f41b389911326030c05a81fb0e8d010e7078f510cbd00ae37b85090972061c2b8856308f621fc441402582220af42d280251202010c07d8967043e264c4c087f5005503ee4808001129e072c07d8959032b040407f40fb8c56240428484b90d960b4c3b380f9048e140427f872313de11aa021c001129e04941ed83dd1236010c07d89670243087c4c989810fea3e0a07dc62b1d0a03ec0fb800f097a03741a1815d147a0fe41d381a70241055e19087fb0fa61d943ef8439132604c41b382fd042a0d3a07dc62b1d0a05a428484b9030e3dac0fb8f7d110500960e581f508661fc43f989a312fa26ac1728195004a03ec1908e371386255207dc8fd11f2199c0ab40258fe626ac70887f113461fe4423897d0a1212e401283210f5a264c6e680f901f6085c10e86db09fe261c2c08f6c804b142425c87f31356384442788fd0cce1c2438185390a9a14f401286ad1af203d423980fb089607e42f68756832b072c21987f31356065428484b905da246c36e87030e0a193429c825701e906560ca8307050d06560ca88f885db072c21987f313561fc44d181250a1212e40c3853915a60d9407c807909fd0b960e584330fe2268c3f9897d000223dc3d68993050e03f410b830505fe0b920fac3dd12360bb417b81f502020f7448d86f707b63e0c07487f10fe61fdc3308307104a26ac42f87030d5e13b42c085a7183107d60fa88f885ef049428481870a7203a60748f8285db000447b81f583ea0a1a15ec1cb0002))) (q (q (ReplayFast.packedGroup 6 0x5c45740438666060459a837706f22f341318265012500fe0f48fbb004500f6023821d1b95004e00587330e2e005c2158125022a287402d8013087a07cc0f88c5f007a246c19188c9017e00fc29c834d174a31c43e8808106061d8c0b781b30c2100fe39986eb0e2229fc33b82bf05820b142548ba5007e09bc0498259179a319434b403d8dd60ee41044013802e002c02d81150e2e1ccc50e8125034e010c48d812f00d2317c03d801314fe303c29c856f08f618b401e8055017e0d3463887d106060c2c3b188470366153c54540138016005c08a87170e66287402d8125034e010c034807b18be04bc48d864d0ce619dc337847b0a2e00f402a80bf03ea24441a68c71174a1f444c0830306161d8c42387f50a9e2d4c64e83db144e1a5c37285cb0d0618ec1c08769002605aa02acc5f00aa230a01ec90d007a2332034c7330dd6143c09689850ce619bc094851880b7045447a804d8e661bac11983cb1a7614d41ae40438e661bac1dc8fb11e421c443378f8e807b0f740ac402586760b0c1db8bf901ea15c45f4400b822a01a4018803d0016250c48d815f0086042400b82a1123604945bb815f008602d406181cb02d2009409083df07c224ec0e586dd03fe2dd449f4043839631c44da807f1302153429e87f5112232746df402584ae08dc31586051d0a367c064829d1a8a135c19f80af08f6009459b82590d8e158c03b84e5062e016c2fa82ca801701a401e81150062250c5188e0b1f3a347c3938b3b0b02142450381170972246c0f98017054210ac09286dd0016317c0218a0d0a72342c007404398be082c467400b9462382c7ce8d1f0e4e2cec2848a070972367c0f980f50a7201fc05880d909c63a542f3802f009a05ec005836f182a09bc18784ee807b045401881f3002e10ac09286f7067610542088aaf1c3a00f414080a503e2317c44083a105260adc15d8699178a16040d680770b4211d4254809313f61e4c422893d0b6223242a88942807b105459d833b1c3a2abc0f985090972367c7c58db30bbe2fe4512403180d2005c150828b0062246c097804312120f7403c86dd050e00f40db81c70396030c05a812712a61eb410187d713460e144be89ab0fe20d2c6de8bb90f7501e64b080c512b1010e034803112360a2c08a801705421ce42878e0d0c5624241ee803d008602fc46a88cd11a21b7415840438ad200f40588a1f09ce12f425d85e7008606c4143895900ab0404109404383022dbc2e0403d87ba3b5c08080fd03ee2562018c28b00d200c40218909022a143c01e850f068e000446780a900f1010e034803106fe0a2c08a871703e6317c021807b00aa02fc06180b511aa233446888c30cb20c8408080ff02ae1fcc4be89ab069636f45ba81870e1101ee46780bf00f5010e31586cb01d200f446180bf008500f662f803d021302fc4644055807a230c48a8911121a154432c81bd00aa28542c4820c80f7317c487810912a5010e62f862b0d9603a4484803d8642010c098895880631bdc08a80170856049416183b7007a143c4e382a7001e08d402f8efb00f600c423d8293058e0c5c55f886c80630edc11a805f1df6115c2b8803110ca062455a8076854f0edc1a187b4834b143c49e407b8ac63b0a01ec943022a005c16181a503e624f44e381cb071e08d47bd803d09761d3423d8abf052601ea01ec05f076e138c27089db005e14e4149803d059e0bf46dc403d876e017c01e867905260b1a0d2c42b024a08dc31586051d0a38341534129897611ea021c1cb064206944c88ba51302010c09442a7876e0b0c4e3800f06861e8c157420b824202fc105429d8cda2f2a12bc6dd0c5602c406e89b5019226044ea82568517049408c811481d3317c5af890f01d2233a064ce85001d01a608a8017024a01a40648b7711ea037c14440c98a1212e45188e0b1f3a347c3938b3b019223d208dcf9d1a3d01a608a801700d2246c08d81f305160aa462f890907ba0ca421987f113462dec49d428b91e223ec47c820f87ba0ca40e587d48237049408cc5091c16367c7ce811a80d3005c68d88f4809b017c1458c29041e01a42cf8119150e0dec12e846b00990a2e19f8c10851308cc5ce428787ba0482140c6f70676105455783b70a6d089e4d58bb084270f7407f420f80e60c5c6a3420d86060c2c3f5420b936a0f8403f8c71130215642a2867083ff0c8c44588970fc21fec3e9843906960c2c3bc8dc70f3a07fc0fe89c9071612d40aa420383ee030c19186dd0fca1f844c087f111162654218870306062b446e384b503fe20ba0fbc3230dba26d403f87c913021f843fa8891070e10c47a08702837b02fc2a88f170515048619186dd08661fc43f987e112fa26ac1c28387136a265453b870303fa18c404b851b0186089a074c0bf02b226441f389810fea224421c8ddf15a23cf46df408f811e2acc13840438fea010a00cc3dd176226b465a40178032005c46488e10e721ccc074893c81930ccc06f80c8802f06f408a80170032049421e8a3516ee04840fb88e1119223d4305893e83ef1bac36681f3146a1c5c19980df173a3a7413386c71d5e18fc1058c0f0c86168439440e981d2250a0deca31022903a62a880e881f70d4c3e789971ca501fe53b89b91369005e0908017037a01fc07d81f7121201fc101893a815306f428780a911f5) (ReplayFast.packedGroup 6 0xe6c25643958cce12fa130c6c90721082612e8eca837b0c543158237059209c41308286811b0f8c243408b875606f4378831500b62edc533808b011a0b1c137827916360e5413082090d8d13162a480c713b21ac45488b8e897f087c07f42e78d8a0ce417344ad895a12a225ecbd317b230120b5c3c102d50d9e06b810b06cd104e05e8412896b3aa465c8eca86e71084779419d86e601da0acc335088611145e88ab5033a1be41ce8b1514aa0562256cbd303da055a255c15102a6261a254c443088a07645e844a78cfa11e423043e187c234aa250c1d903da1f1c54f844282570ef404d812a892b0f2c50d4491877a322c00780d71b01123e0ec81ed00ed12366e7820a89131b744dd4487875606f422181ed14cd0f461e8846881670544059816c890b06943674483877e2aa2240c62b072111f61f486ce810b1cfc04240ed81c611f407680db001e0f2461d447d9152000446f40d984760fda017c0eb0a2200bc06c8b9c88eb0f44367447187e61c42051c0a30ef90a6e39d829a81271b8c049403f80e600fa235c5a50e8907be2d281ee88c716942be44618b4a15e222ec5a50aed115e2d28514887b16942d144378b4a1682217c5a50af510b62e1893c83db07b449e41d983b224f2211c5bf127907ae0f5893c883f16f449e44098b7624f2201c59b127910062cc893c87fb15ac49e41df83be24f21fcc56d12790fce2b3893c87d3144c49e43e38e8624f21e8c50b127907960f2893c87731cf449e43b58e7224f21cdc74112790e4672a8a2f07110e3e5e88446871714241f7438992520e0e00a8944870318546ae4165875605921a8cb9906a104ee7dd8259027629921bfc10b155d0df6075835886f30cfc79741e783ce147208fc3a9023d0dce025827886cf0ccc53287251f762f4c1b9814285a70ccc16942d18a1a0b447d54211867608421b2c1dd088d0d463af835086af290c075851106ae0d7436283370be6138a057cf47052a18ac0248b7908d20a1c057820a86c7052c0a181ad06b71434091405b8de20ebc02d83ff163a11141898e3a822f0cbc08b43539f7605220dac3e1036a10ca1a7c3af023d0d165e98446866310fc7178bd0865b2c247fe432b8d161e12193c129109a3afa012c74d00490ba622282e9033e1e0a0b2c1bd023e075c3e3400d801a0a44161816486330a8433d42f789721b1a176c58b192616c214dc6c9053501fe1da807e85cf37e4280403d8dae00f2172c6071899075630381d4802f005c4a040478c0e011a16fc6070a09028e30380a285bb21ec4a042d39d062502167ce1d12810b2e5498940858b2a244a042958c0e0a52160cfc512810afe7448940857b3efc4a042bb8ea2250215bcfc312810ad65df894085632d0c4a042af8d022502154cc2b12810a9e21e894085372d144a04293951a2502145cdd71281097e12f8940850f31444a04281960a250212dc25b128109de348894084bb09744a042638c4e2502130c6071381095e30386988463181c13042258c3a2502109c6191281083630d89408417185c4a042098c262502101c5d9128107fe2e9894083f7181c235412d94322502050c0a1025907de1d7811f088a07d618d8a6680431b8c01041f389b213740a541f1878a3b520f4cb011321078e2a48a76838f1d5451380b7190506f622484450632299a0ddc6f1075e1cfc38841b785420dfc1dc802311b9016e1d78e56807b00f402d41b3848a26a208dc11b1c1506be1ae83550d8626820b9c335149e13d4201817307c610020d3c1bb02dd061e5008eed18763f441ae4175847208ac0d7416b940229540afc00f047203cc1ae4159856a0b9c14d4157889211142048bd0828f0cf412a85611f5904d6085833f1ffe3eb2011c73f0e7a041c01141318e0a141c381412f816a0c9a04ece11013a09dc406412d8a662dba094c3230dc62722093c5511791048620589fc823f112422181e714cd045e371838715c2053c0a88c2c805f3a542718009005d041e3758ac4812b0d9c1b18197020d0086049802107e22b546ad8ae10e3a02540fd8c36822b027c08f4109826a027c68741058de6340207fcb2513361ad45cb40fd8dc6333207ac113155d021639e8733010903a62ab8701112a03044db84d2819302fc6a04085810a24da062c3b3118d030e2888d9e805f00bc02140af88b23aec13c40ab875e3f9a054c01512a2000445e40a58a2234ea049c3f3070a0b7c38e408188ea11e433e407f8de21c4203dc4ed09d604146224079934e27dc5718b73188e3214123846307b6160476040698e361c8416c8d7680b738446ed40558a223a52023c02f0d41010e76e8146802f096c30f400b81e2002c00b8e9d09c9005e19980f106b2002c00b82310bee17cc25e8046802f03c4199835900760d5c1d9800b0bce118423a8491002e010a023c4e51f2e3ebc363400b801603c474e400b8e3e05d42b885630ad20ccc078805b00d2002400680af08f628f43798055022e1b1c02386430e6211840054069866611ec37986c70bba11b4007405b8e3e0f2467a80aa801703c425e84e501e22b0c2b8856308f612f419980f1173a085402a8573082a0f6c67a8175147a042c48d800b126a24c4112893280170f2400588bb03c622a202ac6f31ae5005e0788cf506662b0c74583c91f66005a023c5a10a6211e47ad40179252)) (q (ReplayFast.packedGroup 6 0x19dc47042c9859223821eac2a107a90f4e33988e087630ec44704235846a2382117c22f11c108fe11f88e08487090c4704317862e2382119c23311c10f0e1e188e0876f0edc47043c9879223821dec3bd11c107d615083d882b30a841e9411f8752047c0fa8158887f0be412b443b87863d2a158c2b1041910be42e8ae2869f256c00a892d0e7e07da147c28f11c107de0fb834e858f0b1c4704425807e241a0a5c6df101d027e0a4809f0295108e51f80530bfe06ec11f8677057221a423041a987420e7c0ea8af103521cc21e5c3cb11c109b677283030ea906d60da826c882f2a0447042db8d560b6c35240c59236031478a425587c609521d5c3db07e2110c1d5891a86e7198467b42698cc23b3c4c9402f805e2382098ce1102621b6c1b98dd8848b24e42a48942846f08dc470415f8cb209a2017c23302be004c20b88af0a2209144f280eb173607ec74e8497005e118c2ce8d1e82bf057c494441781e2148a0bbca01001d057e1de8c3b02ee0f8c0af83bd187610bc2418c8d001d05de20b842502ee10bc21186ce82ef0ef461d848302ee3baa212c3bd030d105e1de8bee8827173c41f43fb8b1232aa1fac58713ee269c34485c915f234cc64283670656065c37184730fda0fea1efc6f7157e1cc2043ceff010e1de21ebc63d041506f63268661037a23821e6c5490e010f1636e83291a5d009620a802487230eac470430f8c9a19747d888e0849b2ee412687f0854b154415242e1882e0e7a152c1c51429094e612817e8113196436e842b0c4602245ba888b112627dc42f89450d121c7464883f5057908a61f184848113188c2e486590dba094c3448229054a39ec7228cf905c20fc41fa82190112093e187824e84a71b74129890286f73b8c4644379878a23821b8c5c9089a22aa1b7c981112225fa1b6c3f10451057e500815e80b71cfc02d43678b0a35c2197c6e3070e0cbc255436586122bca116c68908ca201c4028365159a1a9c04484a3045a1d621b2c6530cc634446b8880c862729241c841f7862607da1a9c5a70d490d161d48158867b14cc0d4c1a9086d09364d389a312ea09341f2897882c707340b141c18fa61fec29481c117720f9c036433192e2038443f432787361c52192c2770e610c3e3d98754860b11c438a86bd0dda126426f40218042265215ec6a7057a1a92174c2e908850afe35386a505b20af6044830c85270b3c1e68374825f04bc3d883251c2509b61ef806c84d31b5c34f8d3c84cb098c149425f87c628d212ac1a50d95014e0dd85ff093a129a028c05300a20ca408b422995420bca103c65d1416295c261415782a6053c513414599ae078a089c379001d00fe49d850d1276044c5388145001e01240a48157180e068412c825d00ee07ec6d0803e82af044c59f82bd0d8a07ec5ad414592762b6c12e84c103f614345ad413b8c46172432c86dd14e504a61f483b50d9d04861879006821f039c236410b80922f9206ac3231d4500de09d821504be035401b89391baa26a406189450e7e24fc429894281ab04ec1368145027e1b4201bc037022614345328352806f24ec01b893f146a3d7439d83e31286119c4a24037927612bc12a88f50276097c2e4803701aa003c103822916763b2c470840b128a0c9c48d40d584be1724257825511ea0cfc085812114ca2a6c0ab89451f76246c06a8149025223241f488191e9900de12f893b04aa23d409d8037046a055c470810f17a23afc132885514b229ac4db88c91e9a0fa2132c25511ea23844a1825f0b9204ec10a86231d7e214c4268945134e102c39d8365088612d41eb425586ce04ea0abca651f76050a0a2c13b04ca012c5e9837a827704ec0a28345029226f41a2813b028a052412a83e8828b055c12c814504d1055e0a2813b02ae0c145e8843b1c5d09a60878371162e01da12ac255028a09a412f89a9146a2514212893882770c4c09d4255828a09a47d6840b162d051639d833d0662091c12a8259028a097c215836d125e30fc7ef8d9f12de235c4b485510cb21c2444589a7057d0db61f1873f12861b5c19e8331048e095412c814504d23eec1b6836f0b0e097c64288a11b3e20c415f436f84be3f7c39d873f07c6367c466895b12b225542a88cd886db044c7de84bc828b3eec0f38b0902890cc6198826f068b012c5e9826917b50cf619e8bd3087e012c1a2433d867a043c09f8bd1068b1b2413c433d84d20dda15fc93f15c6251215bc527086d09a615b826904de09e409d836f06da111c364814884d338c41348cdd057d0b0601c8d06857f2f440eb82b7021e050c0588e271c6209a418a8333063e1b0c12f8d070072180415f890312d23a8c47742bf866638c4123831505fa097c15f88fd11b21a243118ae30cba216215fce3104d2091c18a833b04be1a2415f89210dc60b0444e850d07d233ec4aa42c193560cec5178344857f097c3448e4310b6213c75f88e0856f0cfc19e8c8884bf0b0416582c1056e012c13682bf04bd0d9e1b3897a856f292415b434592ce248417988e8860b09bc09d804b068902764d5841301390bfe18282ff0ea9106637b83b701aa348455f84170832076c4314103896e040c27644ad866a0ea45b240c5895a0ea406244ad918a2462189c3131f7501ee04384af00f5021e04385b086c3091c1b084f10449021e04385ae890f) (ReplayFast.packedGroup 6 0x196434486d7089608bc380888b112622544d389f710be211c0af82ed0c1a1c6c62383670d4a28a423285ab100a388a117c5390aa2139c0fec0e5119107e61e188c882670724637813283cb3ca446441b99a5a1d520c6c3b908f9061e1f483ee81430284216415586461b741b941518aae03341a8414b83ca23220a3c3e308f905061f1847482771b5c7ee41318bd617a4110821908a104b632682c881cf039c7e0412b8dca21d2092c3b5034a0f44777408d862a0232084c1ff051604b414d83d7050d041e36b837281230c8404840fd9ba235fc276818d188903de0f8898e81e7122c0aa40ed8eb21082075c215043e294447a40df837204c2057c3230dba15244e940a9807e2432018c54903c6224440e8c41112e1f4c3fd888b0fc21b7419183dd132607a42188433019e0b52008c4b301761332003c01100620ef426c8ff5000e22ba04dccfb01fa2432005ca0b1146213417e89f7193e110a003c00700620ef4005802f862a1122005c0a9015e17840a0800b0062037c1de801109b2026c211891b0dc6001c49c88c90a961b3409286cf08ae06c40798d170212003c484823f07e200bc51986c50b020b7c52440df8152050400380310d9a1884057800b12720ef400880b11286091436b86591e6238d451d8cdb0962210c438889d089a24241768a9d191e31fc0a582fd060902be49f8007146902a6018812b1289026e2418cac806324a4018809b1286004406b80e7082e003a04dc0310016001c49c8001015222ec24a83cb1e421bac083846d08f6149c295872905f2381a018c1410016001c49c8001002202c4018893f115e2d3c2678e7f003100c62a480010cb21c24448881d115e15245a78b8f0031001e0058031015e02a4494800701362422057c0310e7622bc00989288063001c00880e701ae27b4119802f125200544a289091f5a0c5c0a3800e8033208449d40078f3e00c4008800b028203ac49483830e66001c45888bb01da0062003c00b1272004406b80af001e004406b80eb12520e0c399894312f60d7c0fc84d9000e037c2eb893e800f0f740a081e30dba0ca444587e1070e0044058882101c60d1c4de88c907de054467e813b089e001a075c031077a136424888ae815f00c400880e7115d00c607980eb047e02bc018891a815f0cd41d88354806302bc000892900620504057801101621cec0c385490dba196407b8a3b1c6a2514258844d108622741f88a9d05da32447c341878002042a07bc6dd1ee500c61af80f301d602bc49f8001047e133c48d8031002200e411f82c50282049405886c30c02180c36481fb0c9a0f4c17389430dba3cc4257893a81e7002c19c80f701e60494495801309dd042e494873f128503de0008339125203ce119802e81d70494008800b01ee0f2426c8cae8023130449480af000208cc4578dff00222e741ac86c301bf24fc1e5800b009b18ac02640af801624e2026c0af13950046005893900220a2448440119bfe0ec41e580111285006600c88a6808f113c1b8401192520004457892912360f7436e83290282078c44587e1070a2b2444888510a9237fc1e488c9038a053c0a8815315b20bf418583030eaa1de4008823307ee0baa008c011021618843a781fd0bdd002e00583bd030d002e0058928806324a4017c3bd06a9002e00a8945009a002c06f83330061002e06f83370672003c11f80f30666002c0a0802f1a6a2194364804681bf050402680df005e12fc075851106fa273c27884e681bf26a425f400b81be002c15340df86ae1bf40a080df005e00c64d48031115d037e3cf822f01be1b141b48511097f004c45740df845e037c07584f281bf0d5c0a084bf01bd08be06f835702820cdc117837d097f137c00c88ac81bf0d5c37e80df066e08bc25f837d0062229a06fc0df09d613d469a851109a913d627584d509e714441ac89cf09e9135626a88a689d70d5c26fc6fd00610d5e1ab804d002622ea1abc14101d60d5c4d48511079600bc4e78d3509be0d62250c939033300044574141833205041da84850d9e24e41f488af000224a20ccc141076a0ef42508198828313ac27981410981026e1de809a89e713ac279892889eb08fc0074141877a08cc25483150892123c0a08f0283e31bb40f844f3890a1b3c1f480a889e308bc2f944ef815224aa275c94508770f8c08ac0151251042608a810909f613dc27c8cec875710ec470430587562382012c02511c1042e08588e085430a8418244df9dda2382040c2a10101014e15080528243048447044a18942238224ac49511c1106620c88e0825704ac470408d811a23820c3c18711c1124624888e08117022c470416582ca2382006c00d11c1137660988e085770aec47044d99876238215ac2b511c105ce150817283e307c447041b7836e23820cac2a103290a2614488e089af3bec470409b81362382047c08f11c10a7614e88e089ab148c470404d809a2382267c7b711c10b0e16188e08983189447044bf8bf2238225ecf2b11c112d674388e0894f2edc47042ef85420bba0ccc19911c1127644d88e089331f1c470449785422c62239cb4711c10c4618888e088e30a8433f446d8cde238215cc2b911c1118e150867c80bf017c4704291852223821e7c3cf11c10c5618a88e080cf0a84033431d85420c72166c2cd11c1018e03188e087b3)))) (q (q (ReplayFast.packedGroup 6 0xf9c000897d02fa3d443aa4001860e24e447a843907ca0c841f38f510eaa05f44c0889101be1f3c3e187d1136e1f244388d610eb21de43b8801d1192246c00a819900460004001821d04921d3a001c32107ca0f9c7a8875502fa1f3c3e187d1136e0c1c6b084390eb21de43b8801d0f722aac00180cf003e134a001c7790f722aac0c68d8908de0a32000c3e507ce1d543c4880106420c1c6b083db128a1bdc421882710b600040018005042e063413d8201050608141d38ba3012a3c3c27489c9067a132c0b18ca30e6201ec3418e4308a5063615682ab0cc636220bec3ed017a3a041a5401d8642151c62585ad0ca61aa431b86350c6600743de87c11392260426441638a3e1ba41d187530a8e058a0abc3b71191054e1d988c8824318ac11b8295009212d4090832c829f3ff47d982528037006c4044143851e0b82094c01502522512009c01500262512091cd2f0e05046e200894481e711e422e4093812603cc1c34117865201440d38116820b3d344de410384220bbc44040eb83122322065c329105d00462a484af038a049c44b8891112a1f1440e88471e9a132c266801113f216dc29f88f50162032c2c4847f066a114c3ff88010e922eec17f865705062d7415640a786de26d204ec5651191008619080211369022606080bf11ed01d61c2838704fa055a038c4a1125101864be809c805304a4029402386860d04007802301c20d0c19d802900920d8a014c02306860cec014807101c23ffc1ad8fa48053008c01480e11f8100a6044834101d61afc070802300a6040c3988497029e046c39d810506860cd419d831f0d861b242868f230052018403a819503120e4c0c040758d8617f422c845e80c323d40708049028603e40918c2500ea060418e82570a7208341238279042a0d2c3e489a31746245433289108053008c070833b0d8a1afc030802908f6050c442817d014d022635f80e10046014c0818105029e03ac08d873b076a0d0419d847708f20224192845d00ee0c74118815b030200a40198e250d9209ca0a7c0e100461b142888d3508b6138c7dc81f282370384011805302060d0c19d86bf0e5a01240a18b4f1ba5040e55f838d02050416029802301c21afc1dd83311fd61ccc23d870f17e62afc081c3971d3d03ae1db805f01c2008c0bf8399155a137411a82c680473ecc081810503ba0cec19a802311ea03ac0ef80e10d8a053c48389351262054c08d892a82a7087c2a48268829f0cd401188f5020a03ac0ef81b1063e0c1c0a78c7b043e19a44b3414f860e0384362831f18f6087c4a5811b8a22276a082c33b004603ac0708049047a03b411e8471052a0a1a076c0611fb5008e07583bb12ee008c31740eb9f661b0c07580ed04b6292410940ed9f66076c0768945157e04143998fb3052e03ac35f86c30c960cec14a831902070edc02f80f1846a135a076c71700a503ae7d9869500a5022634a83de810b03c446440798cc22a8c2c3822880cf1b743f28891070a0e1c383827d02a6053c0764053928a005403c80530e7e24a2029c77d00f2063408d8945002a019c26385e100f2002c371891b00a623d436f86e1010a0c3c04481b70a721abc5a7834f0c461724075821b0446161c40f844d130e310440c882502060fd2075c6230b92282c451884d10aa21444d389f7108e21cc7108acd18721294251858b1886063c2d840898d123afc433880b109a0c0418484a3104a269c4fb8b730b1a1ff461c8c431006065c572846480a7001c4948e1700a5002e00a808911ea001c49483c10cba1cfc521800b042a03ac1ae83371fe502262e484c7002a0214044889d113e26344278ebf035612bc7a6882f11920c8c1e7891b11ba0c3c29c8a0b069213320d5c4c7010a2d3c49d40898d121c741ed8cfb002a131c0428089061e197448d83f1094e1092044c6890e36162c38e8cfb0112188c2e4884d10a2269c4398b7306562b3423284a50efd022634486230b923afc50585e90446086c044886f057d057e16c86a68113188c2e489a716e60dc423289c91b8a200a03cc11b00ce251400a807911ea02244a186d70cb20f3444588911126269c4fb885110be057c2e486230d123afc6428c47159a1a9c2c5818786561294186415f928a019c044894308ce051e4de83ee8113250c0a383e9128a019c08d807907120f8c3698165123602245244147823625140a3806700f223d410f8853030d051e4a28015028e24d203cc015125201e40a3413b8546162c3514079800e19744a186d7079a224c42f888b1fca26f43688621149224ec4fb89a70b9201e45b98c47065608b4484411b823624fc4a280670c561b341f482611fca26f208dcd9f127d027e025809f1c81029e61283a5073a06ac053406780ce24e2072c31506f21122033c945002a24a4536894300ce144449c406780ce0e2204dc19b0579019e03383e3135224e2033c09b1272251400a89e500ce1b4c0af862b1261026e49c86fd08d6019e4a286d7006e2794344815f00ce03943308be3111627dc09d871b0b02046c04d895512360e440de40e58dae1c044f2888b13ee04ec49d8f47127d019e01b85390aa208bc4e788c901ca07746f08de503ce010c0918c25009206ac0c083ab0936019a0afc6890dae19642e4862302be17a4426885113ee2244439871b06a61c020afc6230b92) (q (ReplayFast.packedGroup 6 0x24a403a865901fe086c1118057098e00241af806500850026494893f00ea015c00388f50cb203fc10d8223098e0024021c083123500260fe893f0cb2074c49f89e50a2217240048d9d09723cd4024804280af001c47a8659127215246cb88971122224c3e987a9103a214442f8af50112071406681510cb6293411180570ee602f405b40899272001c47a80890132246a050c909007e12bc05785c905b9026632c8d971126217c57a88970fa61fec07f80bd07c202dc136406582ae01f403289088113196400388f51272365c449885f15ea225c3e987fb01fe02f4250815700fa0264032c0ad067602240128065059d026605b807b1211020678f870f01021c4204bc0db19c9022605681610741020e19186dd12fe222c44b87e10ff61f4c0c58f51069a034c04c809719a101d610082170402020c116893f00ea0f040b98089075e246c1bc88f501aa0c4a03acf85040a03b45b48f85088a01d408884090e21027e0cb80eb01420612043c70f1e3e07ca041c943040224fc04f808280eb111422181d915f5019e33383290dba03042ab80670e0e207444587e1070a0a1457e807481073e1404180c3023a079c3be8111088e021c1724083885606dc32c82171f0a020c08881290daa021c3be802905ca111c0a588af12762e1449c4083845a10ac0db80831275027e100810917a2027c08e81e8813f080404f81091f0a07aa04fc201013e046c041c0cf12360f6c10b89390106242208dc11b127507ae1c7841f0d9d027e1008109013e3e14061811d071d027e10081091f0a027c1c781eb115d027e08d80ed03da22bc1f4809e8403080410e422d805222ba10ec9290052128204ac095010e11ea0e9c07d03a504760618f85006e0764247825914ca0dd45fe833f03ce046c08e42179f0a1212032c15700fa0cec056813900ca10da0efc3a1059e0cf409c409d96d2007404e41d38682074a055c0cf0241022e1bc808b057208d4434407f832e077a029c6f100fe014c0554213831e1122002c0c3000908460c78076840f110c2228311091d08160f68d5883530c6c0764081810206a20d2c3c10e7e12a2026c3f3034a0132100c103090905ee00e870e82b708e41ae80e702f634d204ec70f0e223c7c236809d08f501960ab815b074100ce16682c9006601920fac98709561b9c1c341f38c7a118a0f7c20b0c7a0a6a0f4c0c31f0a111a004c00907d50386070812081db03cc076807683cf030c09441e1831211220efc1730e2907760dd892883b7098c1eb826483ab1a0c344807d015a048209cc0ad027207541cf409b8d12222c44989a713ee217c4ba8c850136311a0e9c157052200340b083a4839f0cf41d041bd85e6049c062c085018904e603e80ad027106b64fb88250202161c0d684ed0d0638f20d6c825134604042c3810d06c22e8a0cecd330f1d050e28081ad0285023e10a821f011e137412d819c837304d421f8128836f24bc23a416982d20f520d5c16903dd06a60b4846080cb05a40324185830a23220c0c1811191060e0c188c8834f0f3c464419787f223220cac1d3119105e60bc88c882f705ec464405f80be2322077c0ef1191063e0f088c8831b076c464418983ba23220bfc573119105f61d688c882e70f1c4644171877e232206ec0dd1191036e06d88c881c7038c464406380c623220b0c1611191056e0ad88c882c705c4464415d82ba23220a7c71708d5051638b842882871c5c21e413f8e2e1a6a09cc731128904d6394894482531cb44a241218e562512088c72f12890426201894482070ed44a240f584ee2512079c40f128903b6206894481c3106c4a240df883a2512067c4051289030e2058944815b10544a240a58e6e2512051c73b1289025637a8944810f1bcc4a2407d8dee2512030c2ed010d016635988aa80a70ebc0b9404d89020a82022c623040d00e637880a28007152c001403584c60422006c341001900b601b802c80630294029402581ea014a011c333059d00666ea8052802f264c4c087f5177222443e787c30642004c1838973056631ec1f3807d01be073a000c0610056033c00088c9002e18ac50789390a96033448481e91285005e067800100c200ac0098427128a0d1c21582d1002e246c06188c9127203344a186dd0031005e1bf841506761bdc168862b05ba3eb459d81a9001e07d425a4001819e00ac0308013084e25140188023000203d420a8aaf06fe005c6cf80c31f5a2cec7eb8139027e003c11e80ed00b2009408180f3030100960b080ad1f2e11ea00bc0170a220092000c02b0186000200bc0230dee0edc20c82c30286003c7d9824300be0384556817f031201dc0b0804501da1172000c02b0062004c213894500c2000420c82c3002e04840074001819e24e4484832100021f5c4d1897d0fe20252000c347000100c6067891b006a013401c893900622422026c02b018600d406789390a92004c213802b128a246c36e803f095e208405781450162171c225813513fe2de201cc0c3005500d60308942802f08dc7a382bb03fe005c1548035007201340a740cf825200aa04ac17d1ea201ee5dc81b880c3004c2138111128900ae00988ae803b1ccc4a24005866634541748376800703040df816e800324e447a80010fe625f40158061002a25144a18733146a24fa000c93911ea0c844b983dd07ca) (ReplayFast.packedGroup 6 0x11942c38cfb004601a2015c803100e1ff43ac86df0b16321200dcadb001d00262248443031e299a002c005000e23d400d803f000a002403a893f005602fc0df85510cb21c2444b87d30f5205b40a68489069a246c18f807d019e0e441d0401b805623d44578031115e0014004801b1236028c0b2401b807e01d449f800500120c5405180cd0cb220ec10a80371212365c4488851103a225c3d4888b134e268c36e8821137a086c11183230aa2006c0d881d700ba010c32d86d3149212ac02c812a80871884311808e8037111c1ed80ed009609bc00d8148807f250c0028009062602941bc8b6900ca07c438881910a4e06e2015c009000a028c0fc8315008500960ca8210803b00dc4854005800a002400bc0a30ef900160158025003a002403a893f0146012400b8005008a22bc01f8908802f011445781bf0c4619742e483a91236250c09385510dba223467e888b112e22442518219134e1ea440e8851016617a400b8130807f0ca4311865d0b9200fc49c8a311286049c36e888d0246224449d84a3096e2144098403f8a9600fc4a140458146011201fc6230cba172417986dd065200fc4458cfd1392269c10c8046808b05c4022831b17a203b40ca84448093246c0678344808b05c4021c4430892063c076402b96d2002401283c1014a2c3c03a868d0056020450086cf001e136c736402b87821a3404b8a451cda330a012c93f11ea087c00e800900ea00940158ebf10ae21443e98891024e3c6445d402b91ea028c015806b123500ae03e80cf02fa02ac09484450886068c57d402591ea0074004893f004a00ac457805b017e00e606a891a80573afc42b87d3115e3d3c484402580122da40528173010e048407980ed17a2084a00ec93f00ea0024015801d0b9200dc484894301460064367811f127226f448d81e3095e0f1200ec02b0012009400e402b91ea01d449f8ebf10a2224401581271286002405288f5005624fc0fb891b01aa0334018c039001100ae49f800900ea00ac0188039803224e2018cebf10a2224432e8d97128500ae00e8008803703e400d4025801201d40528b6907821a347998177010100760c480a502e611140d481e0801300244944017808e3152004c017001201d449f801d060e19741528942803b00ac03d8009127e009400b8075003a1df436686cf0072246c018890906663b7c0218b9d0456099c089404381ae04f2018c307038a0f7421a87f710be1fcc42787a50fe2269c3f083290a9619742e48a0b0c4625d42f482190442130c1b2844d0d0a267c05d81f4804b004c45788f5002e002403a893f004a1974018893913ca3afc4a1885111223b4a018c009127e01d400b830711ea087c0e280cd0f95009603d831311ea033410f8025003a0354022890903aa246a012cadd11e9005e00b802505f637fc52a8096804b24a400988af125200241838075127e197447a821f002e2da4012801d06262d3c4848ebf10ce215c34181d50f8a048409a80e112360acc06f833d056e01dc06a804f031a02c40c04025801224fc47a801715ba0c4a011c6af07f5006e123836a802f24a40048075127e005c00d8025094202146ff81531236008c00988ba80470c1c32e897f0dba225c3fd88af1212072c5ce8435042a0f6c67e8022804b005c00d893f01c615fc0a9891b12861b744848b9d1d360b7200dc0171252002403a801b004a02141af81191bfe054c48d8b291176083c4ac4025802e006c0428e9d0a2201540ad81d0803724a42508939002e24a4004807501c6006c0a9891b127e0c1c32e8025042a0d6419b8943042a0fdc1948d970a921b744488ad9001e20740d880e7137a12bc4df85e30245009619483dd060e19744a182451b2e1b7456c888b112a33f40e687e1104a211c1f78385137a09f414280d1095e113407e401b802e038c0ba835c802f24a40048075127e23d40098017115e087c183865d13ca188c75f80451286215c428868519fa03ec3e288730db60acc00d86aa802f0024012815911ea005c49f8909067602b41678623072a250a012c075001223d400b8939127e24a40cc821f004a246c035815505ba2452012c07d1212009419d80ad03bd005e49f821f1252197400b8942801324a40048075127e012402b8013115e001c47a801d038a00c418986cf169e24e4054854b019a041425789091032208c40e80430fa61ea4422891b158205b42a783230256088c10d84aa809324a4024802a80db001c47a4049925201d402b8009127e001c47a80490c460934036807b806224e2036c321038a152c0668d0515fe35841ee83e70fa21f3c1858763136e265c02e865b0ef2344c3ce844f026e1342032cb6902f5015e00481a701390126189800880872da44f3833b015a073c09c40099252004c0048942807f1c2467888910d5a2dfa004c8af127e0024311892900ea001c47a865900861544384889711221f4c40e80491e9a2bfc01f89088087001c47a80430093279449c404380860194050891a808719646cb88970fa602f43fd8f51132602dc03d4009927e01d44948057000e23d400488af0cb21544384889110a2225c3fd8cb5112a211c3d487d3054a0c2c18182fd038a03fc10d8223042a131c021835f007e0b2c2e481b500da366c2f481930b6611fc61380b908a1010e0e08908801322bc49f800711ea))) (q (q (ReplayFast.packedGroup 6 0xb2a02ac02f003616dc16d86ab03920c32028c02f127e196400286d70e022254423888b13ee1ff40308a490b0e0152018c031000a1a2449f86230dae01446d34031927e003432c801b005e0024002802b00621a1c0288ead113a26ac4bf802112350146002802f127e196436b85a719f100c6027800d005e14f42a6880d127e006c00388f5006202d405b80508063006c003893f0cb223d4053803080ab382c49d4051805e0024015801b000e24fc32c80ff11e900c6104891a805700143108f2d005a09740284023805e006c00285850d8216c41ed81b1093900860fc83ff004500364a1800d1211003e7228e7b112e088c16b87d3025d0036215800d000a24fc31186590b921b5c00d802a801b006c019800711ea001449f8659001a246c4bf888b112e268c3f089f70fa60082006c01b03f200340ca818f14ce01dc147839d02c6057415a8054801b006c00680ef01ba0ad4007400d927e1964027802f000a1b5c00d81f9001a14e4380888b149206b4018405581e2003a006c01b030603ac0ae805f0bce003c00684e480a70974524802d1e5a01461068225040604fa027c8af005e0064004404d921600644564049929e006445d4041898e00ce004802f805e010449c402f8052001400a8929003600cc0fc814b07c600ba019c005002a24a400d808d123624fc0198557008623d406686590911010e00d80068067001400a8929003622bc0198043128500ce00d8005002a24a40368c950f9e265c3e88763018224fc0d881d9091e07b424c894306f20e6c024853907fa05bc027804d00660b1c326821514161df2026c005002a24a41cd801b06f20bc41034049800a0054494801b12860de4193846d07b20e6c6a4400d8d7a12ec006404788e61bbc0c84045927e00147a789b91c05010e1cd80e48083001400a8229125100fe69a82c11af1009e5ea800b828613f2004c01b000e002c00488f5004e24e2015c09b16e9009e49f8659000a1b5c45783cd018e222c44b88911126131451d8f3113ee1d94428885f0bca113425884b3070204cc6dd81c702be1c72004c047001600244a1402388222a6c24e819f0421002649c8005002a24a400d873f094e03940d083db000e23d40048e3f0356008c2a588f500b6246c6278b871139008e00d873f01ca01cc25381a1000a05142ff81dd01160642004c01b0e7e039425383db06f224fc31185c9000a0c54004818f12362a3c627889d109e12f40bc8063154a1c4200ec077051e0e72005c00500160054494801d1272006c00388f5127e196400286d70a920f344458891112a27dc40e8847004604141f7402380360c5400281f90882051a00ec00b127e196400280151252006c36b85c90c46008c00e809b15dd008e49f86230b92196449480370036001436b83cd01362422005c005002a24e4005810b0ef9002e00d8005002a24a449f89430216002c0b28bfa8037001400a8929127e008c00d86d7004e0f8c3be85c90c4601144d389f715c6311c64283db0656066c1a2891b19fa39ec1b682190612093a013c0050036008c00a8027037a222c4d389f70056001436b893f12120ccc14983db17d6311c018c38b127500ae00d800500460054494802700320d7c08c801512520064457893b00f239240624027800a006c36b86fd00460054494893f0cba24e412283cd1116224444a8825134e27dc40e8847004e242401b8333115e0a4c67083db080e24ec62383ef14920b4c12e82af09f60ac2013c93f0cba001400d86d7079a22544238891103a222c4fb8023002a24a401883ef05da00ac4578a9d1e22009c48d8b1507523c5410a80b104d62e5413a8167089e36ec647803f0d661dea01fc27f05062672013c93f0cba001436b83cd112a211c54e888b13ee1f845518329004e0fc4021402b88ce26f200dc005002a24a400d83e3090a008c49c893f000a0054494801b07c61df42e48029115e05044a1893b00560f0425781a50182121c1ed80531212246c3718329019621e43f284130091006e0118005002a24a400d816b1285006e0028023002a24a44a1810b007e0f0434686cd121229a401b86cf0472099c00d8456807f008c00280151252250c08589390efa010448d80530689008e49f800500461b5c47a821f19fa00fc47a8015125224241048155123500e670088ae804723d40028015125224fc01c801900460f8c4578943009a00ac1d780bf123603543be404b94920974796802d05622ce201cc8f50096008c4a18005002a24a449f802b0e7e24e4484877d019a016c01c404b927e23d410f8005002a24a432e8023009500ae002801512520f8c0a5819702e601fc0dd87110dda00ac231404b87c60c8449c80290efa22bc50580c714b5008e00280150216008c3be40478626250a015c4930055010600283f1008d009e0608557000a1b5c49f8b75112e1ea444587e111220fc408b806700a208842278041004d0126227844d065d011e49f86230b920ca400286e30cba313c2178241113a228412587811062011a022c93f000a19742ad40438b0a024a01fc005127e024447a4031800a224c42f889110a2222c4fb89a70dae24fc32e86890b92188c7298c8512ea1a9c3528367027500ae24f809e804724fc47a821f000a197440586891416400c25284a3109a0c0441289a713ee2dcc1b38c430056) (ReplayFast.packedGroup 5 0x13401780f5003611c201dc00d007201c4524800d02e2003c02a403980da00d6008803907c61df2008ca49001a015c3be86d11e460a6c01a84771ad2004201cc03b128600e447a403b801a24e200ec00f009d005e0c7819514ce0072006c9e500be00340368017001a01b4025803b11761b5c524825500ae01d43308aef1116382c79689f7091a22ca01dc00d00da005c006806d0076292402b877d1e5a07bc368403b80ea013c030803b042a2924006806d04aa23d402b877d00a2382c79686d11e6a17cc105829b08f21914023831f0686041c48d891519be256203ac00d00da29240318f2d006901ce003806d9252000600088f4801b001c0368115001901b65248f2d001e00d2002cde3000901ae17180048023076c002400980120042000c001000901a612f800480cf04940024065895a001201ac0350009018e11b800480c30994002405f8902001202dc0d9000901667ae800480af07fc0024055835e0012029c1b3000901461408004809f0a1c002404d858a0012024cf470009011e7d38004808b0a74002404388be0012020c58f000900ce14a8004805f272c002402b946a0012011c00908a5006e22c8004802b18ac002400f84760012006c00503fe098c58589ed000a07fc131823b001e180423484550019003e00281ff04c608ec14386010416115407a8470801b025417b40098bc200160178009001e006c0028015001a00bc49f802b0d12188c01189430dae15444088e7b1c8a19644458893112a0b5c4fb885f108e0bb415e402b800a014c08a400f805e002400281150082010c47a802b00660134011800f1229008e002811500361cfc1bc80f70045003e49f800d005e0014408800f04a100ce015804311ea001408a801b00661cfc1bc86ef03e211ec002811500360f642b78472806724fc3118005005e172408a8015001a010400d803300921b5c4088659013500ce002811500320034022803305322562019c005005e0034018c587019204040ce402b805601040028115009a00340178a490626382c48a8e49121900ae02188f5000a00ac08a804100620c4c024403186260014006802f1492382c4ac80c9035a1e3a015c005001a00bc40888970fa63d3c0028115003222ba006c005001a0452011c73f008d00360068033003607e401181910e7e1bba011c00d003600cc0bf8472801b250c01780050dae24fc006842b0036002432c80310e02222c4498895134e27dc42f8847004617243118689188e2b3435382ed030d008e49f8659005e001436b8701112a211c449885f1122214444589f7009e006c0fc842b00560bb40118055094601446418315042a)) (q (ReplayFast.packedGroup 4 0x7e40c48019002a0c54031849d006609c401782f500090026034800911ea22bc49c8e0100390026003801703f60024005893b0b0e006c00ec05f1285006e00386891b4a3ab200bc00703f60024005805f12861b5c34488af1276392467d889d135607e400a8021062a018c5bb802d1236011414f812d12fd002e68f84b90a12382c00580270a6200fc0204009800e23d40fd80171212006c003800903f6005c48488f5085622bc49d85870202337c699891b0f92222c01e894302160792004c00703f6005c48488f50012006e00388af006224ea004c00703f6005c48481f9115e24ec0868cdf07b6246c004849c802f12e428480271b221382004c063004a00240b184d68023028c015400d9cbe001a004c17d002d001e1898a49001a00440038939003601c436889430a9624a40e28073060e01b45e48891103a26f42578009172a246c0b480b115b22b0c484401b822a040c3be40079492003402b86cd0da2006c52480350da21b340518067001a004449c89430007001c09386611116225c44a89f70f52211c457854b03861b5c06081bf1ce603a400189c515ce017400f80230b161ffc3cd806f192204da00dcf2304160a6c23b863d00850046008877d0876040a008c039000e2924006805700761df4008814f0da23c8c007801d0416) (ReplayFast.packedGroup 3 0x80070012001400780150005001e0008005001e0054003800380d6000a002c05b000900260878004800f001c0198004800700bc001800500a601b2002c8af00260012000c001000b24a4001c0690022000c01b800c8007007400381fb001a000c0058009115e392449d4003801200140018938801b00ac051801900d22424004800500ca246c0068227113900261bd8005802200140048029002e006602c8942802f006c2c380491275001600280370011001602f894311ea002400280190052001c3448811111627dc36b8cfb112e1f4c02480a915fe251a002c009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487461 : (runProg 6 (evenMask 217) (s2487461,get4 s2487461 0) p2487461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h36 h44 h56 h58 h59 h60 h64 h84 h92 h100 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2487461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z823 1),Z1581,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1028,(R u37 Z1907 37),(R Z2805 u120 120)⟩,⟨⟨Z503,Z4032,Z503,Z503⟩,(R u56 Z1186 56),(R Z2220 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨Z700,Z1461,Z2382,Z3401⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1601,Z2647⟩,⟨⟨(R u65 Z418 65),Z3884,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1076,Z2011,(R u56 Z2869 56)⟩,⟨⟨(R Z544 u67 67),Z4059,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u57 Z1239 57),(R u37 Z2291 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z739 71),Z1496,(R Z2430 u103 103),Z3446⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,Z908,(R Z1653 u92 92),(R u101 Z2736 101)⟩,⟨⟨Z453,Z3962,Z453,Z453⟩,Z1120,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z583,(R (R Z4109 u36 36) u100 100),Z583,Z583⟩,(R u121 Z1279 121),Z2335,Z3306⟩,⟨Z772,Z1539,Z2484,Z3530⟩⟩,⟨⟨⟨Z291,Z3791,Z291,Z291⟩,(R Z969 u67 67),(R (R Z1761 u97 97) u100 100),(R u56 Z2768 56)⟩,⟨⟨Z477,(R (R Z4005 u36 36) u100 100),Z477,Z477⟩,(R u7 Z1146 7),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z635,Z4151,Z635,Z635⟩,Z1358,Z2361,Z3335⟩,⟨Z798,Z1556,Z2541,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z843 65),Z1585,Z2601⟩,⟨⟨(R u7 Z344 7),Z3870,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1044 u5 5),(R u37 Z1912 37),(R u56 Z2811 56)⟩,⟨⟨(R Z519 u3 3),(R (R Z4038 u36 36) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u56 Z1198 56),(R u124 Z2252 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z704,(R Z1471 u30 30),Z2389,Z3425⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z891 84),Z1605,(R u124 (R u84 Z2682 84) 124)⟩,⟨⟨(R u65 Z428 65),Z3941,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1088,(R (R (R Z2058 u100 100) u103 103) u120 120),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z548,(R (R Z4067 u36 36) u100 100),Z548,Z548⟩,(R u57 Z1248 57),(R u101 Z2307 101),(R Z3258 u123 123)⟩,⟨(R u71 Z746 71),Z1527,Z2439,Z3458⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3763,(R u84 Z181 84),(R u84 Z181 84)⟩,Z928,(R Z1658 u92 92),(R u101 Z2745 101)⟩,⟨⟨Z457,(R (R Z3968 u36 36) u100 100),Z457,Z457⟩,Z1124,Z2124,(R u124 Z3095 124)⟩,⟨⟨(R Z597 u92 92),Z4133,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1296,Z2341,Z3318⟩,⟨Z776,Z1543,(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1003 84),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2773⟩,⟨⟨Z481,Z4011,Z481,Z481⟩,(R u71 Z1161 71),Z2170,Z3129⟩,⟨⟨Z652,Z4157,Z652,Z652⟩,(R (R Z1366 u28 28) u59 59),Z2368,Z3351⟩,⟨Z802,Z1560,(R Z2562 u58 58),Z3609⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,(R u65 Z856 65),Z1590,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z368 71),Z3876,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1054,(R u101 Z1932 101),Z2843⟩,⟨⟨Z526,Z4044,Z526,Z526⟩,Z1210,(R u124 Z2265 124),(R Z3207 u122 122)⟩,⟨(R u7 Z714 7),Z1477,(R Z2406 u39 39),Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,Z899,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2710 37)⟩,⟨⟨Z440,Z3951,Z440,Z440⟩,(R Z1100 u30 30),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4073,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z1254 57),(R u101 Z2316 101),(R Z3263 u123 123)⟩,⟨Z758,Z1531,(R (R Z2458 u44 44) u64 64),Z3500⟩⟩,⟨⟨⟨Z261,Z3778,Z261,Z261⟩,(R (R Z940 u3 3) u20 20),(R (R Z1734 u33 33) u36 36),(R u56 Z2755 56)⟩,⟨⟨Z461,Z3974,Z461,Z461⟩,Z1128,(R Z2142 u58 58),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z605,Z4139,Z605,Z605⟩,(R (R Z1313 u30 30) u58 58),Z2345,Z3323⟩,⟨Z785,Z1547,(R u57 Z2503 57),Z3569⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1885 37),Z2796⟩,⟨⟨Z485,Z4017,Z485,Z485⟩,(R u71 Z1169 71),(R (R Z2195 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨Z680,Z1384,Z2373,Z3373⟩,⟨Z807,Z1566,Z2568,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,Z871,Z1595,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z396 1),Z3880,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1067,(R u101 Z1937 101),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z538,Z4050,Z538,Z538⟩,Z1222,(R u37 Z2278 37),Z3225⟩,⟨(R u7 Z723 7),Z1490,Z2414,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z904 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2719 37)⟩,⟨⟨Z446,Z3955,Z446,Z446⟩,Z1109,(R u121 Z2093 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z576,(R (R Z4105 u36 36) u100 100),Z576,Z576⟩,(R u121 Z1271 121),Z2329,(R u124 Z3296 124)⟩,⟨Z768,Z1535,Z2464,Z3519⟩⟩,⟨⟨⟨Z284,Z3784,Z284,Z284⟩,(R u84 Z948 84),Z1757,(R u56 Z2764 56)⟩,⟨⟨Z470,Z3999,Z470,Z470⟩,(R u7 Z1137 7),Z2154,(R u57 Z3110 57)⟩,⟨⟨Z626,Z4145,Z626,Z626⟩,(R (R Z1338 u92 92) u122 122),Z2349,Z3328⟩,⟨Z794,Z1552,(R u121 Z2525 121),Z3575⟩⟩,⟨⟨⟨Z334,Z3833,Z334,Z334⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1901 101),(R Z2800 u120 120)⟩,⟨⟨Z493,Z4026,Z493,Z493⟩,(R u71 Z1175 71),Z2203,(R u121 Z3149 121)⟩,⟨Z693,(R (R Z1391 u92 92) u123 123),Z2377,Z3384⟩,⟨Z811,Z1572,Z2583,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z827 1),Z1582,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z341 7),Z3861,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1030,(R u37 Z1909 37),Z2806⟩,⟨⟨Z509,Z4033,Z509,Z509⟩,(R u56 Z1191 56),(R Z2221 u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z701,(R Z1468 u30 30),Z2383,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,Z884,Z1602,(R u56 Z2648 56)⟩,⟨⟨(R u65 Z422 65),Z3885,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1077,(R u56 Z2025 56),(R u56 Z2875 56)⟩,⟨⟨(R Z545 u67 67),Z4060,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1242 57),(R u37 Z2294 37),Z3245⟩,⟨(R u71 Z740 71),Z1497,(R Z2432 u103 103),Z3449⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3759,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,Z909,(R Z1654 u92 92),(R u101 Z2738 101)⟩,⟨⟨Z454,Z3963,Z454,Z454⟩,Z1121,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨(R Z593 u92 92),(R (R Z4112 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1280 121),Z2336,(R u124 Z3309 124)⟩,⟨Z773,Z1540,Z2485,Z3531⟩⟩,⟨⟨⟨Z293,Z3792,Z293,Z293⟩,(R u84 Z997 84),Z1765,(R u56 Z2769 56)⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,(R u7 Z1148 7),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z644,Z4152,Z644,Z644⟩,(R (R Z1363 u28 28) u59 59),Z2362,Z3337⟩,⟨Z799,Z1557,Z2551,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z847 65),Z1586,Z2613⟩,⟨⟨(R u71 Z362 71),Z3873,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1046 u5 5),(R u37 Z1913 37),(R u56 Z2813 56)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,(R u56 Z1202 56),(R u124 Z2255 124),Z3200⟩,⟨(R u7 Z707 7),(R Z1472 u30 30),Z2392,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z892 84),Z1606,(R u124 (R u84 Z2688 84) 124)⟩,⟨⟨(R u65 Z430 65),Z3942,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1097 u30 30),(R (R (R Z2060 u100 100) u103 103) u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,(R u57 Z1250 57),(R u101 Z2310 101),(R Z3259 u123 123)⟩,⟨(R u71 Z748 71),Z1528,Z2444,Z3469⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3764,(R u84 Z184 84),(R u84 Z184 84)⟩,Z932,Z1712,Z2748⟩,⟨⟨Z458,Z3971,Z458,Z458⟩,Z1125,(R (R Z2138 u44 44) u58 58),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R Z598 u92 92),Z4134,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2342,Z3319⟩,⟨Z777,Z1544,(R u57 Z2493 57),Z3564⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3821,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1006 84),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2784⟩,⟨⟨Z482,Z4012,Z482,Z482⟩,(R u71 Z1163 71),(R (R Z2191 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨(R Z673 u30 30),Z4160,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1367 u59 59),Z2369,Z3352⟩,⟨Z803,Z1562,(R Z2563 u58 58),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,Z859,Z1591,Z2624⟩,⟨⟨Z386,Z3877,Z386,Z386⟩,Z1058,(R u101 Z1933 101),Z2845⟩,⟨⟨Z529,Z4045,Z529,Z529⟩,(R u84 Z1213 84),(R u124 Z2268 124),(R Z3209 u122 122)⟩,⟨(R u7 Z719 7),Z1479,(R Z2408 u39 39),Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z901 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2712 37)⟩,⟨⟨Z441,Z3952,Z441,Z441⟩,(R Z1102 u30 30),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4074,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u121 Z1265 121),(R u101 Z2317 101),(R u124 Z3291 124)⟩,⟨Z759,Z1532,(R Z2459 u64 64),Z3501⟩⟩,⟨⟨⟨Z264,Z3780,Z264,Z264⟩,(R u84 Z944 84),(R (R Z1735 u33 33) u36 36),(R u56 Z2757 56)⟩,⟨⟨Z462,Z3975,Z462,Z462⟩,Z1129,(R (R Z2143 u44 44) u58 58),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z609,Z4140,Z609,Z609⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2346,Z3324⟩,⟨Z787,Z1548,(R u121 Z2516 121),Z3570⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3828,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1019 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2797⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,(R u71 Z1171 71),Z2197,(R u121 Z3142 121)⟩,⟨Z685,(R Z1388 u92 92),Z2374,Z3375⟩,⟨Z808,Z1568,Z2570,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,Z873,Z1597,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1072 u69 69),(R u101 Z1938 101),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z540 u67 67),(R (R Z4053 u36 36) u100 100),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u84 Z1225 84),(R u37 Z2285 37),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u7 Z725 7),Z1493,Z2418,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3755,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z905 84),Z1634,Z2722⟩,⟨⟨Z447,Z3958,Z447,Z447⟩,Z1110,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨Z577,(R (R Z4106 u36 36) u100 100),Z577,Z577⟩,(R u121 Z1274 121),Z2330,(R u124 Z3297 124)⟩,⟨Z769,Z1536,Z2465,Z3524⟩⟩,⟨⟨⟨Z287,Z3786,Z287,Z287⟩,(R u84 Z950 84),Z1758,(R u56 Z2765 56)⟩,⟨⟨Z472,Z4000,Z472,Z472⟩,(R u7 Z1139 7),Z2156,(R u57 Z3111 57)⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,(R Z1339 u122 122),Z2351,Z3331⟩,⟨Z795,Z1553,(R u121 Z2529 121),Z3577⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3835,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1023,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2801 u120 120)⟩,⟨⟨Z496,Z4027,Z496,Z496⟩,Z1177,Z2205,(R u121 Z3150 121)⟩,⟨Z694,(R (R Z1392 u92 92) u123 123),Z2378,Z3385⟩,⟨(R u1 Z814 1),Z1574,Z2586,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z830 1),Z1583,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3866,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1032,(R u37 Z1910 37),(R u56 Z2807 56)⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,Z1196,(R Z2222 u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z702,(R Z1469 u30 30),Z2385,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z885 u20 20),Z1603,(R u124 Z2675 124)⟩,⟨⟨(R u65 Z424 65),Z3886,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1080,(R u56 Z2031 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z546,Z4063,Z546,Z546⟩,(R u57 Z1244 57),Z2299,Z3246⟩,⟨(R u71 Z742 71),Z1498,Z2435,Z3452⟩⟩,⟨⟨⟨Z178,Z3760,Z178,Z178⟩,Z910,(R Z1655 u92 92),(R u101 Z2740 101)⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,Z1122,(R Z2112 u97 97),(R u121 Z2944 121)⟩,⟨⟨(R Z595 u92 92),(R (R Z4113 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1282,Z2339,(R Z3314 u120 120)⟩,⟨Z774,Z1541,Z2487,Z3534⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3801,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z999 84),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2770⟩,⟨⟨Z479,Z4009,Z479,Z479⟩,(R u7 Z1149 7),(R Z2168 u122 122),(R u57 Z3123 57)⟩,⟨⟨(R Z647 u69 69),Z4153,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1364 u28 28) u59 59),Z2365,Z3339⟩,⟨Z800,Z1558,Z2557,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1588,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z365 71),Z3874,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1049 u5 5),(R u37 Z1914 37),(R u56 Z2815 56)⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R Z1203 u20 20),(R u124 Z2259 124),(R Z3205 u122 122)⟩,⟨(R u7 Z710 7),Z1474,Z2401,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z894 84),Z1614,Z2700⟩,⟨⟨(R u65 Z431 65),Z3943,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1098 u30 30),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4071,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z1251 57),(R u101 Z2311 101),(R Z3260 u123 123)⟩,⟨(R u71 Z749 71),Z1529,Z2450,Z3488⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3775,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z935,Z1729,Z2753⟩,⟨⟨Z459,Z3972,Z459,Z459⟩,Z1126,(R (R Z2140 u44 44) u58 58),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2343,Z3321⟩,⟨Z778,Z1545,(R u57 Z2497 57),Z3566⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3823,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1012 84),(R u37 Z1875 37),Z2786⟩,⟨⟨Z483,Z4015,Z483,Z483⟩,(R u71 Z1165 71),(R (R Z2193 u44 44) u59 59),(R u121 Z3136 121)⟩,⟨⟨(R Z675 u30 30),Z4161,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1378,Z2371,Z3353⟩,⟨Z804,Z1563,(R Z2566 u58 58),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,Z1592,Z2627⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1060,(R u101 Z1934 101),Z2847⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,(R u84 Z1219 84),(R Z2271 u100 100),(R Z3210 u122 122)⟩,⟨(R u7 Z720 7),Z1484,Z2409,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z902 84),(R (R Z1630 u30 30) u64 64),(R u37 Z2714 37)⟩,⟨⟨Z443,Z3953,Z443,Z443⟩,Z1103,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z573,Z4077,Z573,Z573⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3293⟩,⟨Z761,Z1533,(R (R Z2460 u44 44) u64 64),Z3503⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3782,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z945 84),Z1755,Z2758⟩,⟨⟨Z467,Z3978,Z467,Z467⟩,(R u7 Z1132 7),Z2144,Z3105⟩,⟨⟨(R Z621 u5 5),Z4141,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1336 u92 92) u122 122),Z2347,Z3325⟩,⟨Z788,Z1550,(R u121 Z2519 121),Z3572⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3829,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1891 101),Z2798⟩,⟨⟨Z487,(R (R Z4022 u36 36) u100 100),Z487,Z487⟩,(R u71 Z1172 71),Z2198,(R u121 Z3143 121)⟩,⟨Z688,(R (R Z1389 u92 92) u123 123),Z2375,Z3380⟩,⟨Z809,Z1569,Z2573,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,Z881,Z1598,(R Z2645 u123 123)⟩,⟨⟨Z410,Z3882,Z410,Z410⟩,(R Z1073 u69 69),(R u101 Z1939 101),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R Z541 u67 67),Z4057,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1232 u120 120),(R u37 Z2287 37),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z733 71),Z1494,Z2420,Z3443⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,(R u84 Z906 84),Z1636,(R u101 Z2729 101)⟩,⟨⟨Z450,Z3959,Z450,Z450⟩,Z1112,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨Z579,(R (R Z4107 u36 36) u100 100),Z579,Z579⟩,(R u121 Z1276 121),Z2332,(R u124 Z3302 124)⟩,⟨Z770,Z1537,Z2468,Z3527⟩⟩,⟨⟨⟨Z289,Z3787,Z289,Z289⟩,(R u84 Z952 84),(R (R Z1759 u97 97) u100 100),(R u56 Z2766 56)⟩,⟨⟨Z473,Z4001,Z473,Z473⟩,(R u7 Z1143 7),Z2161,(R u57 Z3112 57)⟩,⟨⟨Z631,Z4147,Z631,Z631⟩,(R (R Z1340 u92 92) u122 122),Z2353,Z3332⟩,⟨Z796,Z1554,(R u121 Z2532 121),Z3578⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3837,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1025,Z1905,(R Z2802 u120 120)⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,Z1182,(R Z2217 u123 123),Z3158⟩,⟨Z698,(R Z1393 u123 123),Z2379,Z3386⟩,⟨(R u1 Z817 1),Z1579,(R Z2588 u122 122),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3651,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z840 65),Z1584,Z2594⟩,⟨⟨(R u7 Z343 7),Z3868,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1041,(R u37 Z1911 37),(R u56 Z2808 56)⟩,⟨⟨(R Z515 u3 3),Z4035,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u56 Z1197 56),Z2250,(R (R Z3183 u30 30) u58 58)⟩,⟨Z703,(R Z1470 u30 30),Z2388,Z3424⟩⟩,⟨⟨⟨Z61,Z3718,Z61,Z61⟩,(R Z887 u20 20),Z1604,(R u84 Z2677 84)⟩,⟨⟨(R u65 Z427 65),Z3939,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1082,(R (R Z2033 u36 36) u39 39),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3247⟩,⟨(R u71 Z745 71),Z1499,Z2437,Z3456⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3762,(R u84 Z179 84),(R u84 Z179 84)⟩,Z917,(R Z1657 u92 92),(R u101 Z2742 101)⟩,⟨⟨Z456,Z3965,Z456,Z456⟩,Z1123,Z2117,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z596 u92 92),Z4132,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1288,Z2340,Z3317⟩,⟨Z775,Z1542,Z2488,Z3545⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3803,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1000 84),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2771⟩,⟨⟨Z480,Z4010,Z480,Z480⟩,(R u71 Z1158 71),(R Z2169 u122 122),(R u57 Z3124 57)⟩,⟨⟨(R Z651 u69 69),Z4156,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1365 u28 28) u59 59),Z2367,Z3341⟩,⟨Z801,Z1559,Z2560,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3666,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z851 65),Z1589,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1051,(R u37 Z1915 37),(R Z2832 u39 39)⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R u84 Z1209 84),(R u124 Z2261 124),(R Z3206 u122 122)⟩,⟨(R u7 Z713 7),Z1475,(R Z2404 u39 39),Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,Z895,(R (R Z1627 u28 28) u30 30),(R u37 Z2703 37)⟩,⟨⟨Z436,(R (R Z3948 u36 36) u100 100),Z436,Z436⟩,Z1099,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4072,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z1253 57),(R u101 Z2313 101),(R Z3262 u123 123)⟩,⟨(R u71 Z751 71),Z1530,(R (R Z2456 u44 44) u64 64),Z3495⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,(R (R Z938 u3 3) u20 20),Z1732,(R u56 Z2754 56)⟩,⟨⟨Z460,Z3973,Z460,Z460⟩,Z1127,(R (R Z2141 u44 44) u58 58),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z602,Z4138,Z602,Z602⟩,(R (R Z1312 u28 28) u58 58),Z2344,Z3322⟩,⟨Z780,Z1546,(R u57 Z2499 57),Z3568⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3826,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1876 37),Z2788⟩,⟨⟨Z484,Z4016,Z484,Z484⟩,(R u71 Z1167 71),(R (R Z2194 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R Z678 u30 30),Z4167,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1381,Z2372,Z3372⟩,⟨Z806,Z1565,(R Z2567 u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,Z869,Z1594,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z392 1),Z3879,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1064,(R u101 Z1936 101),Z2850⟩,⟨⟨Z535,Z4049,Z535,Z535⟩,(R u84 Z1220 84),Z2276,Z3211⟩,⟨(R u7 Z722 7),Z1485,Z2411,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z903 84),(R (R Z1631 u28 28) u64 64),(R u37 Z2716 37)⟩,⟨⟨Z444,Z3954,Z444,Z444⟩,Z1104,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z574,Z4078,Z574,Z574⟩,(R u121 Z1270 121),Z2325,Z3294⟩,⟨Z764,Z1534,(R (R Z2461 u44 44) u64 64),Z3505⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3783,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z947 84),Z1756,Z2762⟩,⟨⟨Z469,Z3979,Z469,Z469⟩,(R u7 Z1135 7),Z2145,(R u57 Z3106 57)⟩,⟨⟨(R Z625 u5 5),Z4142,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1337 u92 92) u122 122),Z2348,Z3327⟩,⟨Z790,Z1551,(R u121 Z2523 121),Z3574⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3830,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1892 101),Z2799⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,(R u71 Z1174 71),Z2200,(R u121 Z3144 121)⟩,⟨Z691,(R (R Z1390 u92 92) u123 123),Z2376,Z3382⟩,⟨Z810,Z1571,Z2577,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,Z882,Z1600,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z415 65),Z3883,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R u56 Z2863 56)⟩,⟨⟨(R Z543 u67 67),Z4058,(R Z543 u67 67),(R Z543 u67 67)⟩,Z1235,(R u37 Z2290 37),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z736 71),Z1495,Z2427,Z3445⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,Z907,Z1641,(R u101 Z2732 101)⟩,⟨⟨Z452,Z3961,Z452,Z452⟩,Z1117,(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨Z581,(R (R Z4108 u36 36) u100 100),Z581,Z581⟩,(R u121 Z1277 121),Z2333,(R u124 Z3303 124)⟩,⟨Z771,Z1538,Z2474,Z3528⟩⟩,⟨⟨⟨Z290,Z3789,Z290,Z290⟩,Z961,(R (R Z1760 u97 97) u100 100),(R u56 Z2767 56)⟩,⟨⟨Z476,Z4002,Z476,Z476⟩,(R u7 Z1145 7),(R Z2164 u122 122),(R u57 Z3116 57)⟩,⟨⟨Z632,Z4148,Z632,Z632⟩,Z1341,Z2358,Z3333⟩,⟨Z797,Z1555,(R Z2537 u97 97),Z3579⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3841,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1027,(R u37 Z1906 37),(R Z2803 u120 120)⟩,⟨⟨Z500,Z4029,Z500,Z500⟩,Z1184,(R Z2219 u123 123),Z3166⟩,⟨Z699,Z1447,Z2381,Z3390⟩,⟨(R u1 Z821 1),Z1580,(R Z2589 u122 122),Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487461 ok2487461)
