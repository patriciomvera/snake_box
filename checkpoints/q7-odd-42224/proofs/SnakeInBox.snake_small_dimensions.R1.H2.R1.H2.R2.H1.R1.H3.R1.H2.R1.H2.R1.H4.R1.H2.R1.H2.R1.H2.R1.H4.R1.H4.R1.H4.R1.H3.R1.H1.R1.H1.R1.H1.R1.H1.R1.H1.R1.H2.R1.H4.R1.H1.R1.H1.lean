import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2448849 : Store4 := (node (node (node (node (node (lf 286725) (lf 26941055082509) (lf 140202833862875) (lf 125355869110316)) (node (lf 11879587985) (lf 3557179428) (lf 7449976939) (lf 11879587985)) (node (lf 972865490711117960) (lf 106115624206496) (lf 679987) (lf 972865490711117960)) (node (lf 123708011454609) (lf 14698569875) (lf 3350935) (lf 123708011454609))) (node (node (lf 10000375941) (lf 7449485359) (lf 1013431976446263456) (lf 117660629778496)) (node (lf 1220629) (lf 135801968320663) (lf 59930162339885) (lf 1220629)) (node (lf 990879889489084556) (lf 15436677319) (lf 16577781943) (lf 990879889489084556)) (node (lf 29140078338053) (lf 123709622395033) (lf 3211559) (lf 29140078338053))) (node (node (lf 13490069641) (lf 1369121227842879504) (lf 1062977070778040516) (lf 126459138850916)) (node (lf 810733704834072708) (lf 69823350956087) (lf 139104127590573) (lf 810733704834072708)) (node (lf 12819095707) (lf 1794253) (lf 2056411) (lf 12819095707)) (node (lf 125906229502117) (lf 9224371956933029675162) (lf 3293523) (lf 125906229502117))) (node (node (lf 1433759) (lf 12953460881) (lf 9076870067985174806694) (lf 1433759)) (node (lf 963857191877664914) (lf 17114325167) (lf 1144045712696983726) (lf 963857191877664914)) (node (lf 53330676293649) (lf 1712209) (lf 69827176546398) (lf 53330676293649)) (node (lf 96768164659336) (lf 139103322218653) (lf 3219847) (lf 96768164659336)))) (node (node (node (lf 1335443) (lf 486415151055323148) (lf 140202699612319) (lf 109963242962996)) (node (lf 1543675923) (lf 12148162724) (lf 7449960491) (lf 1543675923)) (node (lf 14698127515) (lf 1459208065542299652) (lf 2023635) (lf 14698127515)) (node (lf 2886000675) (lf 51682885648406) (lf 3162383) (lf 2886000675))) (node (node (lf 13221666949) (lf 11879702699) (lf 15504023779) (lf 125357748158536)) (node (lf 29138736029701) (lf 1107986125593821334) (lf 16980484331) (lf 29138736029701)) (node (lf 2214846487) (lf 40136939708425) (lf 8389615723) (lf 2214846487)) (node (lf 11611185315) (lf 123159866572952) (lf 3178801) (lf 11611185315))) (node (node (lf 9887797112474236461060) (lf 12953460911) (lf 1892455) (lf 9887797112474236461060)) (node (lf 10256777031044749778962) (lf 12953575607) (lf 1957999) (lf 10256777031044749778962)) (node (lf 14966841503) (lf 7315529805) (lf 8389607516) (lf 14966841503)) (node (lf 1324087980348203042) (lf 68725718605853) (lf 3277151) (lf 1324087980348203042))) (node (node (lf 5435957261) (lf 3691405347) (lf 7047274569) (lf 5435957261)) (node (lf 17593863946260) (lf 9371810785588483047582) (lf 15906513073) (lf 17593863946260)) (node (lf 123705863954589) (lf 14027432137) (lf 140204310388959) (lf 123705863954589)) (node (lf 127555161342088) (lf 1826911) (lf 1245208) (lf 127555161342088)))) (node (node (node (lf 2483101701) (lf 130303739076749) (lf 1843297) (lf 126455917625396)) (node (lf 5570224147) (lf 12148048020) (lf 16040943787) (lf 5570224147)) (node (lf 981871590655615122) (lf 125358017413317) (lf 2056371) (lf 981871590655615122)) (node (lf 11476967587) (lf 9076798002144061571270) (lf 3293455) (lf 11476967587))) (node (node (lf 1188989885118226436) (lf 12819226795) (lf 15504007331) (lf 1835104)) (node (lf 99516071190675) (lf 137451705614506) (lf 139104127639725) (lf 99516071190675)) (node (lf 4228112407) (lf 114912455614601) (lf 17114833147) (lf 4228112407)) (node (lf 125905692565667) (lf 8255152219) (lf 3277119) (lf 125905692565667))) (node (node (lf 112710479093893) (lf 11879686289) (lf 468430992672604198) (lf 112710479093893)) (node (lf 100615985504407) (lf 106115691372719) (lf 1648386740300103726) (lf 100615985504407)) (node (lf 53330676293663) (lf 3984911095072614285324) (lf 16980590828) (lf 53330676293663)) (node (lf 15503515811) (lf 68725718491165) (lf 3162479) (lf 15503515811))) (node (node (lf 3288604689) (lf 12148170915) (lf 15638257893) (lf 3288604689)) (node (lf 88520954929289) (lf 4362584096) (lf 130857723101360) (lf 88520954929289)) (node (lf 88521223381137) (lf 14027399313) (lf 1148555359906676926) (lf 88521223381137)) (node (lf 129204361732267) (lf 69825498701911) (lf 100066027552796) (lf 129204361732267)))) (node (node (node (lf 4630814725) (lf 1062944631225090188) (lf 436900847076114464) (lf 1490998)) (node (lf 14161191059) (lf 34088551858214) (lf 59930565189677) (lf 14161191059)) (node (lf 88521223397517) (lf 56630687899719) (lf 17114783975) (lf 88521223397517)) (node (lf 1351717) (lf 9076798001593970114710) (lf 3277079) (lf 1351717))) (node (node (lf 110511187370117) (lf 16040583343) (lf 486445941139456068) (lf 2080894)) (node (lf 99516071190661) (lf 1126004372394033306) (lf 16980484301) (lf 99516071190661)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 17114816747) (lf 10805829783)) (node (lf 15369347237) (lf 14832853203) (lf 3244363) (lf 15369347237))) (node (node (lf 918828892453707908) (lf 11879686289) (lf 9076870068535266394278) (lf 918828892453707908)) (node (lf 118208171532435) (lf 140200686117023) (lf 16040911023) (lf 118208171532435)) (node (lf 53328528777233) (lf 14832738501) (lf 2089087) (lf 53328528777233)) (node (lf 127005875298467) (lf 123709890977949) (lf 3309935) (lf 127005875298467))) (node (node (lf 10805715085) (lf 12282388627) (lf 15638241481) (lf 10805715085)) (node (lf 7969714099905612644488) (lf 106115624206496) (lf 1007699) (lf 7969714099905612644488)) (node (lf 123708011454621) (lf 5839151123) (lf 3195139) (lf 123708011454621)) (node (lf 15772016811) (lf 69825364418591) (lf 125354795368476) (lf 15772016811))))) (node (node (node (node (lf 141839281831940) (lf 59926672416805) (lf 140202833862871) (lf 138550008840236)) (node (lf 14027071633) (lf 3557179412) (lf 7315742763) (lf 14027071633)) (node (lf 87421711769747) (lf 12953452704) (lf 67076786634802) (lf 87421711769747)) (node (lf 8264866511433774596240) (lf 119861130453138) (lf 3178761) (lf 8264866511433774596240))) (node (node (lf 11074117765) (lf 4228243495) (lf 6913040483) (lf 125357211287616)) (node (lf 29138736029715) (lf 855784546461073558) (lf 68726792233005) (lf 29138736029715)) (node (lf 990878240020267148) (lf 15436792007) (lf 16577650871) (lf 990878240020267148)) (node (lf 55528894341157) (lf 123159866687688) (lf 3227943) (lf 55528894341157))) (node (node (lf 13490135177) (lf 11879702701) (lf 1062977070778040484) (lf 13490135177)) (node (lf 1237015) (lf 69823350956079) (lf 130307497500845) (lf 1237015)) (node (lf 14966579355) (lf 1925339) (lf 2072701) (lf 14966579355)) (node (lf 125905692565637) (lf 1810525) (lf 3195229) (lf 125905692565637))) (node (node (lf 11678236816) (lf 3691421747) (lf 1908841) (lf 11678236816)) (node (lf 963870386419851410) (lf 17114325151) (lf 16040960209) (lf 963870386419851410)) (node (lf 87046200935750735069642768) (lf 53331750395977) (lf 69827176546366) (lf 87046200935750735069642768)) (node (lf 127555161342116) (lf 139103053652125) (lf 98966247473176) (lf 127555161342116)))) (node (node (node (lf 10872832132) (lf 486415151055273996) (lf 140202699579551) (lf 1474612)) (node (lf 3422724115) (lf 12148162708) (lf 4501501009324950700074) (lf 3422724115)) (node (lf 10671579283) (lf 125907840344261) (lf 2023603) (lf 10671579283)) (node (lf 3422871587) (lf 47834259308566) (lf 3211535) (lf 3422871587))) (node (node (lf 13221798021) (lf 12819243183) (lf 15772459235) (lf 126457259802696)) (node (lf 29139004465157) (lf 1107989974220062870) (lf 15906726061) (lf 29139004465157)) (node (lf 4228128799) (lf 44535120437257) (lf 8389615707) (lf 4228128799)) (node (lf 12148056227) (lf 1794139) (lf 3244337) (lf 12148056227))) (node (node (lf 95118293082253) (lf 1450159) (lf 61029808136231) (lf 95118293082253)) (node (lf 10256777044239291965458) (lf 12953575599) (lf 69826438324327) (lf 10256777044239291965458)) (node (lf 1318945) (lf 6241755205) (lf 68727664902236) (lf 1318945)) (node (lf 1324114368627269666) (lf 68725987057741) (lf 3318163) (lf 1324114368627269666))) (node (node (lf 2214731785) (lf 3691405331) (lf 7047258185) (lf 2214731785)) (node (lf 17593863946248) (lf 1581121) (lf 130857723298000) (lf 17593863946248)) (node (lf 106113677910169) (lf 15101206733) (lf 1148555360443678942) (lf 106113677910169)) (node (lf 127555161325704) (lf 53332690034775) (lf 117657945423896) (lf 127555161325704)))) (node (node (node (lf 2483134469) (lf 792728653582860428) (lf 53332690051105) (lf 138550545711156)) (node (lf 5570256915) (lf 1499191) (lf 9224444023324234498218) (lf 5570256915)) (node (lf 1286173) (lf 112163609419908) (lf 1859763) (lf 1286173)) (node (lf 11476983971) (lf 8191327264458147414166) (lf 3326223) (lf 11476983971))) (node (node (lf 84122371432581) (lf 16040452267) (lf 15772442787) (lf 1867876)) (node (lf 99516339626131) (lf 137451705614490) (lf 16980484325) (lf 99516339626131)) (node (lf 6375596055) (lf 8560262142083443769540) (lf 16980599019) (lf 6375596055)) (node (lf 125906229436579) (lf 6376087635) (lf 3178821) (lf 125906229436579))) (node (node (lf 112711552835717) (lf 1450157) (lf 128108608413863) (lf 112711552835717)) (node (lf 118208171548823) (lf 106115691372703) (lf 16040943847) (lf 118208171548823)) (node (lf 35736342732825) (lf 14027432133) (lf 16980590812) (lf 35736342732825)) (node (lf 12282355879) (lf 12839366271999406604316) (lf 3211631) (lf 12282355879))) (node (node (lf 5436088337) (lf 12148170899) (lf 15638257865) (lf 5436088337)) (node (lf 119307817394327) (lf 35738289045536) (lf 130857454665904) (lf 119307817394327)) (node (lf 106113677893785) (lf 15101206673) (lf 1148553160883421374) (lf 106113677893785)) (node (lf 11611234467) (lf 53332690001951) (lf 109961632350236) (lf 11611234467)))) (node (node (node (lf 10000343173) (lf 1062946280693858444) (lf 53332622835744) (lf 117659958689846)) (node (lf 10403111059) (lf 34088551858198) (lf 68726792478765) (lf 10403111059)) (node (lf 121506572230805) (lf 179227241021511) (lf 17114783959) (lf 121506572230805)) (node (lf 29140078338083) (lf 123709622509769) (lf 3178785) (lf 29140078338083))) (node (node (lf 13490004101) (lf 1450033) (lf 486445941139456036) (lf 125358687682646)) (node (lf 99516339626117) (lf 1564735) (lf 16980484269) (lf 99516339626117)) (node (lf 12819112095) (lf 8560262142083443753096) (lf 17114816731) (lf 12819112095)) (node (lf 12148056197) (lf 16846135515) (lf 3260747) (lf 12148056197))) (node (node (lf 148437157003280) (lf 12953460881) (lf 8781695141208057757862) (lf 148437157003280)) (node (lf 118209782145171) (lf 12819292335) (lf 17114718383) (lf 118209782145171)) (node (lf 53330676293661) (lf 15906480325) (lf 69827243663455) (lf 53330676293661)) (node (lf 1035927981531652258) (lf 139103053766813) (lf 3342703) (lf 1035927981531652258))) (node (node (lf 10805715081) (lf 1466531) (lf 1908965) (lf 10805715081)) (node (lf 972865490711134356) (lf 12953567408) (lf 1007667) (lf 972865490711134356)) (node (lf 106113677861009) (lf 1522266157846519826) (lf 3227907) (lf 106113677861009)) (node (lf 1053937981860438178) (lf 12913153249393756520478) (lf 126454307012636) (lf 1053937981860438178))))) (node (node (node (node (lf 1204357) (lf 216197523944275980) (lf 140202833862815) (lf 100067638165556)) (node (lf 14027202705) (lf 29140413874196) (lf 7449960547) (lf 14027202705)) (node (lf 10671595675) (lf 55530505183301) (lf 2056439) (lf 10671595675)) (node (lf 8265006124671624773776) (lf 1761367) (lf 3178765) (lf 8265006124671624773776))) (node (node (lf 13221601413) (lf 7449468967) (lf 7181475939) (lf 1638472)) (node (lf 29139004465171) (lf 1107989974220161190) (lf 13429720636300764741676) (lf 29139004465171)) (node (lf 990879889489035404) (lf 1646665) (lf 2056315) (lf 990879889489035404)) (node (lf 55528894275589) (lf 123159866687640) (lf 3309863) (lf 55528894275589))) (node (node (lf 900803498022609028) (lf 106114751783085) (lf 1044961022799544484) (lf 900803498022609028)) (node (lf 47832447000599) (lf 69823350956063) (lf 139104127393965) (lf 47832447000599)) (node (lf 12819095703) (lf 15705260236) (lf 68727664902236) (lf 12819095703)) (node (lf 1368103) (lf 68725987057755) (lf 3277149) (lf 1368103))) (node (node (lf 1187857) (lf 3557187619) (lf 7047274597) (lf 1187857)) (node (lf 1253401) (lf 140200551833775) (lf 16040960177) (lf 1253401)) (node (lf 88521357631641) (lf 53331750395921) (lf 69827176415294) (lf 88521357631641)) (node (lf 1044931881714614408) (lf 1135030266232520908) (lf 100065759117336) (lf 1044931881714614408)))) (node (node (node (lf 1089541) (lf 97318390292645) (lf 1008928926708973726) (lf 117659824472116)) (node (lf 5570207763) (lf 99517749035156) (lf 16040960235) (lf 5570207763)) (node (lf 14698143899) (lf 112713432342661) (lf 2056419) (lf 14698143899)) (node (lf 3422904355) (lf 51682885550102) (lf 3244303) (lf 3422904355))) (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 15369789603) (lf 138551887888456)) (node (lf 10182728842672787832836) (lf 12819194011) (lf 139104127639781) (lf 10182728842672787832836)) (node (lf 6375612447) (lf 468418346611146760) (lf 8523833451) (lf 6375612447)) (node (lf 15369281699) (lf 6376104027) (lf 3260721) (lf 15369281699))) (node (node (lf 112711552868493) (lf 12953460911) (lf 495453140528414790) (lf 112711552868493)) (node (lf 100615582834835) (lf 12953575583) (lf 69826438291503) (lf 100615582834835)) (node (lf 35736342749213) (lf 7315497029) (lf 8389492828) (lf 35736342749213)) (node (lf 11745419427) (lf 53332555702301) (lf 3342687) (lf 11745419427))) (node (node (lf 3288473609) (lf 12282405043) (lf 15638257893) (lf 3288473609)) (node (lf 17593863929864) (lf 35738356162593) (lf 130857723297968) (lf 17593863929864)) (node (lf 123705863954585) (lf 15101206729) (lf 1148555360443678910) (lf 123705863954585)) (node (lf 1342130966160039970) (lf 69825498701915) (lf 138548666662936) (lf 1342130966160039970)))) (node (node (node (lf 2483200005) (lf 8707655931444491223180) (lf 53332622934096) (lf 105565330604086)) (node (lf 10134659219) (lf 34638307680279) (lf 1941613) (lf 10134659219)) (node (lf 51129505521685) (lf 125358017388676) (lf 1728691) (lf 51129505521685)) (node (lf 15235113123) (lf 9076770979996205891734) (lf 3178773) (lf 15235113123))) (node (node (lf 9731907717) (lf 12819226791) (lf 1876069) (lf 1884262)) (node (lf 86321931657349) (lf 137451705548954) (lf 15906676941) (lf 86321931657349)) (node (lf 6375858207) (lf 8560226109437932765320) (lf 16980599003) (lf 6375858207)) (node (lf 12148121765) (lf 8255168603) (lf 3227975) (lf 12148121765))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 131407143297191) (lf 112711552966797)) (node (lf 118209782161559) (lf 140200686117047) (lf 17114718443) (lf 118209782161559)) (node (lf 53328528777241) (lf 14832771277) (lf 139105000063196) (lf 53328528777241)) (node (lf 15503581351) (lf 12839492372788972978204) (lf 3244399) (lf 15503581351))) (node (node (lf 5436219409) (lf 1499315) (lf 1908967) (lf 5436219409)) (node (lf 119307280507017) (lf 35738289045536) (lf 129757943038128) (lf 119307280507017)) (node (lf 106113677893777) (lf 1008921229187940496) (lf 9408965512754617893054) (lf 106113677893777)) (node (lf 15772000427) (lf 69825498701855) (lf 1277980) (lf 15772000427)))) (node (node (node (lf 11074084997) (lf 3288719399) (lf 53332488618016) (lf 138550679928886)) (node (lf 14161207443) (lf 30239925518358) (lf 68726792429645) (lf 14161207443)) (node (lf 720662262378037388) (lf 127008023060679) (lf 17114783927) (lf 720662262378037388)) (node (lf 55528357404707) (lf 123709622509721) (lf 3277089) (lf 55528357404707))) (node (node (lf 10268844169) (lf 35737416622125) (lf 468429893160960036) (lf 126458199326806)) (node (lf 702645114753925252) (lf 35738356211759) (lf 15906480301) (lf 702645114753925252)) (node (lf 14966595743) (lf 876635) (lf 2089211) (lf 14966595743)) (node (lf 15369412773) (lf 14832853147) (lf 3293515) (lf 15369412773))) (node (node (lf 1302673) (lf 1581233) (lf 9076843046387410583718) (lf 1302673)) (node (lf 118209782210711) (lf 12819292319) (lf 140203773485287) (lf 118209782210711)) (node (lf 35736342700049) (lf 13758931085) (lf 69827243663423) (lf 35736342700049)) (node (lf 11879637157) (lf 139103322218701) (lf 3252619) (lf 11879637157))) (node (node (lf 11879456905) (lf 1466515) (lf 15638241481) (lf 11879456905)) (node (lf 972861642219094152) (lf 12953567392) (lf 811091) (lf 972861642219094152)) (node (lf 123705863905425) (lf 14698602707) (lf 3252619) (lf 123705863905425)) (node (lf 1417261) (lf 12913288357382577635358) (lf 105564659515436) (lf 1417261))))) (node (node (node (node (lf 1335429) (lf 486415151055323172) (lf 140202699612375) (lf 105565196386356)) (node (lf 7674638256168252833928) (lf 3557064724) (lf 8255299691) (lf 7674638256168252833928)) (node (lf 10537361555) (lf 55530236715013) (lf 2023651) (lf 10537361555)) (node (lf 2617548835) (lf 51682885648454) (lf 3195149) (lf 2617548835))) (node (node (lf 11074183301) (lf 7449600047) (lf 6913024035) (lf 117661166649416)) (node (lf 29139004497941) (lf 1107989974220161174) (lf 15906726117) (lf 29139004497941)) (node (lf 1302559) (lf 44535120453701) (lf 8523849851) (lf 1302559)) (node (lf 10773348923200854310916) (lf 119311374549144) (lf 3195179) (lf 10773348923200854310916))) (node (node (lf 42334217805837) (lf 11879702701) (lf 1062977070777794724) (lf 42334217805837)) (node (lf 47832447049751) (lf 11732417495893667069982) (lf 9298226494919463764140) (lf 47832447049751)) (node (lf 14966579351) (lf 6241787981) (lf 8389607532) (lf 14966579351)) (node (lf 56628540137507) (lf 53332555816989) (lf 3211615) (lf 56628540137507))) (node (node (lf 2214731789) (lf 3557187603) (lf 57731273498697) (lf 2214731789)) (node (lf 18143619768341) (lf 140200551833759) (lf 16040927441) (lf 18143619768341)) (node (lf 106113677910173) (lf 53331750363153) (lf 69826371108926) (lf 106113677910173)) (node (lf 127554490237064) (lf 1008927827197264028) (lf 105563317338136) (lf 127554490237064)))) (node (node (node (lf 1409359877) (lf 130303739125901) (lf 1144037465621479582) (lf 125356405981236)) (node (lf 3422740499) (lf 99517749035156) (lf 15906726059) (lf 3422740499)) (node (lf 14698111123) (lf 125907571875973) (lf 2056403) (lf 14698111123)) (node (lf 11208532131) (lf 122610110881943) (lf 3260687) (lf 11208532131))) (node (node (lf 1188963496839159812) (lf 11745452199) (lf 15772475619) (lf 1753174)) (node (lf 86321931657363) (lf 104465551409306) (lf 130307900350637) (lf 86321931657363)) (node (lf 4228112411) (lf 114912455614661) (lf 8523833435) (lf 4228112411)) (node (lf 99517413499043) (lf 6241869907) (lf 3309873) (lf 99517413499043))) (node (node (lf 95118293049477) (lf 12953460909) (lf 495453140528414758) (lf 95118293049477)) (node (lf 118207768879251) (lf 17114341567) (lf 1648378493627318318) (lf 118207768879251)) (node (lf 35736342749209) (lf 7315628109) (lf 139105000063196) (lf 35736342749209)) (node (lf 12282290339) (lf 68725987057693) (lf 3309933) (lf 12282290339))) (node (node (lf 5435957257) (lf 1482931) (lf 128108608659657) (lf 5435957257)) (node (lf 84122774184073) (lf 4362584112) (lf 1071986469257216176) (lf 84122774184073)) (node (lf 123708011454623) (lf 123709085524113) (lf 1148555360443547838) (lf 123708011454623)) (node (lf 11745468587) (lf 53332690034719) (lf 94568469331996) (lf 11745468587)))) (node (node (node (lf 4630683653) (lf 1062946280693907596) (lf 53332622934048) (lf 109963377180726)) (node (lf 10403094675) (lf 34638307581975) (lf 68726792478821) (lf 10403094675)) (node (lf 144131132739452940) (lf 1630279) (lf 1126035161941164210) (lf 144131132739452940)) (node (lf 8338730055520019054755) (lf 9076798002144061472918) (lf 3211543) (lf 8338730055520019054755))) (node (node (lf 10268778629) (lf 16040452263) (lf 59930162520101) (lf 2064508)) (node (lf 99516339658901) (lf 137450900242586) (lf 15906676909) (lf 99516339658901)) (node (lf 10805829787) (lf 8560262138234951729288) (lf 2072827) (lf 10805829787)) (node (lf 11611185285) (lf 14967087323) (lf 3195211) (lf 11611185285))) (node (node (lf 918820095555379332) (lf 12953460909) (lf 9076870068535266394310) (lf 918820095555379332)) (node (lf 100615985488019) (lf 140200686117039) (lf 17114718439) (lf 100615985488019)) (node (lf 35736342732817) (lf 15906513101) (lf 16980476124) (lf 35736342732817)) (node (lf 15503646887) (lf 139103322218715) (lf 3285391) (lf 15503646887))) (node (node (lf 2951695242168969035784) (lf 12282388643) (lf 15638257865) (lf 2951695242168969035784)) (node (lf 720660063086346376) (lf 4362469408) (lf 1007715) (lf 720660063086346376)) (node (lf 123705863938193) (lf 6107619411) (lf 3162371) (lf 123705863938193)) (node (lf 11745452195) (lf 69825364451415) (lf 117658213859356) (lf 11745452195)))) (node (node (node (lf 13221568645) (lf 4228259887) (lf 1013431976714698912) (lf 1572928)) (node (lf 7748434236364146507923) (lf 105015642841255) (lf 68726792429613) (lf 7748434236364146507923)) (node (lf 990879889489084564) (lf 14362935495) (lf 16577781975) (lf 990879889489084564)) (node (lf 55528894275619) (lf 119311441666201) (lf 3178789) (lf 55528894275619))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 125909316706469) (lf 138552827412566)) (node (lf 810731505810817156) (lf 35738356211743) (lf 139104127590605) (lf 810731505810817156)) (node (lf 10671579287) (lf 181426532859980) (lf 2056427) (lf 10671579287)) (node (lf 15369281669) (lf 14967070875) (lf 3342667) (lf 15369281669))) (node (node (lf 1433745) (lf 1450129) (lf 9076870068535266164902) (lf 1433745)) (node (lf 819742003801809042) (lf 17114325175) (lf 140203773452463) (lf 819742003801809042)) (node (lf 53330676293657) (lf 15906611405) (lf 69826438225983) (lf 53330676293657)) (node (lf 15637733541) (lf 123709890863261) (lf 3187075) (lf 15637733541))) (node (node (lf 14026940553) (lf 29140480991253) (lf 1908937) (lf 14026940553)) (node (lf 972865490711134344) (lf 106115624206496) (lf 811059) (lf 972865490711134344)) (node (lf 123708011454617) (lf 14430134419) (lf 3285391) (lf 123708011454617)) (node (lf 26941055131685) (lf 123710025195735) (lf 1409068) (lf 26941055131685))))))
set_option maxRecDepth 524288 in
private def p2448849 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x159205fc097017d1d4e18587528eaf0c2c23784408eab0b0c162858c8e9316342da831a8e83108c228472b8976155a369c05b0bb2133a2e4c2730da50fee2e483fa8ce31114338844288af146426e84568e0f0dcc27a46df89ba10bc249424f849e0be22dbc1f30b6e0d12355c27d0ee60d121e0c54107811a8613a82df0d55178613e827b0015021e01f8371010d177e13282670af5170e2a085c30565177628586a08ba309ec15b45cb84c60a6a22fc2630531116e22d850708bd170e087800a8b3f07bc0314057804a015a0d3c73b0af6167c2dc849d034d0dee2e5837a867f172c19f405b8b96016a2d1c5dd0b4516d62ee85b48b83178436f45798bc215e22dec5e10b85161e2f085868b13177c2c445918bbe17421bdc5c106f50cfe2de833e80b7164402d45898b12016a2c6c58d00b50936383824c8dbb09d436e470784ae1d5a37bc47f0e811bd628c87548dab12c438346c188ca1bda105c275041519ae23d86c0835f09c40d74599845e19aa08dc2330e91044608d81108b2f147c18e84568b1f0c7439542b58b320ad402d400380061bd42cb42c78b1e0b1a2bcc579000500d601a81e08d2f0fa42ba408181021a5a2ebc4ff087515de00181a70aee177c2cf425984b21b522dbc53f056116b619f84cf0b6e17842e9459d8b5a175c2ce477b806e03fa06ec52301ba0a9a1ddc3bb076e15ba3bcc2c905f50036006857a8eef03541c9477584ea1dce29f81f505611dc626a856c8a97149c2a5476f896e111a126c24d0ead1db623d84f487f30fe41fb867a8ed7095c181424d8a7a0b3c1268261020a0abc159850b04f61d242b6459b80b616242ef859a8b63066432d4397896e06e42234393872614241cb458f8b62016a15ac5d70b1d0a5e14b838a855f0ad428882ae8ed3012c08e4767836e07aa3b2c47309ae13ca3b1c041010d1d8612e82c905f11b2615382a501a21b22169c2d305a2018a3afc2e505ce018a2b9c03d010d15c62b985050ae11d76253875b8856110a3acc25d0eaf0b3c180475583aa137c22c475388f211022cac03b0b291d461aa84f48e9f149c2a4473788521cda3a6c25d06011d2e37482828e9312440fd4747837e110a3a2c1a903e6084a3a1c1f3032d1d0612f804103d11cfe1bb83eb070d1cf629385648e77177c2bb80028e73010c0f447378a32135c22b4735872a0e5c1be840e8e670f3c2a445bf8b7e0cfa398c26305391cbe05382828d2b0aa415382350d291cb628282a48e57010c19b4729818a0a6a12ac31908a1091612a824500c5162e2c5805a8e4f108c2264725898a1c2a391c1c505311c860ad82f68e3f0d5c1aa85568e3b06f4144471b88da110a38cc2bb054d16e62dc833e8e2f054c17847158372110a389c0db05511c4606a82a68e1f097427a470d839e0a922ddc5c50aff0cfc2bf85ba8e17015410d4709861e1112383c1f504311c160df81e7088611141ad801f06251c0e06a82a88e0310a428f831d08de117237fc47103c51bf621d84f70a8d1b46367855106b21b42088c097077a04422d8c58f0bae16c22cac1bf03cd02b600180ad0aee177c2ca43ff87fe0df41c8424b8496018a37dc4d703ae116237cc50d0ad91a3e23f84f484c3098434746f7884610ea37ac5e10af11bce1918477063d1bc629385468d9f155c2a984a909721b3a377c143077e103a376c4fb0ac908b611b822d03d11bae26585608dd313ec2a446dd8dba018c373c10505ba0aca36ec1ef0db91b9611a81e88dc70c741cc46e1885a110a36fc5b7067d1b7616d82b08caf0b8432b46db8806146c2b746d983e60ada351c275020a0b74351469985961a6236bc3f10ac91afe09b82b3056e04ec35f46d58486018a241c2df054d082e0e982db054507b6102820b090607b2369c0b305151b4629986cf8a6a0d12366c2d705b2018a0c7c1e9031e07aa365c2c9054d1b260e980628d8f12ec362c5370aa11b0e12581e88d83094c0dc81ea8d7f08c403146bd835a079a35dc429088106be0d782888d7312cc22146b784a612ec27a46b580da0bda359c1b50d63094c0f546af86b60d642a746ad874218c2146c0b105191aae29e82b88d530c7428f83948d4f149c24f85468d4b141c22146a3854e1a8628282b28d3f0c0c09d82fa8d3b073c13b82a88d0f1a1c0f5469b8846119421e4699859a018a349c1d30d260b44155c50b05551a5e11586958276018a349c2d105451a4612481d303d11a3e1248062835706ac144468d86720cdc1a983148d1709cc344c0b105151a1e129825d0bf91a160dc847d03c9169e2f085a68d0709bc144468186da0ce233fc25d09e519f60a181108cf7016c19f858b0bc216da33cc2c105dd19de214847108b119d61f884168ce707140f1467186b60c4a018c05b006216242ef85828b27012c10d458180b616042c9466f879e105a336c1a3050119ae0c981da8cd3071412e81e28ccf097c01e81e88ccb057c1784663837a0a32330c373083d0e061c085168cbf113c21d81c50332078a32ec15b05e115f6001805b0af217842c5457b800615f42bd465b84c60a0232cc2630505195e17180628cab000c19f857b0bba16e2329c25309d91946038864f80b609042c485df0b5119360bb816900c5192e0d581bb0015192623a81d703d1191e06383f3057e19161c485010535190e1e383eb082d) (q (ReplayFast.packedGroup 6 0x1f3c18f832f10b9218e3af86c88d7b073c35e48618576203e26483e90ae100fe01f880e90bf00fc031480f82e2040200dc03703ae0a8c15483350036020407b424988e20922379c0370ef603f4040802703c1129624084a488c3101c2b7445988c21bcc22c435788ea135c22d433583ae203c3c7401d863a11bc214837d06fe002c1a2830f0eae0d5c222801d0669120e13a848290bb135c23984ea8f0312a43c0485b8c620f842fa44b18aa612c442cc3db0689215e10f87b290ab071415d82a290a7135c22c485182be03aa427c5cd07f91bfe3f886fe8efb01fc04281e88d97030c36546038efa12dc3014347882e0d1c20d471184ea0aa2148c52304ea1c420ddc1bb0521213618c83868afb061c2be484b87a215320c8c1910565026e152809b054521064208286852302e4148484981860e32423c0cd055120f603a867a8fdb05842c04745836e20f236cc23f0cf5174613182c1053116de2e0823d06bf08fc2c54219902e20ac031421184221d140f98211043209ec2e88105055e0adc04087ef06be048210cc1f3042206a410c4211800e1b6402a82110b6d1d0e0e887428ba309643a2443384c61ca2108c1f3000e1b6413d805500960d1434c86570866174429f81410dba0ba43f682390422124a422c55106be154a421c26f0515210605585de8db304242a085e10db10b2e16582ae905320e40ba869910511ff629e87fc907f13cc1ab84ec907b013c10d483b8aca089c2b045d980b617623b8c5390ee120e612e83028ba314fc2e8483783de084a41ac54110670424159483189521542417c49d0fbf0f2c2a6459b8b36058a3a1c27b086206a43a147cb89b613b21e0c10907811c5623a87de8e0b11b438a45b784f616da124c2490e09170e25e87ca84a315042e1403584a200d2406c47d1019202e23e880a8f8f146c3e3471b88521c6a3abc4290ead1d4e25a87528d7f017435f47138a461c4a411c52310451f3623987cc8f9f12cc3e7477d89761df236fc5390dbd115e21784568fdf14fc3f7405786ba015a416c125023e013c083800a900307d415b47ab860e069421e44678846119c21d419185960adc0c881fa8b87043c13e8009000a0d0c2e18801056d1a463d5838a8b2b0b2413a82a4806b06dc01a409b8a46026a124c47d0b29011634881d30492011400e81e2808b017c0228690905709d40e982db054920a617d82fd04921f22413c43103a211623a0c4670e812096293856290470dfc06d839890430d9c0b0841c903f0d9c20d4123820e048a12ac4670846095240ec7eb07e5206e18283070ca920661f886d709f20e1a40bc2a9028a0a9240ac5270ac1204e29e82df0ad920461e7854c901f078c00e81e88e1b09dc386480d80760c3c19a413f833615ea04dc09b027d133616184cd0ac5202e01d8809837e07aa138c4950de106ae13881aa900f02ec40342ab8a6e0aaa403c1bb052120161e1855290070d6c18a4801846207ea3ffc36108291ff616b84db0ad91fee1fa8564891b123427047f9808207aa09fc13f01c11fde200853b0add076613b81d90551114e229832083cf007c18a407d83c601f40f347f5814e17a23f9c5270e651c4e13c87128fe306fc0d6800a855709bc15942a385560a8a3f7c54106891fb61188235032d1fae29484970a8d1fa60d185d68fcf098c33647e5878e0fb420b47b7879e029c3a543c987921eda3bfc2870502029405584fb04ca1ba42bd854707920f443bf47e38346127c39dc2810b6713ec2a343098e7616cc18447e1820204e407e47df83ae07a408080fd0272092a3eec221043a113a3edc1d70a420a923ecc04303d51f5e05282828fab0a0427f843c8fa7067c2bd47d1834609023e7c46d0d751f260ba87c88f9b134c21785968f97094c38547c982ce018a38ac429096e1c5239bc46d0e6d1f1e201856a80df135c28c856b029215b2035c06f00d6106a397c2630e5d1f1602083348f87066c3d947bf857a0afc2c085890b521efc1e283cb0b7e09043e0c5290936151a3dfc5890b5215242a685290a5619ec251824086570cac21c47bd82be0bda3ddc50107151ee61e287b78a5615221f9c5490a8e0d3c1e285b8828f0bbc17b879b057a058433d40e3828e038a1f5c3f307d619ea3dac287050202a42ef47b38b1616342bc85df01460a0a2ebc5d705011dfe24b85b88e6b13243bf46f985860b1433d401b8036009c0f3439582aa19ba1c9c51909ae1be423040dd87260e5439a8515029203722c2c5890b0a01223d7c52d0f5d1ec618385de8f5f14bc33d47ad81860e4a3d5c4fd08991ea606287290a020e223d3c38909f21b5a3d2c15b08311e8e18c844c8f43068c143479f82aa03a2368c4b30aa21b4428684408f3b14dc3c246b988f61ae23cdc2bf0f3305441784193845e064a142c1a505091e5e13e81070565064e0c981fa8497097c125479584c60b0414d4793836a1a0a365c2750d951e461bb83790ca91e3e13b826b84f2002a134c26904d615e23c6c53f05be14743b8478b858215922e7c3f10ac1121624285028b770aec2b844a5844216b219fc4a5067e173a1e9c5bb07a51b8e28f86e28f1305742c64787829e0bc23c2c4b30a9d1e0e1b5841e8f0312e41a2477f838a113a3bec4b30c011dce09880e8898302cc05d800a819713042aa40038006032a096c12b025a) (ReplayFast.packedGroup 6 0x8440058881006e06dc027803301f2052c0b282f500c608ec41b40f188ca1c9a065c3f511110326177879b047e08f415a80c8807f089401f402d805a021e028860a8103181c028c1ab0d1606ec005402d83ea0034117861f05821e5432e80c30bea08440788881001600dc0db804f019600b436a8051073e18bc18681c3068a052c0404051836e00dc027802d00a2021c18882430e4908be0fa826301ca187c2ff82c105061e5432e865b0112066c0d080ac83f306e435241f5801a18620ecc5df03360a020e1c3f105821e2c27d84f90a5a14bc14c8647070e159c20d82250896070626785ad0bb60d942c041598a4e0b043a788930f15047613e8380820f154c422855107b612a41a240f18a6e02bc13e81070f2e0adc0fa81ef01e2047408f805510b103f613e810710020d12065c53701960f6c1f1804f03861b541a240b7816e210a011c0af004503ee0a887ec819f09bc0e08288804709f4067802281e304ec174408182122212028c04f10f900fe3c585670a5a1b4a011c37f10f5003631c8023001a09b43448037007306ac00540238046003401c826d0c960a2201cc0b1019a03f2006c6310c3e008c006803f0c5e00e406180508073075c290886f03b20aa4379826a801b003401c862f0c6a1f9431b40398046148c01c8890801b003430f405187e20e2427c8458801b00340eb852104ea086440b803d09d500fe0eb852101aa1c4c437869d0de6002a01cc039015e207a006c03f001a148c040403f801a014402185050a1600fc37382a109f9014631a80f107e203740618051007d03c6291862e81df1d1c189844080a300f4282850b0dce018c10582db019a03bc0788050807f008c01f40dd871a02d618c8624807f141428586e701fe08bc432400d801a00fc040408388fe03ea040c62f0c6a0d1c2fa403f81aa008c38881c50102037418b863508461194228400d801a010c04080230c86207c1918043086a09d441585370dce018c01f80b508fe1a32006c0230642037400680230642037413a882b0a6e1b9c031803d02e2190c08080ff016a030c005870d057618bc1f887a68103008c0fc815901020c8c04186410bf20d1c31d4083808611f435e8339066e0c3c005878f019a03fc04186948103008c01c863308fa010c06a80ff04ea14dc14886950102020c40581eb0676030421f80990a2d0566011832101ba0036006827507e2056406182a70576206432e888e801b1834313863d0bee11a4390815b0fae08ec17886a304ea0aec2af86c9054e019401e80cd001a1d520fcc0230c5207e4319481f81aa00e434e887e83f3010c321847d0d7a002c05a87e103f1190e06680af01f918a6011832101ba190c31d86410c521bae1f880f388d20c640794643804611ec13a882b0a6e1b9c031824b007a05c40c781eb01fe06fc066800a81e7212407940fb86e20ce206ec0d501b900e629180d501ba01ec07e832100721e3a03dc52301aa03f407d807b0d290d361a68308868f056c1f882f70f320bc420d83470c861baa3f2c52707e21d3c1e583c5099a20543cc84cb0cf6058417b8075083518462e984d08047008c31c45fb86f202241c545af835209640f044fd88fe092c0f44023804618c21d1c2f105de01c411e859a83f3092c40540878dde021a07ac5790b420722079c38709f213f42b2885508a1008e011861e81b700dc05a81f8810f0594031402381b6030c06a80cd01a203cc07a83a30c5e0fc41c484f90aca09d415d847f049607ac0f4818f0542002c3648023010d0036420819903c207140e7844f0016109c00641598fca1844315863d0bf6056c3eb82f707121e6417881590a020b0c3aa805b05060a042d780ab027e09023f2c6a307120e3427c8377111e15942b084cd02b60b1426582f708360d1c41e46a38c4e17dc0ad81590f320bc4161889681b7207c06d839f0c5e18d41f886a30bea056c3f282f705e2106c1a387990dd70b0c03a87af0dd619ea351c20b0d46018c3778881039e1bda06dc0db112a0e8a44cc6ed0505225e1a385f70f5e16043f28561099616fa44ac5f502b60bc415d829081b7207c19080db07451bbe01e817101ed036e291869d1102036a0fcc0f702ca2192028c2b3056204240fb81f9068a0144005455b89ee156c22740db84ea035429182a90dde036c0e780f7006e002a449c41305e122462fa87f30c6d223e2fd83190be5223611f82f6845f0b6c151822f05611da6083876900c522161ed811e91070c7c442445987e2075c29086d70ac20aec26482a50a26116240fc52103ae09d4441415982b2207a445c14d02ae16323ebc2670fad1e66162879890832104140435986b2221a0ecc52103b101461f18051024922260a88416910f1f3c259831300561c6a442c1d70a4211d422e851311070aa440b80f509d51bbe07986ee910302bc43fc0b5001521f6092802d07c60c42377c1710d29036e1bf80db013e1bbc411487b820e027a124c51303ae09243c7487980521112019c0b5006605c407c487783ae006c3c782a888c314ec2304875881615ba439c53b080e15d2438c53d0f2d21be0eb82a290db05ec0b580628ca711d4329486b82b615d4434c2bb05e1219e07d810101a600f4031486582e2018a36fc1f50dbd1926185834489d7092c32444df89be1162042c4eb010a13b2197c7370966))) (q (ReplayFast.packedGroup 6 0xa0c132828702be03a407682f105ee04c4036801110ad064629583c50a8904460fe855101fb09bc4218683059a044407e8190841b083411481fa86930d2432e438184ee073c1c0847689fb152427e854682b3054c053871705060bdc16282c304ca0a1c0ac80ec8c771ad407641dd85820772315c4910f69180623483190c0118a6051836487ff0ebc281400d86fa0e441ff840700190cd623a83350fb5189e18182fb02f61a621bbc5030f56025e1bc83770f22206c04b460789ae204a301c19903461a1a300c0c507421a44430838c8bfb14fc28b44a58a4e1cf42b184a505dd11e628e84788bdf1f042edc54d079616e22ecc26d0cc516be28e82a50dee1d7a2cec47509871464429427384e60e32257c4c3095e0d122adc3410686131a26fc389070e031c3a444bf839e16ba121c47b048512c628e84750df50d260af83cf0f7a087c1e4854d0a920e5420e83490a5204d441e443383aa137a1f0c7eb0f8218021c9c31908d211421c1c5d909a10c3e15f8786851f057444641958012065410382b883bf156c0d087b480630af411e82ee801f18dc2ff800f0062182c0ef859d0c61077e2ff87e30c6611ec28e853d05be15bc2b687f7080a12fa024c4b509e900c6024800f8c6e17fc30c80310962182c3188263070618bc14180a90ab610cc3e082bd05d2003a024c26d0a3a14f416f856d054a0a3c15840318c6e17fc30c84b10c62186431b85ff070618bc06287c1001e052c0a985f50bfe18dc3e0826f0c6200c428385090a320c3c31a80490c6617bc23284230a9a151c21c852b06960f4a024c1bd08f611143ae864903bd00c6317853d00920aec17082e30c8a018c1f483e0801f18bc062855905ee0bc407480eb047e08f415d82bf001e162c2c0803104d2176c192829d09a20c7c0e283930c6a0c6423486908963057c17b823f0f7e19921c1c53d08061b6c3e382bb05c20b8c03183830e2e17d20b2c165096215422fcc4af0eb50d5e0eb83568b6706b40f1459d8b3a16cc3de45ef8c6e127c31945d18b7214ac1f9455b8bbe156a2d9c4a30936080c14087b509f616e41e285488b3b16cc14180a90b3a151a2e4c5310f09167629587c10a8e153427d83cb0b72156e14180a303b1119e0d18466897f136c26a8063068a097c25a8706892306943e9430f88020c3a247c3710d1d11e616f82a487c30f841ec866087c315ac26a834507be1e0a1c1c64d0cc20f641c184d5068900c60368030825704ac3b943838c9a0f7c330435d84961d8a103c3bf0cf9012629e88350f2e15b415883830236065428b40138412081c0098048851f12440c9428d89461532145c49d0a9907363aa82e91119048e0e6819681fb14fc24740558246015407e402586ba0092110c4790da108760d0828683b307642bd4163843a17d4147816307c2088439585fe844317a410e80510c1618cc146828f082216720b1c6370a4e0874146828f082217240b1421d8bd20a3414784bf0c6617442ff80510c16088410e81dd0c310886231846b0d6e0db4312421d8c160bbc1788157029a193c10e82210ac6159c27d855b050618d4050828a8ba318cc028860b03460bbc1788841047a222a25fc6330c6e17242e8860b05e21dfc3a78115097d17463c985fe8b9318dc2dbc6a70c6516760d183a305e20a0427d812c82c7158c17782f1044201c409682410b3a058a146c28d051f1564175800d0bd10a3614785e905820aec1468618851f18cc1608619057617a431285b704ea0a443ed862f0c6a108c18c828f01e516de13a846508d61f6c315458f8a6e201420b457d87e21ea201cc8070b9200e2247c48f056d12b62568344894b1bc43a7834f075a12922aac7c30f6913f61e284c489d71bc43a787c1069e0f4a262c4a3093616fa1d0c0c5074112fe0cf81a503460a0c37887eb0792099c0d343a18f761ca2155c04308fe1ac2154c02b00150a3613a83a100860a443ed828c851f157c226428b8a420aa40eb8715007a086204bc49d0871009e13782ab05120a2c0d58027012e002a0efc28f10f219c2081c1df0205006e290801a88e31484238421984ea086223bc51d10c5116623b84588207075c08142a987420aa2238c47110ed120e108882c88b30e7c2c740d784f2035a220c51b10e510fe28e8482878310d43014381807a07821b2c26705050d66134829a83bb1e54178865903ba196a1a3c0b70f2617ba188c5230e050c3e1ec83c085d3053c3c440fd81fa14fc1a241dd825200fa081c1d303ba040a16dc6af0629040e27984f50952138206bc0d70206027a15ac47f04961fe403142a9873a220a146c32305190a9e06980fe854306f4341428d88fe1a02139c55f0d21070e11e81c2836706cc370426b83321a0a012c0250625090e25b84f483eb0f8c0fa423384661382117c223089d07d625f855483871f0436c41078a6e041a0ddc78506b21f3a0b2c3e3098a15520acc06d00221eca064c79b0b6e051a044c79b0f821b640a3403f802a172c044803e801b003431c403f85de0bc422f8071043a15f2019c273051900360068630805b19b42fe402388d61fa2006c00d0046186430f81590c6d008e02881f5005a187c01183f10582182c2e581c3018e05842e888190ace112c01f402380a218bc16080e50c16098c3ca865d018617d401180330bfe032404482828067) (q (ReplayFast.packedGroup 6 0xdb2081c10300a217a43c9800f0a6e09ac0af82f1057609b41b0841d08360f0c1f4854f09c615c2136c63308ca054c06e862508fe108c27a84f3092a132432f426b820601442f4879301fa003a0a9c10300a217a406e86250f2608ec125825d0c3e003c17b814b02be054c1b6840110b6100a081c0510bd20374312863904da040c30c82850476097430f82c104d6057c17a428580a217a406e862504da040c30c863905120b4c142861e85a7014414480dd0c4a09b40c1c30300720bec09d8182851309ac31c426d84be1232081c639020609ae31987930bfe1a9c0e6c6370ae6073429984a8820718e4135826d00a217a431987930bfe0b4c30f815f0d4e18dc2b982890786192c08186750e2618ba135c0510bd2037431286330f2617fc1b0836d04d6187c169c25d05a60bea135c15f0d4e10741e1857281fb12a429985350f02107c1a240dd8c661e4c2ff80dd093e09ac36040dd81ba187c079c25d01fa0bea06ec0dd0c5e0c94190863308ca108c3c980510bd203cc31b85730a6e0f0c1d484a90aa2057c24a832b08390ea62f4855109521e041d4815f076e1eb407540f38bfe150c353800f0c71037606e80f304da18cc31c847904a903ce06e83190c66119421187930bfe14fc300861f089a1a9c31b85730dd603cc42d855f0e2d180606e86eb08631d8421886a28a7f17a40b1820d85a2187a06ec6330c32083431c81ab06320c9423280c507421a442af80dc841b186430081ab80a217a207ec7930c6e14dc36280fd0aa504de13782fb05fa098435f81370a7e0abc34181ab04191a8e17d82fd02de0982042c4d708e61a8c042853b0a720d1204ac0950e310b9e17384010add194e26b86528dff05bc0c080628ae718dc2a985370c6d12a62a88553108a12a42b946dd8d4e18e233bc36d067118c625e84ab06890d4e23f83528bb7146c1ee856e8b7714f436e404180820792267c76b05f6060434c4491892210dc1338503011a0a0a241c88109051176290845c87af1754267433f869e120419f41cd87ae07341a241bb8a6e06ea2b9c3d70689103e1df840e8ad714642b545558476096417784010b7511760eb86768863060416944218fea17d2168c2d10ec10dbe1b781810809107e0e6855686a70db427a4155886207440aa433786720cdc1a98344882314cc4184009859e00221aec05d06b903b623f80ec82f705ec2b9439788f60e5a1d4c41107510e9620883a4830710440c14185882206121f3c41107cd0f9620883e486eb10441ba440f8822103a206c4110819101621086308807107c318417d82fa18c20c0c1810c6105a60b4863082db05b4318416f82de18c21ecc3d90c610f5e1eb863082ff05fc318439d873a18c21cdc39b0c610dce1b9863086df0dbc318436d86da18c2200c4050c610f7e200863087bb100c318436b86d618c2163c3df0c6107361ee863082ef05dc318417982f218c20aac51f063a1172095c1b90cf9045608a828281db097439c40118fd6176a001c6290c7a029c0aa828301da0a1c32c84fb04ca0044095800307e21b5c035883b058d04ae09587fa80db057c17b8665043e1e640e6815f05ee08fc03680a90aa90f163a783c507961e640e146038c060cfa351c3690d450a6e2c9865710e100fe131865b050600fc14d46fb819a10fa37ac47f0fb1165613c8846849b14842ca40098ffa0934004459d886207442ce46e788fa1c22366c75905f605ec36646e387a20a32370c03d03d511e60e28478849b1f24126433583ae097437b82d306691b7e11384d0898711b421484c28db7146426b856c8db310a428b42d185a21b560b582608da712cc33e456b89ae15aa35ec44b09a711d422d414588ea097425484d309d904e628e8812810b15b4042865681bf037c0a2813905fd1aee34c82b28c4f097431342d18ec20bec168886c8c830344031403f8c8200fa091c27b03ee048a2b9c25b0ae51ade30a88290be10fd61fa812d082d18f6053879e8c6b11fc1b887c48893112431e448d88921232119c4490465181e3038634886710cc31a4335866a18d2258c4b10c6916762ce86348987130c31a435786ae18d2358c8270c6906ee0dd86348d5f221c31a46778cee18d2124c2490c691aa636f86348ca7194c31a401d803a18d2351c85d0c690cbe197863488b3116431a401b803618d2238c4710c691a3e37f86348d1b1b8c31a468b8e8618d2344c7050c69165e2cb86348d0f1aec31a46818f9a18d233ec71b0c6901be03786348ce31cdc31a466d8eae18d222bc4570c69198e37a86348cc31d9431a464d8e0218d2324c6a90c6907560ea863488ab115431a41d183a218d218ec31d0c69136626c863489bb137431a44d389a618d2218c4310c69075e0eb86348a33146431a451f8a3e18d223ac4750c691486290863488df11bc31a447388e618d22ccc4490b31076e22481da88b7116c31a445d88ba18d226bc4d70c6910be2178634885310a431a432388920c8a270c44909c10c86224832088db11b431a464384ba1db2320c12905e10a161608664840f02a414240098a7a15b42b7800902360ac4157827d040d0026004827b040e0aca123c2470f9518f611c84e08c0712442dc45b38c060a022a2c25d0ef112361b8805f08fe13cc246848e845300dc404421d839e16ca098c0a9043903a625986c480db) (ReplayFast.packedGroup 6 0x1ac1c1855f0aba0b0420b841b075e0c9c281874103160862035c46b08460fbc035841708360ec41d783270a06062c3a040cb8baa1d5426840c990420d9c03bc3ad083501ae09a82bf08360c9c10c406782a205842c5401384060c1406480cb093211ac2118203060a032406584890996004418386c1033a019c2c385bd07aa2084009806b02a2037420b406b904215e426585810b1a17342d183fd082e10541768327043209a41ac80910531019e2d085c702660ff42c58067047e05841b3806b00ed04ce0a8879b04320c9c20d80dd826a0bc2065c5c10afe08bc2e985c5047e13441ea80cb0cf503260fe8435093e1a9c0c883e101b900461018305084611ac18c8255089a1cfc11280c9093e02243608011033a168c10c40c988d609542118319089a089439f8203060e0c14104823f00b6061c36084990afe16fc1f585c501f6072a02dc319089a089439f805b0c8e03242c5857904d20de414c405b86321134112821901ea16941bc805b071604cc426420988d609542118319089a089439f8203060e0c14117849909121b04104819d054603d41bc8299011e0e2a151c64705ee05842c2422f8b8215fc2df85d30b8a03ec26883d505e6208437c4203884611ac21e81a30406057c043c0870bd1089e1778227045d080e211846b087210f410182f68447088c0e441a18a3a146c30d41698bde151c0ec84fb03420a02042c1690109020604085ea853f18bc000861883eb14dc36781f50aa20f6c25640398c0a00e43064143877e050c206429d8a4e1bc424b849d05021d3c248843707fe16e214cc48709090a562a183c10d8905060218140851300f434c40c3818603da142c5290a5616e2136c5370db1092629081d704920a92115c53d0db508662268451044a072203ec52108da075c2ca82190fe201f2106c667043105f614087d50bae09941338017069905562398154829310bc2fe414188fa07aa07fc6ff0601036e1b8835c8137026c2ee40d58b5e0c7a03dc47f00f502c60eb852100360e1423b875f0a260a8c2198640813f145428486c880f7010c3568676805718d401582b4803718bc06a852301fe0e7c03d832103ae1a74389800b08ea006a03dc62f01b6027c13c807b0162028406a852302fa0e641f482bb0c16226413640db8c5e0354291869d001618bc06a8141041a08ac06d8149050908ae01b809f041a03940e982e5045607840df81630c710a161068869013d05f6317851506fe148c06a869d00160c440e980db0282027c15d820d05e205260ad85f481ff027c07f814b10d2083207fc09f0c5e035407f877b008600f43c7831103a6075c0a480628283027c317852301aa0e740a0878f0622074c0eb817d0d2a018c0b8814982920c843bb417d807a05f407f41418c5e0e7404f852301aa1dec379817d053e1a5204fc2910c5d01ee03d839d01aa0dfc04f8823028210fc207426d8df618e20e0c0370ecd060e234862481a3073c10e824b01a20b74151417180861ab407f416d8a9211ac1e58547092e060c24883f282a705f40b6806282071dfc0d2819f0205043611f823d0b19040e08181528187030c2e540af8a7a02bc3cb865705c20b8c0b88768805f15ec445402d821a0aba000c02d0c6e020400082c105761fcc30f802f0be9031e1088482810300e41f88081102a13242f480c50e620e340e283170d7902060168636807300e43054069864e105201cc039005a000416082bb07e2187c31b874d029619ba01cc0390be900be0b9874c805b0fc400082bb058200bc0e080c704da0a140408475005a01a2142c3f100020aec16081c10c4e09b62f3825d05fe052c2c741d183a2002a135c1bf0dcd01ce039841683970f5420b41c187e203141c683170002031c14e81c5005e0e2427c85cf0992134a017c00107e200bc06280c707120e3414e84f90896173a063c501052a0e22034c6d10c4500be00082c10c3e189c2f4402d8d8e00b2000c57d07e2191436b85670dda031c27c852f0a5a132414c8387038a089418b844b08b60704231841500d2162402d84df0f5e160c2d2834b065a00bc00081ca80d30fc436b852f0ace14b432280c70dda0a6411284f9070e112c0e08415038a132418b845b08c609ac035832d069616b2033c06700d2106a039c073082909ae1f886d70ace13e42968387063616d41eb424d82fe0c020d5c57f07f5060e39d849705021f543d885d082ef075c12641538a8e13ec27b85290a560a0c21c854d014a0d2c40d83088207127424b83c90fae180a079c1d50d8503762e0861081af066437a4019819a02bc37780d700c5005e00c8017050d02e623487a2810b05dc031406f898a1f7a004c2a10f2617fc07985430012187c2db863900de003c2f4406f81ba18cc07980850f2617fc2db8639093e11d42a386fd0a4a066436d806f05c2092c3708062810b03743c985ff01e6002430f85b70c72135c28c8633093e150c231846b001e18942f480850ab602e408185470a4a15ac037840c82071164340835b098d02e6021836d0d5a13cc19d824b100602e43f0400981e618cc3c985ff0dba03743c98519001103ce0d5863701fa03cc30f815f0c6e0bc4013c2bb004d0376081861f02a60374312847f0c661194211818309ea13cc24a84c90d82113c0cc86688307040c30f815300a2037431283710306)))) (q (q (ReplayFast.packedGroup 6 0xad607e862c855705642fa42858fea1962133c47509e909060a9839d10cd08f612e83528447109424c843a8203068c0c340f78fce18ca071c10101ee0e3c071418d841e06d40c641c38c32022431b409181220afc17b83c90dc6070a0abc1570cf5079e37c84a30de10586199833902c2079a0a6c36d0cc1024601882f10e2e0534048400d873e010c23f86810a3e0c7400683368187030c17c421b814e17d20bcc1790be9085623284d68427118c232837309ae13ca104c51b08c103ee07d86a2826318a409880fe821f0ba431d410b8de2149c2b1873d075a0cfa026c27d05620acc0c7810f0216018c10d820f009a072a0f4c59b03be16320ecc1170cf907260d88352834318d403141918a3a0b9a0b4c7590daa1b3207fc1690f8207640c883f280930dac024404584ba11ec02280fe830308f400540978c52025a094c209106a0d1204bc62b012d049e17582630d6d03ee34c81811071025e40e882f050901be07d806e81271dc42b6856f068a136c20480628117024c0f4402b80ba123c31a802b100501c60cf81a50846119413385df0af216ac2ea85a101160bbc17887dd00e21f42045c6df010b088c22740178fd61f8c0e480850cb61b0434d82870502068424e801704ca022c04b8308810b1f8c2328423024e1fac0e481b1025206640cf8215010a0dac109857107be0d12109c4650fc6108c09387eb039204a40d8819f0332085404284c909ce19cc22740858a3614743f58465010a09042b484db02a6040c201821307b20b1c1a24085810a09062b884f107be06e41a240858a3614743f584650ad2136c0818213010a0e9c202421586da11fc279873503c5025e2118465063202e404b880f070d084e2f985f70be2108c2328263011e0dda0f8c2b304260ac4082821482531f8c23287eb0a360c8c21181288393146c191842308ca0aec094c2ef05e21f74038851d0ab2090432785a9029e04a42c885cb09a217940d080b900f6185a093c53909aa072414b84f106e60aac283849303e2018c09384010ae20aec17782f10fba1942155c4d5052e072427883730a72195c2b640f581ea17fa0e0c1c10bfd0a8e15585fe818f031c2ff429b8c6217fa057c0af0bfd0a6626785fe80ab01542ff42978aaa17fa146c6530bfd07f62dd85fe801f07f40074289853617fa095c12b0bfd06be0d785fe84d31a2c2ff4247848e17fa12cc6a90bfd095e25f85fe84a712bc2ff4243848617fa128c6c70bfd093e2fc85fe848b0e5c2ff416582ca17fa11ec7450bfd033e06785fe845f1a242ff4211842217fa01ac0350bfd089e0fe8250844b170c2ff419383fa064a10dc6ab0bfd086612785fe842f09142ff42158b3e17fa109c5930bfd046e0fe811a841f09642ff42098eea17fa102c70b0bfd080e33585fe84031acc2ff41ff8d0a17fa025c04b0bfd07c60f885fe83f7083c2ff405983fa0162027c04f0bfd07ce0f985fe83f307f40fd41ef842a17fa0f6c2170bfd014e02985fe809b01342ff41cb843617fa0e4c4ab0bfd06e625e85fe836f12ec2ff41b5836e17fa0d4c1a90bfd06c612985fe833b06d42ff41918946076414240c385760a24061418f83de17fa0c6c2130bfd062e0bf81898ed617fa0c3c0090c15058618682da8023119400881a302f9057e1ee856a82a30f2c17782f702c2104c37c84811029051e0998527078a13f407d82f68267149c26682c3094904be12f837309dd04b61d683d2822f12dc2ff40f588f607e2016c2cd005903760d885fe80df1f0427e852b00de051a065c1b90bfd0326279883f00ff0dd43be805f00fe024e0c781da81230bbc11f87c1074616041e484c5109616fa047c31909ee13e414b8392811b0b0429386f10e7a19e43a782f1025a128c1d681c281131ee4018808907960a32043c53d0cae15d2039c83b00e6162a03bc76f0bfd01ae12b85fe80d30f3c3d24067853e18e202dc0a70f41004e1ce851b07ba0e4428785da8023004432e8067047a00440ad846b04060c1c18284230026016c3cc879b026a04bc20d83270e82113403486c1093217042e986de80d3067410081c901ea045c2d0808b011a0a642e0401388d6108c03b806b0025016e211846b04060c1c033823d047e16342d1858b0022056c03480cb0b021734182867b09321b040ce8201039215ec02d82c107fa106c193844d05320234049811680d3108c2358067047e08f42c085cd0022056c101874104aa113c19380c90836157c1fe40678e420042009c327089900462358011047a108c113401184060c14211846b00261134227832700221684033841d00ee01a41ea85c50afe1264360819d0392019c17b879b06bd01a624f86fd011206740e4401188d6080c2118013089a0ca4193844f00220c1c1828069026616940488503031615e4133808f010d01de03b841c812303741bd808d01221e84043c851010d04ce235842304060c140088013089a0c9c034844f060e032c28180dd0b82126424584670d8207fc3de808680d316f403485c10a5214b41ea841d082a054407d884e81bb0ecc1d784148197062c13481c880d30ed41d884148027080c182830700260cf4064815102c2057c03383830b0a169c1f6852f0aca0bb403481a3010d01a621181ed040a06340c485030e820ebc03440c984060bc4035c46b01920cf421180cb0b46) (q (ReplayFast.packedGroup 6 0x15bc10483bb09b60fa40a185c90d4218dc00a800f03f203442f44015848620cc1b080690be9001e008800d0c7214f400386190a3a0b7c23d8771032215bc12583df00920d12003c0170022003431c8293002a032c23d8117036209140e4824700920c4c003801f03b6079200ac0fd0c6e061c32c865b007e0074048801503360af400d401d801a18e407e8187002e003c2f4853d0cb2196c01f801503360aec05685db0c5e0c8c2fd807b0169006e052802e802f004400d846f002e10a400686390a32007408b81d9004e1a1c06e811d0551007600686390022006c2148753002e146400e8345023a10a4135859d001500760068639002200741978020804f094c33682590689008600d8011085209ac237800d0c72146426e86b100161174331800f038617a40a986ad008609f40a4809d013203e200ec011003611bc00b8429001a18e428c831d08ae09ac0aa800b003a09f428b401b801a18e40088017003619c40af831e80370044214800d0c72130c11784b1038a186400d823f037618dc3df845f030d006e39085f5020e18dc018806f05ed005e00680138a7a18e2008c1870022186407b80128023004c319800d0c72147400b801b0bd2003c07e81870022181a00bc00d0c720e1400b84b103ae0d5c28980d4802f18cc00980170022061a00bc0130c6603f431b87e3030d004e31980170bd2009c1758465001a18e401480330362108c00981a905461894108853d03e609ec01b862f0a36008402f812305c2136c01a403784f614f421182550172071426481e1032e00f42838657006b06540434021801a18e429e81a90362146c01084c9089e07140f0803d00c6195c43a402183e6003431c8035007a008201ac1a9000e17d401a8009018100d600686390a3606c4120853d004221ac071840700f20a6c0f740218a36018c2058086802706c40058037036a07040f082a308a607142cc81db0c4a017c0308237046a0954317851b0026110414d81ef009e00840298185068a038c29c8574806706c4211801b0066002c01b81b503c20a8c0e283930c4900ce28e81a904ee073c1c08817041d00a6232800d0c7200a437d8618805300cc2d8800d0c7214f405785f5020618dc01f81b705760132013c0170bd200a401b8035001a18e401386190066003431c803f057608aa014c00d0c72009c30c81b108ea07ac1008199005100ce305819d006500d6134800a8053196c30540278a32075c058859500ba00f401a82570015005e00b801984a218da00bc0170c65003600680190c66058c00bc017030d006602a800d0032009c29380290cca1ccc03682bb058217d408b80cb0362014430c405582660032014c00d004e10d40ee806700520154293810b0a91015600c802703ba186403380290362032c08b82bb00a900a600c80270052077c3aa40298032009c01482f080cf00640ae82f10c320aec03385f500e2045c06581b100a101c6147801880cf00640ac802680ab0aac028c275040a04a2014c717029e07a2013c00d0c16006407284350a4e11ec0de8547092a06cc22184470d4a144c01386190bb2130401485f5017a025438b40278a4e1524160808d021500662f48019030e00340ee861900360e1402882bb0492060c1918043004e01ea028c00d08c6061c0ee861901a20bbc178823b029608a400580cd08e2060c0218171004f051c101401980321864160803f030d00662f48435001a149c2a38133092a15240138019021609d415d82c50c9e03d403286c8803308ec00685270a8e15241a784950266126c11f801b08f60fe410e82290e7a158400582bb03ce132406683c90f7204bc10585f5013e0062013c00d0a4e151c2a4834f026617a417782f7058a009c30580cf016e126c02a85f4804f003417782c505ee149c2a38549069e04cc2f480270936014402ac3c902ad014600685270a8e17a4013849b05de0aec17b8549069e014402a87b9075e006c03e8291109a0c8c03d862480ab149c2a4815109d50146209812c804f003417b814b0a4e15241e18027001a0bbc17b85270a9204cc2a38293086a0f2408a888b067e13fc13285a3010a01f2013c0c70be9003631b80fd0c6e14dc00680270c1607d40b1806d02c9009e01380510cca17a2006c5f500aa058c006872080ab17d40ac860b0cba009e0138636801b08ec31b85370ab20bac02a829501fa12cc23d810700da1e7427a84ed0bd20d541f38343077a01c40d681bf0236178415c84490d5e01f4006806680e314dc35c86d30a2608cc22482b880ab0a843054017812e01541418017043501563f584fb0dd2151c1e1849d00e20a1c05383d30756151c14380a70bea028424a87e30362084402a818080e313ec2a386e904ca1fac3f18629034a09fc31581a7075a01c431c81330e7a043c3aa407189f6151c24a82630fd61f8c2ac80710519005e3f587e30c52044c1408207012613dc293852b0c72028c2a683d3069610e42358465042a0a5c0a68213002e07f430b40a3833e069a049c7eb0a92151c24e843707fe0f4a00bc2630506028c1878281033202a407382f705e218ac10f82bb0b1a14f403282250db6005c04940a98b960af41318281033e0c3c14180a3015218ac3d982e90d6a03aa169c3dd0c7105a60b48638858f14443964125824a17d2161c63f0002187215fc3db0be9) (ReplayFast.packedGroup 6 0x1de03b80028147129c001409b888a000a04ac1ad000501f60df800280eb12d400140738886000a036c4470005019e2168002809f10ac001404b822e000a023c47b000500d62598002806706f400140278616000a009c47d0005001601980350025000e025800500da009c0018186800b00540238067000a013c072801f8592007c10c4067800a019c03a860a80cf18dc0338618801b1a64166800c809b021403d82170d32018c0c7804d03d9013e2f4804b809e01b2006c04b012a003405b406d80da00540bc8005031101b607e86370c66002405d860a80a71a8c029823900e5019e013863304c60a72027c005002a009c027852701ca016c033860b0e6601b2033c0270a4e18cc033816d0c49019e003863308fe010c054406589922092027c637008f0014128402180c6063c15740058c66028c00280150c6e097403282fa800b01f40e6860b00ce00143f98026800b009c033800300ce011c013863303460084013863308ca0012023c02700ce18cc0d1804f004305f402387d705020a1c420822309f6099405585b90af20fb41e38020809f18cc232804e803f026c00f40a3893e1bc4013406780ce182a03ec5b7004d019e003801501ee151435b4005800a18da027c00708ea03dc30a81d70a420832018c02b0062013c0334075908601d403e81af001501b61a385e8809b01b41574027804e0054035804d05f5007e04280ae8027004c00f405b85a21862013c027002a013409b4027818600540518633004e016c30980c1018d016e3f185ed00b6031e12e804d0026031c17f850b0bba01ec158805f016207dc08d40278c66030c013818700b617a2013c0270d9e154415f8780818f004c026805705fe019c09e80ae818705a400a40c1893e204205fc6e5011502a613185b2814703f4051409f80c202a404f40b7812a02fc09240a3814618da052c02b0149028e00a8633014602dc24f81010d8102f601f80728167004c05940bb81761dfc0cf81a507921fac32a801106c902ee1e8828a811b03f42f640578026015c046405d808a027c130805d00260182022c04505a200a40b786ff03a61a4c15282c704f2018416980e0816f01ac14c40a384ba11d405140b582f2021e02682fc80df01e4043806f04c2030a044c071012a022434c81fb055d02ce026806680cb14dc08886ce80bf004c02f80650056050a058c6bb00de018a051c03509e620fc1b980a281270fa404940af80f6018a00ec60901fa184c23483190d2203c441280c50c1e0aec00e8604815b18142f180c50719028e0198051005a028a023c363008d02a602e8260814b0b4c03340a3806a019204fc0450601027616885ed0d9618f204dc27503a6026c415409980b21a641b9817a812f0a1430c406981fa12541e1854d0c6d014e37f8188807b08e4034808b007a0146029805100c501ce23f836d0cfd0186014804500cd00b6018802f0689008e0028033004e00d400fc04d00c9000e00185e8802f0d0c03081f90059001603985350aa20014011825d06060bec09d8473012e13cc1988017003d025e26c84550dee018a00fc37109d21a7c0314005800a008c11081d5012e007c031409784ba1a7a002c0730a6a154c1db83b90aa20d04011822108e603f422d84d909ca138c0b0833501da0e9434680df000a036418a81a080e7008c208834506d212e404b404789420f34023830506a1008e0dd8625030e01cc24a81b7004618ca039c0730a6a1542039c145001201ca04bc4750e1d01ce0dd860b068a18cc3c08073012e03f43f380030c320b442f4409780d61c7c133407380e6155a04ac04b0111024e264805e80ab004c15b82b30462166402a8063041e0102048c05d00c5023601f806480b3044c02c4089824217d2043c11f0be902160b385f48097012c2fa407d817617d203dc1750be901e60b985f480eb02cc2fa407387c617d2038c1090be901be08285f480db04642fa40698ab21382033c56f0c7101962b6863880bf15c431c405d880218e202bc2e10c710156171863880a70b6431c405185ae18e2027c4070c7101361678638808b0b5431c403f89b618e201bc4d50c7100d626b86388067146431c40318a7618e2017c5390c7100ae28d86388053147431c40278a6218e2010c3f500e5007e12f802a8007001c001401d85a2011200cc1bd0281005e23a80f2802b001c30f40118156029432a400f84c205ac153400d855a0632003c00704de1c740084007802a00440068639020e005c0038117036208441448180800f0054083800f0c3218dc0448006802f003c00380110386032a00ac017000e003c30c860b0bea0044390865d0f36196432d823b057a108405280ab0332006400a84690c9e189408b824500ca010c02b81ff0b3207ba00cc13f021900560078619000e182c2fa865b0cb202ac052865d0e42005c00686390a7a004421a8577084e071c22784c900320aec003815b001e1864008800d0c720f3c3df854d00ea125420c80f50d2d003e13a8007001a18e4007823b04be11dc3de85e8801f0074008847b001a18e416f82750a7a001c00a84b5003e17a40108637001e0d2406581f10be9008625a87510b91007e23d86fb01a208a4005401d801a1e3431c4015802a0d12007c00d001e18e200dc5e90f6e182a00ac01108f6003431c82df04ea14f428e80070272))) (q (q (ReplayFast.packedGroup 5 0x5c00c85ed0e5e187200cc3cf0f721f5c3a580ab01fd005e00080050c2618242f18605001a00ac399860d09f6023c3944013801e002c063400d8c26178c1ca83e90165002e070800b000a0b4412e86370c1617a4071800c8017002c0008005008e00d4367825d09ea0d5403f400b8c6e182c3f9800f0016018a007c00500d6003606580470049002e12e804700f20bac35b874d0576117c0e285b103c500160708004800f011404f40058c6e001c000800d0646002c11e806900160db40298005017a08f405786ff00ea016420180db01210036005839b05a60dbc0288031014a00bc0068344800f001c005c00b05a2000400580430026003c14f80ed04ba006c2cc80bf0116142c282822d00be0ae2007c00b002e0e7c021800f0031006e00082d104ba015c04540178c16016c32d825d01ad002e004801b000b0014218800500a608f4051807500160d12002c00505a201e4000801300861d3412e80be801b1434054400b844e003404a807d001500360008071044e0d0c009800d002e002c130803b03ca076c0c982ca801b01c42a083430026019c091827b0162096c0208193056d001600480050c6e17a430580e3003d0016000860b0c6e17a4071801300d6032c00287ef001a0f0c1f283bd0042144c15b86bb0b320102010c0010196004c06c80730bc212542a58054801b00143f780270a26003401940058196004c0dc8004801b01c401082b3009a0032013c0cb0026030404d8073004e00841a24033809e0d12000c00102ee005200dc01b0c6d0096025802480470974024824d01aa0262000c015000203ea003c271047900060008014800b009c0364001800a008c01980070c2a0004310851f01a2025403e800b06fe09f406e4023804600ce00a829f0066147c01c80cf00ea028c1a2837d0a8209bc28b4033806600e601c86370c16186413187f30e9e0a0c1e180a100dd00e601c863700c70204305403980720a6c06f40398072018c113825d00ed018e0258039053e0df40318341019e11d405d407788ea03540e880b680c7033c1cf84730b2e0c740668649046e034c42f808300c500e601c84950de218da010c071011201ec0428699004100e606f80770071020607185e88073020401c80e3058501de2a0851f019e0df428b80c300fa1782012c077004a072a019c0330185020604085e481c71ee409840038c86000a070c0e90005012602480028197032c00140df8256000a00cc01900050376136800281b309ac00140d58452000a068c6d30005033e2148002819b193400140c38cfa000a060c24f000502ee0778002816f1a3c00140af901a000a054c7530005) (ReplayFast.packedGroup 3 0xc07e8005008e097421880110c26023415a861d018a11a418c826304e61ca2008c0050a4e005c378874f0f82125425184ed099215841fb801100260f4a008c6f109461f043a7865b0cb2066c00883d2802f000400286090bc6181418c83a1015a157c00e40138002179430b80a7017213fc141400d808e008a005c00f0006097402380fd0c6e149c2a486f10f820d3c24a84ed099215842b183ad026a06aa001c0e100060b44001800b00020014023825d001a032401f886c801b0004002804704ba0c0406480370079000e00580170052004c006809d079e1ccc2a68525092a018400183e90ffd005e007800b0026)) (q (ReplayFast.packedGroup 2 0xc0058001012e02d2000c0010006002c00286090bc611a4023825d009200b40038605001a183418c80c5074202b434882bb01250036169802b0165002e001800b031603f4305800f008e0974168800d049a187409382bb0502066439181e2801f011c12e824d05761bc424a806509d9002e007800b0002) (ReplayFast.packedGroup 0 0xa800900060004005817f010d0006005800300ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448849 : (runProg 6 (evenMask 217) (s2448849,get4 s2448849 0) p2448849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h28 h30 h42 h44 h56 h58 h59 h60 h64 h84 h92 h93 h94 h106 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448849 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1088,Z2411,Z4011⟩,⟨(R u71 Z368 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2703 37),(R u71 Z368 71)⟩,⟨(R Z598 u92 92),(R (R Z1657 u92 92) u128 128),(R u57 Z2928 57),(R Z598 u92 92)⟩,⟨Z804,(R u121 Z2109 121),Z3328,Z804⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1139 7),(R Z2486 u128 128),Z4071⟩,⟨Z440,Z1387,Z2772,Z440⟩,⟨(R Z702 u94 94),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3040 121),(R Z702 u94 94)⟩,⟨Z881,Z2267,Z3500,Z881⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1205 u20 20) u56 56),(R Z2588 u122 122),Z4153⟩,⟨(R Z491 u106 106),Z1560,Z2797,(R Z491 u106 106)⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),(R u121 (R u93 Z3150 93) 121),(R u71 Z745 71)⟩,⟨Z908,Z2325,Z3704,Z908⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1228 120),Z2646,(R u71 Z330 71)⟩,⟨(R Z541 u67 67),(R u93 Z1594 93),(R Z2858 u103 103),(R Z541 u67 67)⟩,⟨Z778,Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),Z778⟩,⟨(R (R u84 Z1017 84) u92 92),Z2371,Z3868,(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1100 u30 30) u150 150),Z2424,Z4022⟩,⟨(R u1 Z389 1),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 Z2716 37),(R u1 Z389 1)⟩,⟨(R u93 Z635 93),(R (R Z1734 u33 33) u42 42),(R u121 Z2937 121),(R u93 Z635 93)⟩,⟨(R u1 Z823 1),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3382,(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1158 71),(R u121 Z2516 121),Z4108⟩,⟨Z454,(R Z1391 u92 92),(R u120 Z2781 120),Z454⟩,⟨(R u7 Z710 7),Z1822,(R u57 Z3110 57),(R u7 Z710 7)⟩,⟨(R u84 Z891 84),(R (R Z2275 u106 106) u124 124),Z3545,(R u84 Z891 84)⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1213 84),Z2594,(R Z269 u5 5)⟩,⟨(R Z515 u3 3),(R u93 Z1580 93),Z2806,(R Z515 u3 3)⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z751 71)⟩,⟨(R (R Z938 u3 3) u20 20),Z2339,Z3754,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u7 Z338 7),(R u57 Z1250 57),(R u60 Z2655 60),(R u7 Z338 7)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1604,(R u120 Z2901 120),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z788,(R u120 Z2049 120),Z3254,Z788⟩,⟨(R (R u84 Z1021 84) u92 92),Z2382,(R (R Z3951 u42 42) u106 106),(R (R u84 Z1021 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1121,Z2435,Z4029⟩,⟨(R u1 Z402 1),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2742 101),(R u1 Z402 1)⟩,⟨(R Z647 u69 69),(R (R Z1759 u97 97) u106 106),(R u121 Z2941 121),(R Z647 u69 69)⟩,⟨(R u65 Z843 65),Z2217,Z3388,(R u65 Z843 65)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u71 Z1169 71),(R u121 Z2529 121),(R (R Z4133 u42 42) u106 106)⟩,⟨Z469,(R (R u93 Z1495 93) u94 94),Z2788,Z469⟩,⟨(R u7 Z722 7),Z1851,(R u121 Z3132 121),(R u7 Z722 7)⟩,⟨Z897,(R u37 Z2284 37),Z3610,Z897⟩⟩,⟨⟨Z291,(R u84 Z1220 84),(R (R Z2618 u59 59) u179 179),Z291⟩,⟨Z525,Z1584,(R (R Z2830 u39 39) u56 56),Z525⟩,⟨Z768,(R Z1931 u166 166),(R (R (R Z3206 u94 94) u122 122) u128 128),Z768⟩,⟨(R u84 Z947 84),Z2349,Z3818,(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1270 121),(R u84 Z2677 84),(R u7 Z342 7)⟩,⟨Z577,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R u120 Z2909 120) u128 128),Z577⟩,⟨Z795,(R u120 Z2056 120),(R Z3261 u128 128),Z795⟩,⟨Z1053,Z2388,Z3963,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1127 u94 94),(R (R Z2459 u64 64) u176 176),(R (R Z4041 u42 42) u106 106)⟩,⟨(R u65 Z422 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2760,(R u65 Z422 65)⟩,⟨Z680,Z1773,(R u121 Z3036 121),Z680⟩,⟨Z864,Z2222,Z3427,Z864⟩⟩,⟨⟨Z182,(R u71 Z1175 71),(R (R Z2562 u58 58) u178 178),(R (R Z4139 u42 42) u106 106)⟩,⟨Z480,(R u93 Z1499 93),(R u120 Z2793 120),Z480⟩,⟨(R u71 Z736 71),Z1869,(R u121 Z3142 121),(R u71 Z736 71)⟩,⟨(R u84 Z903 84),(R u101 Z2307 101),Z3665,(R u84 Z903 84)⟩⟩,⟨⟨(R Z298 u69 69),(R u120 Z1224 120),Z2642,(R Z298 u69 69)⟩,⟨Z532,Z1589,(R u120 Z2839 120),Z532⟩,⟨Z773,(R u101 Z1936 101),Z3211,Z773⟩,⟨Z958,Z2359,Z3824,Z958⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1277 121),(R u120 Z2685 120),(R u71 Z362 71)⟩,⟨Z594,(R (R Z1653 u92 92) u94 94),(R u57 Z2924 57),Z594⟩,⟨Z800,(R u57 Z2080 57),Z3319,Z800⟩,⟨(R u93 Z1064 93),Z2401,Z3974,(R u93 Z1064 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1089,Z2414,Z4015⟩,⟨(R u71 Z369 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2710 37),(R u71 Z369 71)⟩,⟨Z626,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z626⟩,⟨Z806,(R (R Z2112 u97 97) u106 106),Z3351,Z806⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1146 7),(R u57 Z2490 57),Z4073⟩,⟨Z443,(R Z1388 u92 92),Z2773,Z443⟩,⟨(R Z703 u94 94),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3041 121),(R Z703 u94 94)⟩,⟨Z882,(R (R Z2270 u106 106) u124 124),Z3501,Z882⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1209 84),(R Z2589 u122 122),(R u84 Z187 84)⟩,⟨Z493,Z1562,Z2798,Z493⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),Z3158,(R u71 Z746 71)⟩,⟨Z909,Z2329,Z3743,Z909⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1239 57),Z2647,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z545 u67 67),(R u93 Z1595 93),(R u120 Z2888 120),(R Z545 u67 67)⟩,⟨Z780,Z2022,(R (R (R Z3233 u59 59) u64 64) u191 191),Z780⟩,⟨(R (R u84 Z1018 84) u92 92),Z2375,Z3942,(R (R u84 Z1018 84) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1102 u30 30) u150 150),Z2427,(R (R Z4025 u42 42) u106 106)⟩,⟨(R u1 Z395 1),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2722 u181 181),(R u1 Z395 1)⟩,⟨(R u93 Z637 93),Z1750,(R u121 Z2938 121),(R u93 Z637 93)⟩,⟨(R u1 Z825 1),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3384,(R u1 Z825 1)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),(R u121 Z2519 121),Z4109⟩,⟨Z457,(R Z1392 u92 92),(R u120 Z2783 120),Z457⟩,⟨(R u7 Z713 7),Z1831,(R u57 Z3111 57),(R u7 Z713 7)⟩,⟨(R u84 Z892 84),Z2276,Z3547,(R u84 Z892 84)⟩⟩,⟨⟨Z287,(R u120 (R u84 Z1215 84) 120),Z2613,Z287⟩,⟨(R Z519 u3 3),(R u93 Z1581 93),Z2817,(R Z519 u3 3)⟩,⟨Z758,(R u37 Z1910 37),(R (R (R Z3183 u30 30) u58 58) u190 190),Z758⟩,⟨(R (R Z940 u3 3) u20 20),Z2343,Z3756,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1251 57),(R u60 Z2661 60),(R u7 Z339 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1606,(R (R u120 Z2906 120) u128 128),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z790,(R u120 Z2051 120),(R Z3258 u128 128),Z790⟩,⟨(R (R u84 Z1022 84) u92 92),Z2383,Z3952,(R (R u84 Z1022 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1123 u94 94),Z2439,Z4032⟩,⟨(R u1 Z405 1),Z1341,Z2748,(R u1 Z405 1)⟩,⟨Z652,(R (R Z1760 u97 97) u106 106),(R u121 Z2943 121),Z652⟩,⟨(R u65 Z849 65),Z2218,Z3390,(R u65 Z849 65)⟩⟩,⟨⟨Z178,(R u71 Z1171 71),(R u121 Z2532 121),(R (R Z4134 u42 42) u106 106)⟩,⟨Z472,(R (R u93 Z1496 93) u94 94),(R u120 Z2790 120),Z472⟩,⟨(R u7 Z723 7),Z1865,(R u121 Z3136 121),(R u7 Z723 7)⟩,⟨Z899,(R u37 Z2287 37),Z3632,Z899⟩⟩,⟨⟨Z292,(R u120 (R u84 Z1221 84) 120),Z2630,Z292⟩,⟨Z526,Z1585,(R u120 Z2833 120),Z526⟩,⟨Z770,(R u101 Z1932 101),(R (R (R Z3207 u94 94) u122 122) u128 128),Z770⟩,⟨(R u84 Z948 84),(R Z2351 u42 42),Z3820,(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1271 121),(R u120 Z2679 120),(R u7 Z343 7)⟩,⟨Z579,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R u120 Z2910 120) u128 128),Z579⟩,⟨Z796,(R u120 Z2057 120),(R Z3262 u128 128),Z796⟩,⟨(R u93 Z1054 93),Z2389,Z3968,(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1128 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4042⟩,⟨(R u65 Z424 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2762,(R u65 Z424 65)⟩,⟨Z685,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z3037 121),Z685⟩,⟨Z869,Z2254,Z3469,Z869⟩⟩,⟨⟨(R u84 Z183 84),Z1182,(R (R Z2563 u58 58) u178 178),Z4141⟩,⟨Z483,Z1553,(R u120 Z2794 120),Z483⟩,⟨(R u71 Z739 71),Z1870,(R u121 Z3143 121),(R u71 Z739 71)⟩,⟨(R u84 Z904 84),(R u101 Z2310 101),Z3666,(R u84 Z904 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u84 Z1225 84),Z2643,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z535,(R u93 Z1590 93),(R u120 Z2841 120),Z535⟩,⟨Z774,(R u101 Z1937 101),Z3225,Z774⟩,⟨(R Z969 u67 67),Z2365,Z3825,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z365 71),(R u121 (R u93 Z1279 93) 121),(R u120 (R u84 Z2686 84) 120),(R u71 Z365 71)⟩,⟨(R Z595 u92 92),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z2925 57),(R Z595 u92 92)⟩,⟨Z801,(R (R Z2086 u33 33) u42 42),Z3321,Z801⟩,⟨(R Z1072 u69 69),(R Z2404 u39 39),Z3975,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1097 u30 30) u150 150),Z2418,Z4017⟩,⟨(R u71 Z370 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2712 37),(R u71 Z370 71)⟩,⟨(R u93 Z628 93),Z1724,(R u121 Z2935 121),(R u93 Z628 93)⟩,⟨Z808,Z2170,Z3372,Z808⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1148 7),(R u57 Z2493 57),(R (R Z4105 u42 42) u106 106)⟩,⟨Z446,(R Z1389 u92 92),(R Z2776 u56 56),Z446⟩,⟨(R Z704 u94 94),Z1818,Z3105,(R Z704 u94 94)⟩,⟨Z884,(R (R Z2272 u106 106) u124 124),Z3505,Z884⟩⟩,⟨⟨(R Z189 u67 67),Z1210,(R Z2591 u122 122),(R Z189 u67 67)⟩,⟨Z503,Z1563,Z2799,Z503⟩,⟨(R u71 Z748 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u71 Z748 71)⟩,⟨Z917,Z2332,Z3746,Z917⟩⟩,⟨⟨Z334,(R u57 Z1244 57),(R u60 Z2649 60),Z334⟩,⟨Z546,Z1597,(R u120 Z2889 120),Z546⟩,⟨Z785,Z2026,(R (R (R Z3234 u59 59) u64 64) u191 191),Z785⟩,⟨(R u84 Z1019 84),(R Z2376 u106 106),Z3943,(R u84 Z1019 84)⟩⟩⟩,⟨⟨⟨Z35,Z1103,(R Z2430 u103 103),Z4026⟩,⟨(R u1 Z396 1),(R (R Z1338 u92 92) u122 122),(R u101 Z2729 101),(R u1 Z396 1)⟩,⟨(R u93 Z641 93),Z1751,(R u121 Z2939 121),(R u93 Z641 93)⟩,⟨(R u1 Z828 1),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3385,(R u1 Z828 1)⟩⟩,⟨⟨Z87,(R u71 Z1165 71),(R u121 Z2523 121),Z4112⟩,⟨(R Z462 u42 42),(R u93 Z1487 93),Z2784,(R Z462 u42 42)⟩,⟨(R u7 Z714 7),(R (R Z1844 u44 44) u164 164),(R u57 Z3116 57),(R u7 Z714 7)⟩,⟨(R u84 Z894 84),(R u37 Z2278 37),Z3548,(R u84 Z894 84)⟩⟩,⟨⟨Z289,(R u120 Z1217 120),(R (R Z2615 u59 59) u179 179),Z289⟩,⟨Z522,(R u93 Z1582 93),Z2824,Z522⟩,⟨Z761,(R u37 Z1911 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z761⟩,⟨(R u84 Z944 84),Z2344,Z3757,(R u84 Z944 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1265 121),(R u120 Z2674 120),(R u7 Z340 7)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1614,(R (R u120 Z2907 120) u128 128),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z791,(R u120 Z2054 120),(R Z3259 u128 128),Z791⟩,⟨(R (R Z1049 u5 5) u29 29),Z2385,Z3958,(R (R Z1049 u5 5) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1125,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4035⟩,⟨(R u65 Z415 65),Z1353,Z2753,(R u65 Z415 65)⟩,⟨Z665,(R (R Z1763 u97 97) u106 106),(R u121 Z2944 121),Z665⟩,⟨(R u65 Z856 65),Z2220,Z3412,(R u65 Z856 65)⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1172 71),Z2541,(R (R Z4135 u42 42) u106 106)⟩,⟨Z477,(R (R u93 Z1497 93) u94 94),(R u120 Z2791 120),Z477⟩,⟨(R u7 Z725 7),Z1867,(R u121 Z3137 121),(R u7 Z725 7)⟩,⟨(R u84 Z901 84),(R u37 Z2290 37),Z3645,(R u84 Z901 84)⟩⟩,⟨⟨Z293,Z1222,Z2639,Z293⟩,⟨Z529,Z1586,(R u120 Z2834 120),Z529⟩,⟨Z771,(R u101 Z1933 101),(R (R Z3209 u94 94) u122 122),Z771⟩,⟨(R u84 Z950 84),(R Z2354 u42 42),Z3821,(R u84 Z950 84)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 (R u93 Z1274 93) 121),(R u120 (R u84 Z2680 84) 120),(R u7 Z344 7)⟩,⟨Z581,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u120 Z2911 120) u128 128),Z581⟩,⟨Z798,(R Z2059 u103 103),Z3263,Z798⟩,⟨(R u93 Z1058 93),Z2392,(R (R Z3971 u42 42) u106 106),(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1135 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4048⟩,⟨(R u65 Z428 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2770,(R u65 Z428 65)⟩,⟨(R Z699 u94 94),Z1799,(R u121 Z3038 121),(R Z699 u94 94)⟩,⟨Z871,Z2256,Z3472,Z871⟩⟩,⟨⟨(R u84 Z184 84),Z1184,(R (R Z2565 u58 58) u178 178),Z4142⟩,⟨(R Z488 u106 106),Z1558,(R u120 Z2795 120),(R Z488 u106 106)⟩,⟨(R u71 Z740 71),(R u37 Z1885 37),(R u121 (R u93 Z3144 93) 121),(R u71 Z740 71)⟩,⟨(R u84 Z905 84),(R u101 Z2311 101),Z3668,(R u84 Z905 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u120 (R u84 Z1226 84) 120),Z2644,(R u71 Z320 71)⟩,⟨Z538,(R u93 Z1591 93),Z2843,Z538⟩,⟨Z775,(R u101 Z1938 101),Z3226,Z775⟩,⟨(R u84 Z997 84),Z2369,Z3854,(R u84 Z997 84)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 (R u93 Z1280 93) 121),(R u84 Z2689 84),(R u71 Z366 71)⟩,⟨(R Z596 u92 92),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z2926 57),(R Z596 u92 92)⟩,⟨Z802,(R u121 Z2102 121),Z3322,Z802⟩,⟨Z1076,(R Z2408 u39 39),Z4002,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1098 u30 30) u150 150),Z2420,Z4019⟩,⟨Z386,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2714 37),Z386⟩,⟨(R u93 Z631 93),Z1728,(R u121 Z2936 121),(R u93 Z631 93)⟩,⟨(R u1 Z814 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3373,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1149 7),(R u57 Z2503 57),Z4106⟩,⟨Z452,(R Z1390 u92 92),(R u120 Z2780 120),Z452⟩,⟨Z705,Z1819,(R u57 Z3106 57),Z705⟩,⟨(R Z887 u20 20),(R (R Z2273 u106 106) u124 124),Z3519,(R Z887 u20 20)⟩⟩,⟨⟨Z267,(R u120 Z1212 120),(R Z2593 u122 122),Z267⟩,⟨Z512,(R Z1574 u29 29),Z2804,Z512⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z749 71)⟩,⟨Z932,Z2333,Z3752,Z932⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z1245 57),Z2650,(R u7 Z336 7)⟩,⟨Z547,Z1598,(R u120 Z2891 120),Z547⟩,⟨Z787,Z2029,(R (R (R Z3236 u59 59) u64 64) u191 191),Z787⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2377 u106 106),Z3945,(R (R u84 Z1020 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1112,(R Z2432 u103 103),Z4028⟩,⟨(R u1 Z401 1),(R (R Z1339 u94 94) u122 122),(R u101 Z2736 101),(R u1 Z401 1)⟩,⟨(R u93 Z644 93),Z1754,(R u121 Z2940 121),(R u93 Z644 93)⟩,⟨(R u65 Z840 65),Z2203,Z3386,(R u65 Z840 65)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u71 Z1167 71),(R u121 Z2525 121),(R (R Z4132 u42 42) u106 106)⟩,⟨Z467,(R (R u93 Z1494 93) u94 94),Z2786,Z467⟩,⟨(R u7 Z719 7),Z1845,(R u57 Z3117 57),(R u7 Z719 7)⟩,⟨Z895,(R u37 Z2281 37),Z3550,Z895⟩⟩,⟨⟨Z290,(R u84 Z1219 84),(R (R Z2616 u59 59) u179 179),Z290⟩,⟨Z523,(R u93 Z1583 93),(R (R Z2829 u39 39) u56 56),Z523⟩,⟨Z764,(R u37 Z1913 37),(R (R Z3205 u122 122) u128 128),Z764⟩,⟨(R u84 Z945 84),Z2345,Z3816,(R u84 Z945 84)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 (R u93 Z1268 93) 121),Z2676,(R u7 Z341 7)⟩,⟨Z574,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2908 120),Z574⟩,⟨Z794,Z2055,(R Z3260 u128 128),Z794⟩,⟨(R u93 Z1051 93),Z2386,Z3961,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1126 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4038⟩,⟨(R u65 Z418 65),Z1358,Z2758,(R u65 Z418 65)⟩,⟨(R (R Z673 u30 30) u142 142),Z1765,(R (R u121 Z2945 121) u122 122),(R (R Z673 u30 30) u142 142)⟩,⟨Z859,Z2221,Z3424,Z859⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1174 71),Z2548,(R (R Z4138 u42 42) u106 106)⟩,⟨Z478,(R (R u93 Z1498 93) u94 94),(R u120 Z2792 120),Z478⟩,⟨(R u71 Z733 71),Z1868,(R u121 (R u93 Z3138 93) 121),(R u71 Z733 71)⟩,⟨(R u84 Z902 84),(R u101 Z2304 101),Z3663,(R u84 Z902 84)⟩⟩,⟨⟨(R Z295 u69 69),(R u120 Z1223 120),Z2641,(R Z295 u69 69)⟩,⟨Z531,Z1588,(R u120 Z2837 120),Z531⟩,⟨Z772,(R u101 Z1934 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z772⟩,⟨(R u84 Z952 84),Z2358,Z3823,(R u84 Z952 84)⟩⟩,⟨⟨(R Z360 u136 136),(R u121 Z1276 121),(R u84 Z2683 84),(R Z360 u136 136)⟩,⟨(R Z593 u92 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2923 57),(R Z593 u92 92)⟩,⟨Z799,(R u57 Z2076 57),Z3317,Z799⟩,⟨(R u93 Z1060 93),Z2394,Z3972,(R u93 Z1060 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1137 7),(R Z2485 u128 128),(R (R Z4070 u42 42) u106 106)⟩,⟨Z436,Z1378,Z2771,Z436⟩,⟨(R Z701 u94 94),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3039 121),(R Z701 u94 94)⟩,⟨Z873,Z2258,Z3488,Z873⟩⟩,⟨⟨Z185,Z1196,Z2577,Z4145⟩,⟨(R Z490 u106 106),Z1559,Z2796,(R Z490 u106 106)⟩,⟨(R u71 Z742 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 (R u93 Z3149 93) 121),(R u71 Z742 71)⟩,⟨(R u84 Z906 84),(R u101 Z2317 101),Z3670,(R u84 Z906 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u120 (R u84 Z1227 84) 120),Z2645,(R u71 Z321 71)⟩,⟨(R Z540 u67 67),(R u93 Z1592 93),Z2850,(R Z540 u67 67)⟩,⟨Z777,(R u101 Z1939 101),Z3231,Z777⟩,⟨(R u84 Z1000 84),Z2370,Z3866,(R u84 Z1000 84)⟩⟩,⟨⟨(R u71 Z367 71),Z1296,(R u120 (R u84 Z2692 84) 120),(R u71 Z367 71)⟩,⟨(R Z597 u92 92),(R (R Z1656 u94 94) u128 128),(R u57 Z2927 57),(R Z597 u92 92)⟩,⟨Z803,(R u121 Z2106 121),Z3324,Z803⟩,⟨Z1077,Z2409,(R (R Z4008 u42 42) u106 106),Z1077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448849 ok2448849)
