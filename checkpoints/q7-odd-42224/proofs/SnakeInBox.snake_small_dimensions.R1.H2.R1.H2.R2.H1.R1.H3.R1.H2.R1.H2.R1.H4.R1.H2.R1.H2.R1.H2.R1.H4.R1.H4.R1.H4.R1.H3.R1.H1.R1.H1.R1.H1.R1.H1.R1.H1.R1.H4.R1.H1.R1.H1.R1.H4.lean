import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2477832 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 106115624206496) (lf 3195139) (lf 1161964990027153412)) (node (lf 29138736029701) (lf 1695823) (lf 94568200896536) (lf 29138736029701)) (node (lf 35736342732817) (lf 68725987057741) (lf 15033876576) (lf 35736342732817)) (node (lf 97318390292621) (lf 7047274597) (lf 14362329174) (lf 97318390292621))) (node (node (lf 1237127) (lf 97926681079912863791333380) (lf 3227927) (lf 1237127)) (node (lf 118209782210711) (lf 5839167571) (lf 12215091228) (lf 118209782210711)) (node (lf 123705863938201) (lf 53332690001951) (lf 13422362691) (lf 123705863938201)) (node (lf 12819226791) (lf 7315742821) (lf 12819226791) (lf 12819226791))) (node (node (lf 86321394720901) (lf 127008023060679) (lf 3342663) (lf 86321394720901)) (node (lf 10671595675) (lf 1761367) (lf 11543273516) (lf 10671595675)) (node (lf 29140078338053) (lf 141302345441441) (lf 1597566) (lf 29140078338053)) (node (lf 12953460881) (lf 8523735147) (lf 12953460881) (lf 12953460881))) (node (node (lf 5436219409) (lf 8560262142083443769480) (lf 10201653272) (lf 5436219409)) (node (lf 6375596055) (lf 123709622493385) (lf 1695796) (lf 6375596055)) (node (lf 15503646887) (lf 1062977070777794724) (lf 15435874383) (lf 15503646887)) (node (lf 1432179870104141854) (lf 811059) (lf 1432179870104141854) (lf 1432179870104141854)))) (node (node (node (lf 1335431) (lf 140750441808032) (lf 3350935) (lf 1335431)) (node (lf 46732801187861) (lf 909391) (lf 10201096216) (lf 46732801187861)) (node (lf 53328528744465) (lf 68725718556701) (lf 1491070) (lf 53328528744465)) (node (lf 1062946280693907596) (lf 7047274569) (lf 15033417824) (lf 1062946280693907596))) (node (node (lf 40133852209157) (lf 117111478853765) (lf 3178785) (lf 40133852209157)) (node (lf 13745371906056) (lf 5839151123) (lf 109961632350236) (lf 13745371906056)) (node (lf 106113677861009) (lf 105784551419033653416149022) (lf 14227767363) (lf 106113677861009)) (node (lf 3288719405) (lf 68726792478765) (lf 3288719405) (lf 3288719405))) (node (node (lf 253969) (lf 44535120453701) (lf 3260747) (lf 253969)) (node (lf 144131132739452940) (lf 47834259308566) (lf 116559775957036) (lf 144131132739452940)) (node (lf 11611185315) (lf 9445746397716005126304) (lf 123158724870216) (lf 11611185315)) (node (lf 3557179412) (lf 69826438324327) (lf 3557179412) (lf 3557179412))) (node (node (lf 11879587985) (lf 1679437) (lf 1491079) (lf 11879587985)) (node (lf 12819095707) (lf 1008925627905638600) (lf 15301640244) (lf 12819095707)) (node (lf 11879637129) (lf 1892455) (lf 1032271) (lf 11879637129)) (node (lf 12953575583) (lf 1024108) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 1089541) (lf 811075) (lf 3162383) (lf 1089541)) (node (lf 47830836387863) (lf 1958095) (lf 116558433779736) (lf 47830836387863)) (node (lf 88521357631641) (lf 105181121517887267174711324) (lf 13893107776) (lf 88521357631641)) (node (lf 3288719399) (lf 128108608659657) (lf 15436054630) (lf 3288719399))) (node (node (lf 9731907717) (lf 125908377182341) (lf 3326247) (lf 9731907717)) (node (lf 119307817394327) (lf 46734747664404) (lf 123155772080156) (lf 119307817394327)) (node (lf 8265006124671624773776) (lf 53332690051153) (lf 15033172035) (lf 8265006124671624773776)) (node (lf 4362477585) (lf 8389501005) (lf 4362477585) (lf 4362477585))) (node (node (lf 927837191354318982) (lf 468414498119122952) (lf 3277149) (lf 927837191354318982)) (node (lf 120957017759898) (lf 118761685827734) (lf 126455380754476) (lf 120957017759898)) (node (lf 15369347237) (lf 6913024035) (lf 13422805064) (lf 15369347237)) (node (lf 104465886920854) (lf 7449976881) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 3422740499) (lf 6241755205) (lf 1695879) (lf 3422740499)) (node (lf 8191210140627843104918) (lf 68725987057755) (lf 12886392896) (lf 8191210140627843104918)) (node (lf 127554490237064) (lf 495453140528185382) (lf 125358553464916) (lf 127554490237064)) (node (lf 12819292319) (lf 69826438225983) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 4630683653) (lf 55531042054213) (lf 3326223) (lf 4630683653)) (node (lf 100615582834835) (lf 6510223433) (lf 10201563160) (lf 100615582834835)) (node (lf 123705863954585) (lf 1826911) (lf 125357211287616) (lf 123705863954585)) (node (lf 7449468967) (lf 128108541542600) (lf 7449468967) (lf 7449468967))) (node (node (lf 10268844169) (lf 56630687899719) (lf 3178821) (lf 10268844169)) (node (lf 118757524684936) (lf 14765719765) (lf 10470015004) (lf 118757524684936)) (node (lf 93469629776035) (lf 53332622835744) (lf 15435874371) (lf 93469629776035)) (node (lf 12953460911) (lf 68726792233005) (lf 12953460911) (lf 12953460911))) (node (node (lf 3288473609) (lf 8560262142083443769540) (lf 3285391) (lf 3288473609)) (node (lf 2214846487) (lf 119311441764505) (lf 12885426228) (lf 2214846487)) (node (lf 161631296610338) (lf 486445941139456036) (lf 14362992726) (lf 161631296610338)) (node (lf 12752076954) (lf 60480388137008) (lf 12752076954) (lf 12752076954))) (node (node (lf 29139004465171) (lf 15906480325) (lf 15301927012) (lf 29139004465171)) (node (lf 35736342749209) (lf 68725718605853) (lf 1491023) (lf 35736342749209)) (node (lf 11611234467) (lf 127558852591782) (lf 123159664394326) (lf 11611234467)) (node (lf 4362584096) (lf 2105568) (lf 4362584096) (lf 4362584096))))) (node (node (node (node (lf 1106053) (lf 140750441922736) (lf 3227907) (lf 1106053)) (node (lf 46730922074117) (lf 663631) (lf 10200973336) (lf 46730922074117)) (node (lf 53328528777233) (lf 53332555702301) (lf 15302312036) (lf 53328528777233)) (node (lf 130304007577741) (lf 57731273498697) (lf 125359358771296) (lf 130304007577741))) (node (node (lf 1368199) (lf 97926681115943859833552900) (lf 3277079) (lf 1368199)) (node (lf 1253401) (lf 6107603027) (lf 105563585773596) (lf 1253401)) (node (lf 106113677893777) (lf 69825498701855) (lf 13423370312) (lf 106113677893777)) (node (lf 16040583343) (lf 8389501035) (lf 16040583343) (lf 16040583343))) (node (node (lf 95118293082253) (lf 7896134315035445444742) (lf 3162443) (lf 95118293082253)) (node (lf 10537361555) (lf 52232641372183) (lf 13087637548) (lf 10537361555)) (node (lf 55528894341157) (lf 9445746397716005191888) (lf 13893173320) (lf 55528894341157)) (node (lf 3557187619) (lf 8523735143) (lf 3557187619) (lf 3557187619))) (node (node (lf 10805715085) (lf 12175328519692063703106) (lf 10470088732) (lf 10805715085)) (node (lf 6375858207) (lf 123709622493337) (lf 14227767348) (lf 6375858207)) (node (lf 127005875298467) (lf 127558718357668) (lf 15436734566) (lf 127005875298467)) (node (lf 1432213954964602910) (lf 679987) (lf 1432213954964602910) (lf 1432213954964602910)))) (node (node (node (lf 1597587) (lf 565315) (lf 3178761) (lf 1597587)) (node (lf 46732801122309) (lf 1712335) (lf 13087473688) (lf 46732801122309)) (node (lf 53330676293657) (lf 68725718491165) (lf 12885450816) (lf 53330676293657)) (node (lf 1062944631225090188) (lf 860261) (lf 126459138850916) (lf 1062944631225090188))) (node (node (lf 40133852274697) (lf 125907571875973) (lf 3178789) (lf 40133852274697)) (node (lf 17593863946248) (lf 1744981) (lf 13892812828) (lf 17593863946248)) (node (lf 123705863905425) (lf 105785658228184424664121374) (lf 14228676692) (lf 123705863905425)) (node (lf 4362477615) (lf 8389501029) (lf 4362477615) (lf 4362477615))) (node (node (lf 1216014783430770704) (lf 40136939708425) (lf 3342667) (lf 1216014783430770704)) (node (lf 88521223397517) (lf 51682885550102) (lf 117659287601196) (lf 88521223397517)) (node (lf 15369281699) (lf 6913040483) (lf 125357748158536) (lf 15369281699)) (node (lf 29140413874196) (lf 69826438291503) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 14027071633) (lf 5436448837) (lf 12886007872) (lf 14027071633)) (node (lf 14966579355) (lf 977398781112287384) (lf 15435874356) (lf 14966579355)) (node (lf 11879620745) (lf 495453140528414790) (lf 1695870) (lf 11879620745)) (node (lf 106115691372719) (lf 1024092) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 2483101701) (lf 1614019) (lf 3211535) (lf 2483101701)) (node (lf 1252017190694215698) (lf 1712209) (lf 123155503644696) (lf 1252017190694215698)) (node (lf 106113677910173) (lf 123709890928845) (lf 116561118134336) (lf 106113677910173)) (node (lf 4228259887) (lf 15638257893) (lf 15436071014) (lf 4228259887))) (node (node (lf 110510650499205) (lf 7822338331541218279556) (lf 3178801) (lf 110510650499205)) (node (lf 119307280507017) (lf 50583239688212) (lf 125354795368476) (lf 119307280507017)) (node (lf 8265006124671624741008) (lf 53332690051105) (lf 15033983072) (lf 8265006124671624741008)) (node (lf 11215908654132681342992) (lf 8389500973) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 1187857) (lf 468418346611163144) (lf 3211615) (lf 1187857)) (node (lf 990879889489084556) (lf 122060220711062) (lf 11543740460) (lf 990879889489084556)) (node (lf 15369281669) (lf 1876069) (lf 14227767375) (lf 15369281669)) (node (lf 12752183462) (lf 7449747505) (lf 12752183462) (lf 12752183462))) (node (node (lf 10335994003) (lf 7315497029) (lf 14228185172) (lf 10335994003)) (node (lf 1318945) (lf 53332555816989) (lf 1491011) (lf 1318945)) (node (lf 127555161342088) (lf 130857454854342) (lf 126458065109076) (lf 127555161342088)) (node (lf 1581121) (lf 8523726942) (lf 1581121) (lf 1581121)))) (node (node (node (lf 4630814725) (lf 55530236715013) (lf 3178773) (lf 4630814725)) (node (lf 100615985504407) (lf 53331750363153) (lf 10201579544) (lf 100615985504407)) (node (lf 123708011454623) (lf 53332690034775) (lf 126456722931776) (lf 123708011454623)) (node (lf 7449600047) (lf 7449976939) (lf 7449600047) (lf 7449600047))) (node (node (lf 110511187435657) (lf 12027664488512367419458) (lf 3342661) (lf 110511187435657)) (node (lf 972865490711134344) (lf 14497259716) (lf 11543150636) (lf 972865490711134344)) (node (lf 1351717) (lf 53332488618016) (lf 1015875) (lf 1351717)) (node (lf 12953460909) (lf 130307497500845) (lf 12953460909) (lf 12953460909))) (node (node (lf 5435957257) (lf 7969930299079227113608) (lf 3252619) (lf 5435957257)) (node (lf 4228128799) (lf 123709622509769) (lf 548916) (lf 4228128799)) (node (lf 11745419427) (lf 468429893160960036) (lf 15033172047) (lf 11745419427)) (node (lf 1564735) (lf 60480119504944) (lf 1564735) (lf 1564735))) (node (node (lf 46732801122323) (lf 13758931085) (lf 1106044) (lf 46732801122323)) (node (lf 53330676293663) (lf 53332555767885) (lf 1695926) (lf 53330676293663)) (node (lf 11745452195) (lf 130857387475110) (lf 125358687682646) (lf 11745452195)) (node (lf 35738289045536) (lf 2105536) (lf 35738289045536) (lf 35738289045536))))) (node (node (node (node (lf 1597573) (lf 140750441922720) (lf 3252619) (lf 1597573)) (node (lf 46732801155093) (lf 647239) (lf 12215058456) (lf 46732801155093)) (node (lf 53330676293661) (lf 68725987057693) (lf 15436529766) (lf 53330676293661)) (node (lf 792728653582860428) (lf 860263) (lf 126458870415456) (lf 792728653582860428))) (node (node (lf 1630343) (lf 125907840344261) (lf 3326231) (lf 1630343)) (node (lf 144128933447761928) (lf 5704933395) (lf 10469531676) (lf 144128933447761928)) (node (lf 123705863938193) (lf 69825364451415) (lf 1695811) (lf 123705863938193)) (node (lf 1450033) (lf 7315742765) (lf 1450033) (lf 1450033))) (node (node (lf 95118293049477) (lf 8486430125394151096454) (lf 3195211) (lf 95118293049477)) (node (lf 10671579283) (lf 51682885648454) (lf 109962706092076) (lf 10671579283)) (node (lf 55528894275589) (lf 8302034753247350751392) (lf 116561655005256) (lf 55528894275589)) (node (lf 3557187603) (lf 7449927727) (lf 3557187603) (lf 3557187603))) (node (node (lf 10805715081) (lf 1695949) (lf 11543830572) (lf 10805715081)) (node (lf 10805829783) (lf 119311307448473) (lf 14362001460) (lf 10805829783)) (node (lf 11879637157) (lf 129757741613220) (lf 1015887) (lf 11879637157)) (node (lf 12953575607) (lf 6577340466) (lf 12953575607) (lf 12953575607)))) (node (node (node (lf 1597603) (lf 581699) (lf 3211529) (lf 1597603)) (node (lf 83418980732527781374738436) (lf 1695943) (lf 109961363914776) (lf 83418980732527781374738436)) (node (lf 53330676293649) (lf 105180088500219139439820828) (lf 13087801408) (lf 53330676293649)) (node (lf 1062946280693858444) (lf 7047258185) (lf 15301836900) (lf 1062946280693858444))) (node (node (lf 1188989885118226436) (lf 125908377247941) (lf 3211559) (lf 1188989885118226436)) (node (lf 17593863929864) (lf 50583239802948) (lf 116558702215196) (lf 17593863929864)) (node (lf 123708011454617) (lf 123160269275294) (lf 14362001475) (lf 123708011454617)) (node (lf 4362477613) (lf 7315693645) (lf 4362477613) (lf 4362477613))) (node (node (lf 1433745) (lf 44535120437257) (lf 3178845) (lf 1433745)) (node (lf 121506840682637) (lf 122060287959238) (lf 123156845821996) (lf 121506840682637)) (node (lf 125905692565667) (lf 7181475939) (lf 126457259802696) (lf 125905692565667)) (node (lf 3557064724) (lf 16040706222) (lf 3557064724) (lf 3557064724))) (node (node (lf 1543675923) (lf 6241787981) (lf 1597575) (lf 1543675923)) (node (lf 12819095703) (lf 6376104027) (lf 1015860) (lf 12819095703)) (node (lf 96768164659336) (lf 495453140528414758) (lf 117661971955796) (lf 96768164659336)) (node (lf 106115691372703) (lf 8389492828) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 4630585349) (lf 1630403) (lf 3244303) (lf 4630585349)) (node (lf 1252047977422446610) (lf 53331750395977) (lf 125354526933016) (lf 1252047977422446610)) (node (lf 123705863954589) (lf 123709890928797) (lf 117660629778496) (lf 123705863954589)) (node (lf 7449485359) (lf 15638257865) (lf 1032316) (lf 7449485359))) (node (node (lf 10268778629) (lf 8412670172895966150788) (lf 3277119) (lf 10268778629)) (node (lf 87971199107208) (lf 121510599237829) (lf 126454307012636) (lf 87971199107208)) (node (lf 2617548835) (lf 53332622934096) (lf 15301640259) (lf 2617548835)) (node (lf 11879702701) (lf 7315497005) (lf 11879702701) (lf 11879702701))) (node (node (lf 3288473613) (lf 468418346611146760) (lf 3277151) (lf 3288473613)) (node (lf 120956816408716) (lf 123709622509781) (lf 11543756844) (lf 120956816408716)) (node (lf 125905692565637) (lf 59930162520101) (lf 14228774996) (lf 125905692565637)) (node (lf 12752183446) (lf 7315529777) (lf 12752183446) (lf 12752183446))) (node (node (lf 29138736029715) (lf 7315628109) (lf 14362402902) (lf 29138736029715)) (node (lf 18144022470681) (lf 68725718605909) (lf 1597622) (lf 18144022470681)) (node (lf 127555161325704) (lf 130857454854310) (lf 14228095060) (lf 127555161325704)) (node (lf 35738356162593) (lf 8523726910) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 13221601413) (lf 55531042021381) (lf 3227925) (lf 13221601413)) (node (lf 118209782161559) (lf 6510223377) (lf 94568469331996) (lf 118209782161559)) (node (lf 88521223381137) (lf 69825498701915) (lf 12885917760) (lf 88521223381137)) (node (lf 12819243183) (lf 7315742819) (lf 12819243183) (lf 12819243183))) (node (node (lf 13490069641) (lf 12027736546106405347394) (lf 3211591) (lf 13490069641)) (node (lf 118757994471560) (lf 14765695172) (lf 12215222316) (lf 118757994471560)) (node (lf 29140078338083) (lf 141302345474209) (lf 1597564) (lf 29140078338083)) (node (lf 11879686289) (lf 1957999) (lf 11879686289) (lf 11879686289))) (node (node (lf 3288604689) (lf 8560226109437932765320) (lf 3187075) (lf 3288604689)) (node (lf 6375612447) (lf 123709622509721) (lf 1597492) (lf 6375612447)) (node (lf 12282290339) (lf 129757943210180) (lf 15034081376) (lf 12282290339)) (node (lf 69823350956079) (lf 59380607877168) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 29139004497941) (lf 15906611405) (lf 1106046) (lf 29139004497941)) (node (lf 35736342732825) (lf 68725987057749) (lf 14228570196) (lf 35736342732825)) (node (lf 95669055742114) (lf 1908841) (lf 126458199326806) (lf 95669055742114)) (node (lf 4362469408) (lf 3162371) (lf 4362469408) (lf 4362469408))))) (node (node (node (node (lf 1204359) (lf 1153027620231053472) (lf 3285391) (lf 1204359)) (node (lf 29139004465157) (lf 778319) (lf 105563317338136) (lf 29139004465157)) (node (lf 35736342700049) (lf 68725718556749) (lf 1491068) (lf 35736342700049)) (node (lf 1062946280693907620) (lf 7047274569) (lf 15033401440) (lf 1062946280693907620))) (node (node (lf 1122313) (lf 125908377215173) (lf 3244315) (lf 1122313)) (node (lf 17593863946260) (lf 6107619411) (lf 13087506460) (lf 17593863946260)) (node (lf 123708011454621) (lf 69825364418591) (lf 1695939) (lf 123708011454621)) (node (lf 35737416622125) (lf 68726792478821) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 112711552966797) (lf 8486466157489704943750) (lf 3244363) (lf 112711552966797)) (node (lf 1286173) (lf 51682885648406) (lf 13892943916) (lf 1286173)) (node (lf 10773348923200854310916) (lf 9445746397716005191840) (lf 117661166649416) (lf 10773348923200854310916)) (node (lf 3557179428) (lf 8523735087) (lf 3557179428) (lf 3557179428))) (node (node (lf 11879456905) (lf 13826097346) (lf 1105972) (lf 11879456905)) (node (lf 12819112095) (lf 123709622395033) (lf 15033172020) (lf 12819112095)) (node (lf 11208532105) (lf 1062977070777794724) (lf 1695868) (lf 11208532105)) (node (lf 12953575599) (lf 8389492828) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 873787397950718084) (lf 680003) (lf 3227913) (lf 873787397950718084)) (node (lf 1237015) (lf 1827023) (lf 13892780056) (lf 1237015)) (node (lf 87046200935750735069642768) (lf 105181121531399715726917660) (lf 109964048269376) (lf 87046200935750735069642768)) (node (lf 1433647) (lf 860233) (lf 15301853284) (lf 1433647))) (node (node (lf 84122371432581) (lf 117111747289221) (lf 3227943) (lf 84122371432581)) (node (lf 88520954929289) (lf 50583239802900) (lf 117658213859356) (lf 88520954929289)) (node (lf 123708011454609) (lf 1843297) (lf 14362894422) (lf 123708011454609)) (node (lf 3288702993) (lf 7315693613) (lf 3288702993) (lf 3288702993))) (node (node (lf 1433759) (lf 468418346611163204) (lf 3195229) (lf 1433759)) (node (lf 990879889489084556) (lf 999917878962077846) (lf 125355869110316) (lf 990879889489084556)) (node (lf 11611185285) (lf 7181492323) (lf 13422788680) (lf 11611185285)) (node (lf 105015642742935) (lf 7449976937) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 5570207763) (lf 7315529805) (lf 13422878792) (lf 5570207763)) (node (lf 14966841503) (lf 1810525) (lf 1032244) (lf 14966841503)) (node (lf 127555161342116) (lf 468430992672604198) (lf 123159530176596) (lf 127555161342116)) (node (lf 12819292335) (lf 8389492828) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 2483200005) (lf 1613893) (lf 3260687) (lf 2483200005)) (node (lf 87421443301523) (lf 6510223437) (lf 126454038577176) (lf 87421443301523)) (node (lf 106113677910169) (lf 121510330736797) (lf 123158187999296) (lf 106113677910169)) (node (lf 4228243495) (lf 15638241481) (lf 4228243495) (lf 4228243495))) (node (node (lf 13490004101) (lf 1630279) (lf 3350935) (lf 13490004101)) (node (lf 118757994471574) (lf 120960776315076) (lf 10469998620) (lf 118757994471574)) (node (lf 3422855203) (lf 53332622934048) (lf 15302418532) (lf 3422855203)) (node (lf 106114751783085) (lf 68726792429613) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 2214731785) (lf 128107668906181) (lf 3342687) (lf 2214731785)) (node (lf 120957017759884) (lf 119311441764553) (lf 1490996) (lf 120957017759884)) (node (lf 1368103) (lf 59930162274341) (lf 14362001487) (lf 1368103)) (node (lf 12282282134) (lf 60480388137040) (lf 12282282134) (lf 12282282134))) (node (node (lf 46730922074131) (lf 15906513101) (lf 15033491552) (lf 46730922074131)) (node (lf 35736342749213) (lf 51133398294557) (lf 13423263816) (lf 35736342749213)) (node (lf 11745468587) (lf 1071984270166769830) (lf 14228111444) (lf 11745468587)) (node (lf 4362584112) (lf 8523595838) (lf 4362584112) (lf 4362584112)))) (node (node (node (lf 882795696314450053) (lf 97926090784102505085681668) (lf 3211543) (lf 882795696314450053)) (node (lf 118209782145171) (lf 1008921229322190992) (lf 10469408796) (lf 118209782145171)) (node (lf 106113677893785) (lf 69825498701911) (lf 12885934144) (lf 106113677893785)) (node (lf 16040468655) (lf 1941613) (lf 16040468655) (lf 16040468655))) (node (node (lf 13490135177) (lf 12027736550504854511682) (lf 3227975) (lf 13490135177)) (node (lf 1270064574955216914) (lf 120960776315076) (lf 105564659515436) (lf 1270064574955216914)) (node (lf 55528894275619) (lf 123709622460577) (lf 1032259) (lf 55528894275619)) (node (lf 106114751766673) (lf 7449960551) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 5436088337) (lf 8560262138234951729288) (lf 3219847) (lf 5436088337)) (node (lf 4228112407) (lf 119311441666201) (lf 13422362676) (lf 4228112407)) (node (lf 12282355879) (lf 129757943210148) (lf 15302516836) (lf 12282355879)) (node (lf 69823350956063) (lf 811091) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 46731190542357) (lf 8707854109071898083468) (lf 85772107743256) (lf 46731190542357)) (node (lf 53328528777241) (lf 53332555767837) (lf 14362787926) (lf 53328528777241)) (node (lf 59926672416805) (lf 7047274597) (lf 14362312790) (lf 59926672416805)) (node (lf 141300197744817) (lf 3187075) (lf 141300197744817) (lf 141300197744817))))))
set_option maxRecDepth 524288 in
private def p2477832 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeb4223435987860fca1a6c3a1069a0d622efc209040a07b421945238a22148a2a0c323012914f60ee81df082914ae270852a8a6f042c07e84b088e313ec0068005001611c2299c5d309fd0a5614d82950a5f0c7419185ac89eb001427a42a5854a0aba295c00d001600142334523801a002c002846e8a1b0a5c2d644f580160034227441988aa0ca211fc285083208fa202c5310ab6101226ec1ab074616b2261c1790292057409c40978132025c05a85cf00720142253c1e5091706ec10042798386071420141bf84fa09e415e41b7836e06fc0f44097812e031403941e983d2014406081d888f315540bc80050016119223ac2130579003e23b800e88e711ec286446188c2122a238c46909e911be23584dc88cf119c261446588e614aa231c475094d117e231845e88bb11e422e445b88fa116a227c465089d10de237843688db0a342ef426788e2099a10ac0250429091e146824684870a341214245851a091211fc285047d08f6142823c84770a1411d423f841a08fa11ec20d047908ee106823a84cf11b4133400d801a099a002c00504cd002e0058266801f14cc007450d8a7a003a245c48b001d13d627a800e89bb143400744c389ba003a253c52f001d117e253800e88bb14dc007445b8a82003a227c4c3001d10de291800e842b085400742138426003a218c4370861109621b8424885f116c217442188b6108220ec45b083910fe22d843e888b117c222440188be1002208c45f089d012e22e84110095105620a804a8bc7084430d436187260d822f0c3810bc9177e10a85e08443082c1104329850e0ca2195c2870655088e1058222843f082c10f44438522110a119c21304650a7e145829e865b0a3c19643cd85220f32123c215048d090e10a8242848b085412245d9851e177a2e8c28f0516174221ac3c30bb101a6034864b0c4e16a42504417882e012a000c0010bc6107a0f0c43503c1189e313864b00d1189e27d86268803100400046278c7a13d432a45e9806205b22e8c3450ab916961e183f48a4f0bf41f340e7865e0fe2034c52701ce13c4235851100d2174407285ba833b01a40ce45278a4e189a2cdc2fd07d5149e28685110c7a11ac073865101a603040e5c1bd0ba1039e0738527090e16a42518659010a11ac288850d0b4a0bf428b859b02ee076406580c3030a06242f4813b073e072c28c461587c20d622d2c527090e16a425185110a1a185409d85a50ca5039e32c80e70a4e121c2d484a309e211ac28881ef00a2166c031851705fa185409d86428cb31444286863d0b5219542514657813e075232ac65101ad0ff6000814707fa117421545278a4e189e2d484a28a4f13c423585110c7a189c29341cb87160d641f081ca8ca717bc1334651808e099a327c0350175193604e82ce8c97079410046498042008c0e84615810a1852293c5c903de149a323c0390179191619383250b5910a6025841108ba10a201dc03b017911661ff8438886b10d4025441788b2105a321c5a5031919060a781748c7f0e7c1b3436182a20d8231ec2ef07d518ee04785dc8b9307540e9809b0b9118e601f80bc83d707b40f580508c6f07042da46358112181a319c2a1059118c604286128c5f05240bc81848c5b05e409c462b807a05ca314c2a706360b12313c043023a035a312c45d07fa0002207c45b081d188e04486138c260722225c30507d5098e22582628c4302140e445bb83ae07540d085ba8c3f0214056461d827605b230dc34f06a2167a30cc2fd055d185e14c82548c2b072c309c3e3055d184611c836e886706fc0db8050836706cc219804a8c1f03fc19d44138826012a306c23906960daa305c09d0171182608281fc8c0f0a84157460585320cea223c44704c5180e07e81f88c030a8415645ff810a042c05345fd83b6074a2fdc09f03ad17e604282b08bef02740ea45f5835a07f22f9c0af02d917c60ae81d288a308b41b2444988a2101e1318407089117be023818c872302740eb424184820e441bc45ed810a07320f1c04b03c610d620b8459086917ae1d583e88837000404683fd08ba106a2f4c155029a003a2f3c0f303f1110e034819f00a10ffe1ff844304c517961a583588bc7117c20045e1848e0e5412145df81d60cb22eec2a1058d176e0e483e3056117661a5836c8baf0f0c1eb45d5818601ca222c44504c5149e0f88050846b149c11a45b783e2075211ac5b7072e08d2132c2e504c907a60f381e88ba70c7c1fb45d1836a01422e7c15f03de07422e6c2fd0675172e0f281d48b93057c02845c7829605c22dfc16102e1099617382df0b7e15ba11ac26505160a3411a825a876f0edc1f44363844e0d8a2e2c15d03ad170e0ae816c8b83003c109821504bd16fe2d9857883d307a402845b982be16e22dec15d03a106760ce85bb81ce01422dcc1eb03a116de145828d04c116d60dc80508b670a8415845b185ca02e2295c52b001d16be1e283bf0b5b012c131841308be11122d5c39306e916a618483ea88830a8418482ae8817012c016841108ba102a20cc4410813012c20484188b4f04ec0e345a5873e0fb22d1c10b03f1168608281f8880b0004025840108be104a201c001080a100a2cfc00104c6100c22d84468b3b02240e4443388221174219459b824a04540284599852e0c0c19d42b7844e0ada2cbc1ad03ed) (q (ReplayFast.packedGroup 6 0xa3c08f83f90a6600dc096863d068a0b74173855c806f138419e8555023e0fe40528341006e1564150853305020e5c24784510a220a3414580850bf2085c12e80270152023c27d81e503a205a410040a58a660a041cb828d0516096410b833d0aaa00dc2ac82a1091e17e42704037851a14cc1458281006e123c19e8555023e0fe42288511051e0b6c1678235011e009c2af80f3024e029403f84aa85030cf42aa8533023e0fe419785250502150c333829105d60b041f582f506ee158c2d2835901c60ca4229867f08890a46247833d0aaa047c1fc84510a22157c09384ab00fe0c2414886070ab10a462af8533051a0a3c14882cf011e0acc2b1839306e5157e08f859d07f10ace1e1848f067a15541c7811f07f2114428880f3024e12ac03f830905660abc05283df04960daa19ec11f07f2157c2e8833d0571174608f83f90abe1676197863d0ba1157e299811f07f20b54170855d8ab2150c33e862e839706ec034411f89c21144288811f07c213ec0f281d302ae05842b183850d55047e0e5863d0b3a12ac08f855f091d047e0e584510a220a2c147811f0692166c2ae455f8c42072e2aa862d0ab217ac2af84510a220a3414781cb0c8a0b342ae82d70a860a641bb8563078616941ed81db034a080a316c62d0cfa150c1e1828b051e17342ae82e10c7a0d0a33ec3c3070a08e436383710b4a023c0ab81db03a213ea322c28d05220df41c283730ac518be2b1837787260ddc0b084fa8c1b08e416244518ad618bc0ef81dd09f618342b183e90ad60ec41d184510a4a0a041ac81fd07d60bb426e445183e6149414080f308a21574086868d0b5918be2b585a50c5b158c27d860d851a05841bc85338bd6157a228c28b051e0fec31e834887bb0ec418583ee854b0a940e643cd811e0b2a13ec09903ad076603085ac83970a3414782d5059905e60d28178833b053c1ee418b8436106a0bcc1db03ed03b607681ef00a10026006800902f214cc0ec862f033a05240e5818b018209f20ecc1790a6611440ec427d84fa034a0cfc19f07990006000867888a303040e5c009039618ba13fc31704fd05360a683bb08a114ce023800c885314cc28042a5810e09e203bc0770549079e0f381d887bb01140c6419b87ee066c1f9418582ee0612087c429021d025e0a4862c800f001c04b423b841a08ea1bbc28d05220dda14ec1b10cf9012e143804a85130a241ee41958c86065214ac28705290a0e141829c86370a1c18d45e9850e1912297c2870a5d09de0a9827684770a1c11d421f8416087a2ddc6b90b7513d61c986ae86ff0dfc30644c7837a17a201bc397006d0a7e1cb829e88db131c27a4025804a11b2123c025048d091601282448577089c15d435b85320e1c127421b843605141ad408d802e0232363c3870472143628682c884ef0e5c115803704ee0d9a0e0c16106f100f60e0803c8d3b021434e46c583ca074a2f4c14f0bd108ee18f831d04751b0e1cb835c86f30e4c1bc4243804a090a0f7c15f03de074a360c3c30b99197e32f82d28d7f027c16946bd85360ce2308c0c301a90e0e1c1834b0c21095614d825481db075c07681d28d7703bc16945e1875e050c2f046b98042008c0eb46b3860a0fba320c1bd00621902335c66b059100de01b822b04b907a61d983e882fb07940e9815f02ba1acc0dd81c102fa07a21e5c1dd07960fd214fc03702a605d213bc277053d1ade1cf83e88d6b14540d684ca8d67088c100403d807a05d2358c081005202b20b1c16303ad019e0b7806702e11abe0a9814b042a0de2356c1430c290bce179831d066d0cd614c83348d570f0c1b645b1813216c2354c09d05b20b42353c2f907d5087e3128439043d1a9617f86228d47026c05d46a1817a039405c419583260cec19b806101c610520c8c19503220db234fc16103a51a7610c82b08d3700fc0ba4695827e051413c869480f301e40e44699838e0f841ad4697827e100a34ac1c900f21002111c1230226014202dc0150445015e02d805706711a4e1f0836c8d2304d40e343a987520fa226ec1b107621372347c23905950cae229832a8d1b0bc41f543e786020f9a13ac3eb07d209d417884468d1703cc05a431b86420c6c2d64689839a071c04082788d0f104c20a840104f201d40e446158c2a071a342c06b04b51a0e19283588d0307740ef85ac8cff0e8c1f4467d89ba0fa22ebc299070e175a33dc15706e119e603680928cef0e1c11c8252886b0dfc21a460d8786183233ac299067119ce0d881fc8ce30a8416243ad83ba06ac0fd43a187420eb2336c21b04f114361ef836a853b0a7428645b58ce219b40f581130b6a080a338c12303820822337c0fb03f110fe07980bc847708ec21f84468b9b0c7c1f945af853a04242e643dd87ba0f6414e82970b5d19b60f582048cd70f7c1b74669808a035a224c10703f90c36224830c8ccf0c1c1f3c3b107cd1996107820b0559198e022801e81ff03fc05346618ace0034002800b08e5197e18c83f68cbb09e4223465b81be029a144c28305120f6a32cc26d04d60aca321c283050e0ce22d9c2af04e20ac2025c6430096105c226845506520a842d982af04e20c3a32ac01b080210b2329c64306511946107820b056103e607c80e1014d190e15182ed055d189e18f80948c37036c06e83f68bcb0a2414383f2875b) (ReplayFast.packedGroup 6 0x100c20284270b6a02fc0fe80550191031e008837d0702160c1bd822b001d004606385170ab6028c008800f098613340c881db0be106460fc81f700ba069c0874011818e14c4008819103ba0fc4115858306960f941b681c3038a0a12115c22b008209da0c8c55b03f207dc0d2805d053e043c2c1834b0321066e2bc8549071208e41e1850c82eb16140cd857908ee14c42ad823f05ca00fc2b780b5054203cc2e781a10962022431181f903fa09940e481cd0b660bdc0ed81a500360f8413c813b03a205d4223815706fa0f241b641a188ce068211fc5790a62156c2a48389047208fc2588079050e0c941938295060607e40fb80f3020202d4013825304a209ac00d85e306de064409a84048607076c1f8867b03a10bce0f885bc852b01e40e681c7010e0f840e183cb06de0a16200842d02b108fe23b818a83370b7c12285c50a86003c01a80b501e6174a081c0970206066c18c831f0a2a027416f824505a5066e08180970a36066c047809d0a2a08fc28982e50d1e143a11fc5dd0a29066e08184d9012e146c14284a30336145411f851305ca143c1c48239050f0b141ef83f706e60dba11fc23f0a290a16081846b0315066e2e8819a83b300d42ae41a1822201420cdc09705be091432f418b88ce173c0ec81f100a1040e0c5809701460a540d0808f013a0234143831d06460c7c2bf852d07d20fac19984dd03f9023608180c7011a13ac26f868f09c902361a6808d0ac216441f583f307d2024c0cd859c811b0d3417982c705960f8c154828504720fcc2a783c904ea071c0e4841d01190bce2ab857f0a8e0fac1f983cb01260c0417883c90b5a043435e429585be0b942b686c10ae506860c58097048a0684146831f052a15fc1f5833303f2076c0ec428d851a0d642c8844b09690a360ec81db07ed076623385b701a906860d085d48207040c2ec854c82070d3408182c705960a9c142831b07ee0fcc1e5810503be0f240fe8339051a0762081c547095e0414081809303f207741794295863e0c7414385d50afa13942968547095e0e24082807903f2076c0ee83f103a2055c1b683e1069e072414a808706760c0c2f145d9896a041433a42f3851a190c257840905e60fcc1e482628bab0b6425681050ba707e42e8c1db0bed119e01c846688f7166c2c8418b83160b7c2e585d1063e18ec23d45d18b3615fa2e5c5630d4a16ee2cd84ec88f711ec01f85cf0abb02d4255c111095511ee2cd847a898f07bc0284467823a02d217fc1a503ed035632480d503a1062e15582e9013a07540eb815d03b6025c122854308ce062c17f44a98bce02d2233c2ab05d209140d0c09d0d7207540eb855d034202d401c86bb00a1117e256844b0ae90d36106820f0a5a0c7c162431b896a08e425442ff88be119c35284648503068c012423f85fe18d207dc5670a29025e04b851f0b7605840e981db0a2a174c28b409782c203ec273855b0a62025c25881d703a602cc0ed81f903ee06940d5816d0b6a04ec152409781f611dc0b0855903a600dc0ed8597099a025c263800e831707e401a868a81f708fc07d84ef093e04140b081d7013a139418f818b05ca0a020c5c67509bd03ee0b080fb0b8e090c1bc818b0a7e12e42c085510b1e04141c681fd03f2166433a8235035606940ed831b0a220d34059861c831705840c581050b9317f40fc423f847e13bc2dd856709c90a0614084e28b7705841c84281863e0a042ee423f818e062c23e81610ab2074c01b81db0b2e135404b85ba81f7027411f851101f613ea0c5c5c7012608fc17482ab0315159e0b085fd0ba5062e0b085c704860de405181d703a602cc0ed80e503ee159c0d2816d0276071c0e683e1038607142e98547031615ea2e3c161007e0e540b981a50bfa07da11fc16106d20b0404e82df0bf614440b181db03ee07e4079810d016a009c01a823f086d16ee263845a8207040c35e45b581ee040420a4079838a01e22cec2f106021492049c1df0cdd01c633c809300e207222b5c31f0ce1159e2e9852c8ac7166c25b42a5854a071a292c39b0a49157e0228464847f0e3c14c81ab047d157605885548ab302642ea4555823a0aca2a1c09f00e6176435f4533807e02e210cc2190c2d1386002800d09c1149611a85ac847f08fc129451182c2074208bc129022e014227dc1db03f11386005846089570474028437b82ba171a020c1530082007a017c02f01790dd60b081d682fb00d405c402586f600941ba402382fa008c362448f804e0942138c5eb0b0504ce138824e81cb0e3c1c5854a81ab057c028406381a2035407280630265099e002800b001a118a116c00b000a00340074213846208b4133800b001a084a228c22d07760d9a148c317052111260a884d08867037c055437783261a1a1b9c15701db076c0e84037806e03b2004c03700110d1601b863682fb00dc0be4341806e16d2111c03704450cf601b85de800b00dc002400b806e002a003c037000d0b6e01b8432836f00dc0db400d806e00320f5c03703d50b3e01b85c8856700dc2dd4051806e0142148c22f057d0a3e04785ca851b0cdc1368338851712dc18b86608503023c0eb425d821617d209bc6210bda0f8c09b82b100361a1c12cc1b1089107ee0d881fa846b04343394037806e159a08fc2ff0c09029614c83da806f15ac22885110516))) (q (ReplayFast.packedGroup 6 0xd7a038c1dd03be076c0d083eb05ea0fa433f8667002a0cbc2f281fb04c6111408e8425087a114c1c783cf00e208f41f98633065107ee34f8538823b076c1f483ab03ba077c0d085e507d60bd433f866704c60a74340842503fa017c03883db077a0fc42ee811d0bee1a7c2be411d892e047424a41a187d60bd433383c3070a06442f2829d0341069e15081c9039a0f840e181c506da056432a82b080a7014c0a34107820e07ea029c05309b6199c2f281df07d619fc0d382f503fa041c3404053828e076c0ee81df0b52135c1f582f50cce179402984db0539014e2f28015065e07f408780530906084632482ce80970fd41fb83c70095069e1f4818509b9068600a832f07860e140fe85a9004f009c1ed405d83ee07e40d881ab00b9066e2178158832b115c1944191841a08441b54187854218320c2c2f507d500560c281f30556005427340638186018c039418583e60aac00a85ba803b00741194015802a145c02a851282e3065c1b6415d82ae10d20aac3eb03920bd432e414787ea07dc1e883e8804b0bec14b833a802b000400a84910ade14a42a98575021607f422f81a50126168c1f48025073e05fc09d84c9030e17bc23c401580020054249855b0a62161c042813d83920fac1f181c3038a0bd418381cd0bf20fa400d835704f21894223842b0752051a00ac13d0b36021429d801505f6184a09ec59b093104760b085aa80af071408e404980b2004c34340258216071c0e6868903860714040853d08020164012841f0c4e02aa00ac10b0c3e18842ff804907c6070c0e285f9002a1004312841f08720884126824b067215ac2a0404987c6070c0e2869d0bf20874200840d083e00b4024862700ad04c6107820b0a5217e424440d5827618fa008c03504620352000c0110002142202ec0f7023d004600880010a01004600084f100220004098805d0a0d04c616c84f309f2141c27f83eb08520c0417881df03ba173429283e8823f104c20a86950549004600084fd0002004208ec07b0391040e0da8184812f09e409e81c680bb18f415c404f84260af2013c05f021d009602e80968023166c28340018022147c2c4811d0972041400081610b910006008851f009e009c08e84b90b12164c0008111048e00fc277847d017202f43508099026201ac130825b020608a426a802508b500062c98551048a1aa42c084ef020a0e240fc823900f2182429f8001011e0b241f183df057207240e3836f05de021c09a8403032903ee0e181c50835009e0088577002213bc0088589009e047c0b0817101f6009c01f855104860de42c7838d043103ee008804f023e05c42c080fb0b11047e00885890d4a12e423e8569009e028c2c981110b020a8408f8027007e15441c48239058a18cc1298321011e0cc414d82af0cf202dc21181a1031e105a08fc011009e1624088858101f703ec17e859481f70a843008217017202f404780f305920cec11b82490526096c2a840d582aa198a046c105023d00960ae80d48023013c012801102e202340b08517087e1722046c16108ee00d401c81d70132026c0078051050217c2008c02509ce161c28b804f002215bc1f582ef0b0a04442bc82bf042e02342a4822704e102361c48239091e03ea008c5850a2e0f2c1f584770ab6013c18484b1022215e412382a1011a0c9c0c880110a91064619380a3071208e407d8633004e023c03882530606108c0fc805f082d03ee0ba8239071203ec047850d07e210fc0fc40fb8606179c05d40118022066c2c14011870200fc0c88010811b05d42ee8549011e14ca012c04f004a03ec28d804f02221b0428a4025809e02340b8856702c215fc1f585c906660fcc1de8024811b013c0d3811d0b96028c11f831f04a200fc146808f0119094611f831f0b9a02f407981fd07a60ce211fc57f089612ba08ec04f0d7208fc04d811d0072131a08ec23f013602f408e84c6847f155405b40fb82e203ea115c161072613d42df417182c202740b885fb0b8a05f410a421f807e089c1cb825e834f013c088419b807e06441cb837b0b820444123822a8323026405c418b863e05d61c4823902e902961e180a482eb0f341434171813a0b42088c09d017202dc03282b2819309cc10f409780c20ce202ac59b0a39013e02a84ef00aa147c2c48097009e16042c980c90aee0b942a880010b2615dc1728551047218a41c4808f01660b2c164850d06420f8c1ef836f02ae169c2c9855104720e242b4853f02da05c40d2839905320a241ad83bf06a619dc139845900b5000611c83890a7e028c08884b9020a01e40fc81db03a2055c1b783e107be0d440e482c50592021c1908000822311f40c5406d855201b416440c980aa147c2c48097009e091c2c982ab0d4a0ba406484b882070e5c2f0858e81ab05240b681b5037a0142064c51f007e032404c80d508b617c40ed84c30b2e135206ac09b007e11f4115858f01aa178426a8641029e01440af817081ab095c2f084d5029e198a064c467016a03cc08880c8809f0b6416f8577048a162427786a5097202742e2847d0a86119c22d803503b202d402780f3019313ec06a40c78bd20d6205fc15f02d9015608185170a62156c04b858509ce05d4047809d013202cc123857903360b942b782a10bba0c9419380c70962022403c81c9039a09940e1801b0796) (q (ReplayFast.packedGroup 6 0x5a409e81b9001d05a60b481a302be0bc20e7c1cf04010bc608b812902f602da0ffc03903d608020d1c1ff034605b20b4c18905e209ac0ff809b02d202d2178c189040207ac01c816d039e02d20c5c463086e062c22d42518472083c1ef82c8834700e40f5800f040100860e0812f04b6094412f82430072068c010413782aa078a037c38d07d20e9c09b806f04e90ba61d4814105b90b9e095811982320142119c03f046605dc122812e85c70a5431c41b98372045a165c03f05ca02f2115c2cb0831069e1658454826f0fa41d381c70d3219b413a410782c21b1200dc01b07d1020629f867f0101006e1ce839b0249006600d80190399015e09b8057020d04be1288099045504961c4823906d5046e092805081b7046c097805081a30c44167844c80df069c1aa81c507ca01bc0e440c38012034406b80c30abd012606d80488027036c009413781b604da170c0db0741012e06d804a843b036c10e42dd81b6167a02ec0db00b90b6e06d8680823f036c08f41e181b607820d9c0db036509d606d827485b3036c34342d581b614f2168c0db06190b3e06d83fe8597036c20342c581b61112131c0db04c50afe06d8408856b036c22342b181b61052153c0db09b9078e06d81e2854b036c20542a3844a1b0a12dc16104b50a76240815b097d01ae14f806b0539086614d82b8839707cc0e5404d809a0862150c32f065900061a48000853f0d1c000429d86860002095c12b000104be0978000822b045400041198232000208dc11b000104b6096800085370b54000429785ba000214ac2e7000108be19f800083eb0c4c00041d9862a0002090c121000104960928000837b0b8c0004127824e00020dbc2e1000101d60a8807483030b9415d40db8bca15a2040c10b03fa00b41f783d5067500b611a82f10602042c32181fd0b46004c13a81f5053a0204207802d01b5037e3308317045e0af2031c1bd036a0142007c11702be17cc2dc40018a02000428b8181037607941fc8202800307cc00780010925003e00785830bd6161a007c0df02b615bc05181f303020024031800f0462076415e40df8b0e14dc25884e700fa14c42ad80a707d607f40fc86a70616037c14e41298252191a0c0c4cd03d2161a069c1b704ee060406080d2842307ac108428d846608f4354422d875e08b20ffc1ff04d60a2604d81d0840b0f0c1c282390cf603b20bdc09b00a105c61e28170826305ec098413d827a08120c4c13d0311032e09e80ca81a704f40694219827a0862143c13d09550a0609e8474822f04f408b427f827a0d0213dc13d067909de09e82da836f04f40db41eb827a07aa138c13d0885014609e805084d704f41a24265845e09fa130c3230c360cda07fc07d01fd047609e847302b611941f582ef08e903b61e186c7011e03b42d24075823a01d20fdc36903f5097e34f80748383070403a422b845601d212dc5ab00e9095e288807484a30dd403a424d89ea01d2125c36100e90906120807482c3058403a4249872601d2123c39500e909161b48246847b0da412242078376081a111c38b07b504f635c846880eb14142c880750b0a088c28d813d025a0fa41d984a709a1088e0f9824a827b04f41248590827b15cc2c8849709d602142b085390279087e15a80bc80eb164403a823c83eb06ac0fa86050cea0bc407185ac80eb11ec2b980750b21079e0a585c28313045c05885b882ef0b9410f408b8116176c00d81cc8197088c0f3817701960622104c2d9057103e604080f8802707240e181cd0216029c05681f903fa037c02c801306ed0816104820503da0d12125c5910a36164c00a8573049301d411ec5eb0b15034e0f380d280eb084c1f4839f076611241b2404981fa01f430181c903fa077c0ee81c3039a0124056405380ea014a119c03f05b2182a09bc3a9026e0614223404b8cfe1a9c1ee85ad053a012a116c38b0d5904261f081c881570eec291402b805604240554221802a124206cc3bf01b1087635381f703f203dc14e41e7844605dc0f342198256045c000420f84720e241b740db81b610ca105c20d041e0b220fdc20d041614841ad853883b30c5c11641a7828a1a5a0d0c07f0881056e00a815b0b29058e1c2836c82b700542778015010a14fc2b4813c82ab036c32d41398766149a09bc30707720fba098c15b0271043e30880470015007613d801c820f025c080c08b01f305040e64097812e100a013c0f9004e17ac2ba40f9804e15c206ec2f505460aba06cc34f06d5022617682a7058901ee1cb836280e30f0c1c3836a80c7018c020c317001500de35c80368007000c0ec403180620102029c1c50391008601080a100a1012e08081fc802b00541978053004e01c4042807b020e180c1fb80f9009501ee2b2853b03ba077c042813680e3014c276402780a613b42838565004e16942c884990a760054197816103ee07e42e381b1035603cc038857f048607042c6805d021e037406c85dc80e30b7404e85fb02c6193c23940278932159429d81db0a0e17dc2bf869f0b2213b41c283c30542077c0ee8015065e069c045807b0112009c0d8853d04f2100c1a883e4804f009c0fe4053828e014c1558071014602140e483eb07c60c1c2f285ed02620ac433f801b02a901c60ef81dd00a601c41f481e903420e7c1d584bd0a0a140c0a8811d8726) (ReplayFast.packedGroup 6 0x2de17380bd016e00e40bd40e1824e009204bc05301f2025a044c08905a209b40994025896e00942f584b2804b009425684b700ef0fac177804e802f046400b4025804a128403b81070945009601284a300ef005425c402d852a00fc0f782e70d4600b4028401f81c2007a012c49f096e129402b84b7094a03b4079815908fe12e40ae80db05fa0cdc3028527070a009403b83a30475057625b80ed02b211fc04280f3014e023c2dc84a082b3158c096411d87be05c204bc3a9012e09d205dc49902b615d2002c00d0009002e27884fd02b61212002c00b000a047423040178176005a05cc0b9002d02fe05f80168187030c00b410f821e005a008c011002d018e031801680eb01d400b41578496005a0a9c207002d05463348016815702ac00b41038206005a0a7c19d002d053622880168013002400b414b829a005a0a4c27b002d04fe2458016826309dc00b412b8986005a034c069002d04a62f780168087010c00b411b8306005a022c045002d04660dd8016808f011c00b41118776005a086c18d002d03de0a7801681df052400b40ed8396005a074c00309e1034e0498486819707ac101406580ca097a049c4990196122434683eb01260fa4153830103ee07f4086833305b60e6c1f940cb8932032c00b822107d60fa4177839f01ba034c23f84e10012043c023846101ae0a44117826481bb07740a340d38912126406981f903be012a069c499091203dc02540cb83d21262064c1b7056d03161f485a507620e8c0ee81df00960d641f582ed05a102ee1cb81510d3502e631e852701a60e7c065806880b7094c02d824e816b054400b40b387660f62041c0dd034e194a03bc0770786029406c836b0b4a0dc41ef8351032e098415782ad0506020c1eb827305b9000618c8293000102c614d82cc814b0c741f9409d822a046a04dc5a506da065c0264099876a0f5a030c3050c1d009e0ad8026802f005c25e403b87b201841eb402d852a00ea00bc4bb005a079400b406582c2091c032406d87b20f5c0c9806180c206ca016c02d09a9019e12f815d03a500b600b800f0902097c0e983850786055c011849d00fa04241b6401789a6005c2f584ce802f12fc26a8017053a132424084bb0982084c269846d04d200b412481bf06b900b61f485a50746077c0ee804b06b20fac176802d05a10136029828503861a4200bc06702ae000c1608017099e017c12284bf070a135400a83c306b213241b882c302ee0132033c017099e017c00184d500ce0e5c07684c480cf005c267827d006e00e4033837b02a6113a02fc24902c209f401b824d00cd005e25f8017098a00fc02f8161048e097c0bc817280bf005c262803f06a6028c25f84bb0702135401382ab02ba10d41e18019027604fc0b681a503fa07dc111805f03ba066c16a4019838e1a6430a81c3038a006406440178976000c1c684c1002e0f841f181c3038a086c201806d02c202640eb813b011e135430a82c7064a0b82036c3830252049200bc4bb000613040e481c7002e04ec09f809906960e0c11c812500da04a204cc4bf02c2097c01b81db00720bfc0b6409184720224164860d058a0244195406583da07ac135862a805f0b941148685005d01360018251015d00d60ac843104c5001e00384e90bd613b200fc2c50655001e27780030582005427182330486137c10281c08007000c04e804d05be007c11e81610b8a17ec0038214803f007c001809d05a603bc1508030800f00d400f81db0952001a026c01f009a03cc27d8006809b007c001809d017600fc01c839102be058402680508063007c001809d052e0e440af816100620acc0288169009b03bc11e864c806300e409580ba803f17dc0014007800602742e2800f003e11bc2fd86570222058416f823d000d007e04e8035016a0134159400782220a5c04e80730d7e03a41504003801e14542c08007095e007c2bd81650466090c2a381c1070a1564001809b0062118c0a5813100a20a1c01c816b03ce06f40d280a4806308c40188188803f007c00384af001e14542c080a306a6009c03284cb076e15fa032c5590012118c1488266803f001c257800f0a2a16040518353004e13940018559016202cc11684cb0012118c022814f0cd2087c00f4007801e14542c08165000e01940de40038b9e000c0de80b9016e00e408c4003847e173c2ac846700060144179846280cb112c2bf400782ce026400380b900ca03120b3c167013605f42318035017a01340c4c1ef00a105f600784c302fa1ad40fe417d81e605ae05e81ef007201420b3c1670b7a076c0fc80f3016d059e0be846282cb00542b640878472082c16483e305520724043866b0a1a0b240cc828507c61a42094c1990509045e107838306a20ff2062c0c500e5022e0e1808b07f902be05780c7813201cc003804d018b03142e78050815f02bc2a840bf836a02fa057c00f0a1e00542a2828d0a8e02bc21b8035018e013401b815f0d820462063c0bd0d8206f2057c00f0a1e00542a2828d0a8e0f0c2908385098613142cb81ad03ba0f6c0fe83d904de017c1d280c6801f003c08b816b02ce02bc0ff4117822e04a410841178312045c0e8826b0c95045e007815f02ca045c0e781a283a307b414441b9825a0b8a0d1c5b9022e02d20b3c00f02ce00e40f581d082d300fc14a80ba801f)))) (q (q (ReplayFast.packedGroup 6 0x1472039c09f0d7e028c03940b581760af2056c10701a50246048850680eb0e7c03a4019815a0062010c0210031008e0118018810f02d400c4017802e006202dc08700b503760ab801880eb01d400c40db8576006206bc25b003103560978018819f060400c40cd85460062065c249003103260e08018818f0adc00c40c584820062027c04f003102ae05580188187084c00c40c18296006205fc363003102f60888018817708c400c40b986ba006205bc35f003102ce1b38018814f089400c409d844e0062049c3970031001e26b84ed013a13640038092814703ac150409383d2024c26c409d820e135a049c019017201d2048c019049202741f4408786a60062028c1e500a101ee024850680e300b42d4851c8083070c0e285a5032e0a1200cc04100320042028c13f00f601c40488050807301ec01c4079801e13f2021c08f04ad01062f5858d0086112c0204067820a1acc19d83d503f901062c68503008207a4024c1e5027e07bc06d40418092019c28184e90a32002424a8011008200fc04340678a06163427480430a6a152c0338519001e125403e83eb00f2072418582f90386073417481e507fa04fc07986b08123057c0e940878b620a5404380bf016d021e07780f708b9019e281858d09d2152c00484950006010c29a80e507ba08740ed825f03aa023c04340438b1a07a40338043002216342748009092a14d428180030b9a0f041f5868d028e0c0411a82da811b076c09f406780ce039c02140678a320174281404389d2010c0048495014e0234021c51901c204fc033857101f214640708503008607aa033c51901c2019a046c1f300820042033c58d01da13a2021c043012101961c283c3016501760a4807b00e204c4065403980e2014201bc51500121392013c4ed0a9e0a64283802f0a3a00240468235020a18242d08499067206ac071853b023e0afc21d85750532009c302859905de016c10482390afd00be0078499051e03fa013c38f0a9e0e2c2c68385004e126427680090a3a01942834027807e04bc28340198a0e163400c851d03ca019a00cc0270b1a13b400484990716141c00182c1006e024c1a58245003205d41f8812480330aac2a7801905ca00fc09d81430b6202fc09584730d4200bc028403789da002424c853b0716141c155800303f203cc01b837f0596153a01bc1f7034a00240b08037007205b409d805d038e028c00c83e10435024e0ed825f0a0d017e049815b00bd00160028522815b02d40a6852a814f06f407c82b8813b0e7c1d980b506bd00d61d88034811707c402280f080d70a7c035808300a10096067802481070454012407b82260092021c043004901de066802480e3048c0124047808e0092029c31700490116060802480671944041402f806600ba013c02700bd00b602f851280530f6c1ec82990766153a009c09d00490026016801302b6017c301859703f2009407981d9001205440148280805b004c0ad805f008a03f401281d9009e00b2022c5f5005a02d40fe81ab00260964038815b00be01ec2a786b1008a077c00840458a9e14ec02982b105b209e404581c70afe090c09a81170382141a009c071008a14ec009404584ba01c403e804480e3056c02f8077005b00b4116802d009307a42c6402d809200b42f58045804a056c02f80090052037c239402d809200940ad805f005a042c0fe81a5001216341f48029073e053c22e402d809200940ad805f03b20024014845d008a0544016809c809301c429a804880e303f40fe80fd00fa180c0e481db03260f840e680ad02aa029c0a28059023e023c15281e3041a13cc0388256809303f403e81fd04b2012430181ab026d02e608880048153017c00ac0150021017e02f80108147073407d81c680bf15d402f85eb0ae1017e2ba81e90a5215d405484e3016a028c27e80bb018a096c02f8005033e02e205dc0a30896042c01281fd000a069405cc111025102a604985750a520fa406e83b309fa0fac17780a903ee07f40ef80f30096030c01240a98aea0ec41d1852903620f441f985e9000502560f9844b01720092048c0d70049022e0e4807d010303e410c406f8176147202fc0490049010628c80270ae100c631e851c805b03dc08140298082043a011c2d70575007e007850680370484012401180361654008859b0aed00462ca801b0022112c01240118036165428480230936007c014858f018e07a400182c104860704008812b031500a6277801b0b2a007c2a8853f00dd007e284802309361654119801e804713bc011851f0b2a020400d40238b2a006c28480e7089609fc012401b8b2a007c27785950036126c029853f06a6008c2bb80570c42022c2f6402380520094011850903b200b40e08219048500b60148595004619fc2a8838f004a0764155853f0432160411c808907d500a600d849b0b2a13bc011867f00a6154429f807d0d4e0f740e483eb039a0ad41f1842104f20fa40a086b100520e7c03a80f50152024404a40238036126c27785950bd6163c1cb8023004a01f42d48577044e0fa406a81cc8047165400d849b0bd6163c011851f02b615dc0ec80c88047008c284401b8b2a006c00fc5eb0b1d006e2848595006200b42a8853f00be08e400d80bd0aee061c3198667030a007a05ec1bd017903e60ec8024805b00b428440bd83de) (q (ReplayFast.packedGroup 5 0xcc09680388067001c01384ed002e08f4241835900660c6405884e280a313b40208045800e0ecc03285a506b20fb40d481af01c60bb415f81948083038401ec007007302342d24027804e0042014c1b3000e064c2d24027807200a40138139003d00a60038039002e01141e1838501ce0104013803d027200a42eb849902fe17b2013c04501ce005c013805c808b00e426b80ad012a141a021c04300a614aa021c007047a02d403982808073001c00b8039001e0f0c1c280e703220294020802700ba00f401485d7035206bc1d983b5074a14bc0688334804f009c0034041800e005c27684df09060a642eb80610766017201ec54f091a148404b4039807213f201dc23900b500e601c8007002e009e22580268073039c0568507000e021c08c83c3014a0e140c8801703e616941f983e703b60c8c0a98039031e00ec1cf83a3021a0a0c297807707b60af402c821704aa13da00ec6590131005e0218011007a126427680170aea001c01e8385078614ec00e81010c420104349401d803a01ea00bc03d0932005c04e800709da0e141e1807d0a76024c02281c9039a0f840a0809a808b027c04380b2808700740dc4033800e0c242d2835907da038c1d183b100fe0684019403d87d600f400e801706120fa41d9803f809213f201ec01d036e036a017c1b7018d007600e844b002d00762768507005e005e00b801d000e03841c2801107860fd40ed8201034a0f641cf80cd0cc1007600b801d03d200f40f480e101da001c1c281f300220f0c2d283f301c600fc1cf806c807f021c04980b3013a13f200ec00703e60074008806506b216940d781a901c60782010c0f90041007601e84d6802f0074007801d007e005c09c8506802f005c00e403f819e01e201ec0930232021c0b7803d02be07ac01c813e803b00740f7803901ce04f200ec03f003a141c15582fd0cca028c26b403f807e0094330403f803a021c04980a8803b007427e85750922138c294809700a100960438093017a029a00ec01d0516008604e82bc803b07a40498087017d001e0488007004200fc06a40078022001c02f801d008a01c200ec025000e017c0488045005a147426c80310a16015c021816101ae032c00e8087010609c40b740438122001c01680d302c2035c06480c5077a08dc01b83f50c66076c0214045820e0242012c091020e01d200ec00700d2018c0228025003a046c06e40ad83d2141a054c0b7073e149a053c0a7016501d6003802d0152147428584d900ae01d429340a380ae025c248409f817a1982003c0070122008406780078022024405680070122002404f80cb0d6e030c05c409f820e) (ReplayFast.packedGroup 4 0x16007800d00be1364007800d00de001c0078087001a00b406983c300be18f41fd83f30632006400580ab000a00940238103021a004c035806305d602840454019800e02141e183f502aa0e142d78619023a0782006c007001e034c00e800d004208f400b800f000e0f0c1c2819107e60c642d282ab016200dc3418239024a03641b8808906a20fb40cb8034801b001c00780d30786173401b801f0012135c00c80930019007e00780070786173401b838507e60c8c18c8023047a005c1698299011e0f6c0158028801b010c060800c803b003c27680090a39005e00784df0012143a007c011001e007c013800f03d200ca007c00f003a001c00b854f040a141a00ec1e9000e003c00b8027003a0f0c0208049000e121427b807d0212049200ec007002e137c10284d6801f009c00e8033001e02b201cc00707860fd41ac86a70cfe0f7401c4033825a00f200ec027003a00cc022857e8067012427f401d800e0e141e18033004e00fc00e81e9093201f40e483e10b4a058c0b88191039a0504026401d8102001c1c283c303d212642ba8085003a18c41f985a505da038c194830f0822114a01fc051004e016403d83eb061200fa02cc02700f6009c1f582ef0431014601380408073038c11540338066009c02284ec8067001c013805109ca))) (q (ReplayFast.packedGroup 3 0xe001804f03ea18f43304003800a001c00580cf0a9e141c00182050021002e005800d060a019a006c005000e1a341f3867f070a0aac009800d03f60b3c21c8017000e0a6401d4017815e13da009c005000613fc104805308e1003606780048017002c1558007001e001414c850b070a19fc1f3868d059e10e402d823901d1002e0078005019e143a002c005002100260078054800b003c003800501a6002c07e800909b60eb400e804b03be1692005c00f000a034c005802d0b520072005c00f01a60074007800701a61364002807d0786142c22583eb05de00e40e4802f07c2049400b4005801e001406981e90039) (q (ReplayFast.packedGroup 1 0x1364285851d0002015c00140018022003c004851d006213641fd80050006001c1e183850b52006c03481a506b200041ed40098012000e001800f0059) (ReplayFast.packedGroup 0 0x18015001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477832 : (runProg 5 (evenMask 217) (s2477832,get4 s2477832 0) p2477832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h27 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h94 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u90 := (R (R (R (R (R Z1337 u74 74) u89 89) u92 92) u94 94) u122 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477832 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1653 u92 92) u94 94),Z3319,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z454,Z1958,Z3941,Z454⟩,⟨Z772,Z2343,(R Z4043 u27 27),Z772⟩,⟨Z1105,(R u60 Z2649 60),(R Z4146 u127 127),Z1105⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1735,Z3425,(R u71 (R u65 Z125 65) 71)⟩,⟨Z538,(R u57 Z2067 57),(R Z3963 u27 27),Z538⟩,⟨Z797,Z2389,Z4079,Z797⟩,⟨(R u71 Z1172 71),(R u56 Z2754 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z284,Z1799,Z3651,Z284⟩,⟨(R u93 Z628 93),Z2170,Z4003,(R u93 Z628 93)⟩,⟨Z881,Z2480,(R Z4102 u127 127),Z881⟩,⟨(R u84 Z1225 84),(R u56 Z2808 56),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z344 7),Z1869,Z3896,(R u7 Z344 7)⟩,⟨(R u7 Z723 7),Z2260,(R Z4024 u90 90),(R u7 Z723 7)⟩,⟨(R u84 Z952 84),(R Z2590 u113 113),Z4122,(R u84 Z952 84)⟩,⟨(R (R Z1574 u27 27) u29 29),(R u57 Z2927 57),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1658 u92 92) u94 94),Z3328,(R u65 Z26 65)⟩,⟨Z459,(R u37 (R u7 Z1974 7) 37),Z3946,Z459⟩,⟨Z776,Z2348,(R (R Z4049 u27 27) u127 127),Z776⟩,⟨(R Z1126 u94 94),(R u60 Z2655 60),(R Z4152 u127 127),(R Z1126 u94 94)⟩⟩,⟨⟨Z156,Z1753,Z3469,Z156⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u57 Z2080 57),Z3968,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z801,Z2404,Z4085,Z801⟩,⟨(R u56 Z1186 56),Z2762,(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u7 Z304 7),Z1819,Z3666,(R u7 Z304 7)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4008,(R (R Z673 u30 30) u142 142)⟩,⟨(R u84 Z891 84),Z2485,Z4107,(R u84 Z891 84)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2817,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z368 71),Z1905,(R Z3906 u27 27),(R u71 Z368 71)⟩,⟨(R u71 Z745 71),(R Z2270 u124 124),(R Z4028 u90 90),(R u71 Z745 71)⟩,⟨(R u84 Z1002 84),Z2594,(R Z4130 u127 127),(R u84 Z1002 84)⟩,⟨(R u93 Z1582 93),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),(R u93 Z1582 93),(R u93 Z1582 93)⟩⟩⟩,⟨⟨⟨Z35,(R u37 (R u1 Z1678 1) 37),Z3382,Z35⟩,⟨Z500,(R u101 (R u71 Z2000 71) 101),Z3951,Z500⟩,⟨Z785,Z2354,Z4069,Z785⟩,⟨(R u7 Z1135 7),Z2676,(R Z4160 u126 126),(R u7 Z1135 7)⟩⟩,⟨⟨(R u84 Z179 84),Z1758,Z3506,(R u84 Z179 84)⟩,⟨Z579,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3973,Z579⟩,⟨Z808,Z2437,Z4089,Z808⟩,⟨(R u56 Z1202 56),(R u56 Z2767 56),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1842 u44 44) u164 164),Z3746,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z2220 u105 105) u123 123),Z4012,(R (R Z701 u74 74) u94 94)⟩,⟨(R u84 Z903 84),(R u57 Z2503 57),(R Z4113 u127 127),(R u84 Z903 84)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u56 Z2863 56),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u1 Z401 1),(R u37 Z1910 37),Z3920,(R u1 Z401 1)⟩,⟨Z754,Z2332,(R Z4035 u27 27),Z754⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z2619 u59 59) u179 179),Z4134,(R (R u84 Z1020 84) u92 92)⟩,⟨(R u93 Z1591 93),Z3231,(R u93 Z1591 93),(R u93 Z1591 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1726,Z3390,(R u1 Z44 1)⟩,⟨Z522,(R u56 Z2028 56),(R Z3958 u126 126),Z522⟩,⟨Z791,Z2382,Z4073,Z791⟩,⟨(R u7 Z1148 7),(R (R Z2694 u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u84 Z184 84),Z1773,Z3632,(R u84 Z184 84)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R (R Z2166 u74 74) u105 105) u122 122),(R Z3979 u127 127),(R (R Z596 u74 74) u92 92)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4093,(R (R Z859 u89 89) u113 113)⟩,⟨(R u84 Z1213 84),Z2773,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1865,Z3823,(R u7 Z340 7)⟩,⟨(R u7 Z710 7),Z2253,(R Z4019 u90 90),(R u7 Z710 7)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R (R Z2563 u58 58) u178 178),Z4117,(R (R (R Z938 u3 3) u20 20) u27 27)⟩,⟨(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R u93 (R Z1494 u89 89) 93) u94 94)⟩⟩,⟨⟨Z446,(R u101 Z1937 101),Z3928,Z446⟩,⟨Z764,Z2339,(R Z4039 u27 27),Z764⟩,⟨(R u93 Z1054 93),(R (R Z2644 u113 113) u123 123),Z4140,(R u93 Z1054 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1654 u92 92) u94 94),Z3321,(R u65 Z19 65)⟩,⟨Z455,(R u37 (R u7 Z1962 7) 37),(R Z3942 u90 90),Z455⟩,⟨Z773,Z2344,(R Z4044 u27 27),Z773⟩,⟨Z1118,Z2650,Z4147,Z1118⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1737,Z3427,(R u71 (R u65 Z126 65) 71)⟩,⟨Z546,(R u57 Z2070 57),Z3965,Z546⟩,⟨Z798,Z2392,Z4080,Z798⟩,⟨(R u71 Z1175 71),(R u56 Z2755 56),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z287,Z1813,Z3661,Z287⟩,⟨(R u93 Z631 93),Z2188,Z4004,(R u93 Z631 93)⟩,⟨Z882,Z2482,Z4104,Z882⟩,⟨(R u57 Z1244 57),(R u56 Z2811 56),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z362 71),(R u37 (R Z1888 u5 5) 37),Z3898,(R u71 Z362 71)⟩,⟨(R u7 Z725 7),Z2262,(R Z4025 u90 90),(R u7 Z725 7)⟩,⟨Z958,(R (R Z2591 u113 113) u122 122),Z4123,Z958⟩,⟨(R (R Z1579 u27 27) u29 29),(R u57 Z2928 57),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1666 1) 37),Z3351,(R u65 Z32 65)⟩,⟨Z460,(R u101 (R u71 Z1988 71) 101),Z3947,Z460⟩,⟨Z777,Z2349,Z4065,Z777⟩,⟨(R Z1127 u94 94),(R u60 (R u56 Z2658 56) 60),Z4153,(R Z1127 u94 94)⟩⟩,⟨⟨Z159,Z1754,Z3488,Z159⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2117,Z3970,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z802,Z2406,Z4086,Z802⟩,⟨(R u56 Z1191 56),(R u56 Z2764 56),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1822,Z3670,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z680,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4009,Z680⟩,⟨(R u84 Z894 84),(R u57 Z2490 57),Z4108,(R u84 Z894 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2824,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1906 37),Z3910,(R u71 Z369 71)⟩,⟨(R u71 Z746 71),(R Z2273 u124 124),(R Z4029 u90 90),(R u71 Z746 71)⟩,⟨(R u84 Z1008 84),(R (R Z2615 u59 59) u179 179),(R Z4131 u127 127),(R u84 Z1008 84)⟩,⟨Z1584,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1692 65) 101),Z3384,(R u1 Z38 1)⟩,⟨(R (R Z514 u3 3) u27 27),Z2011,Z3953,(R (R Z514 u3 3) u27 27)⟩,⟨Z787,Z2366,Z4070,Z787⟩,⟨(R u7 Z1137 7),(R u84 Z2677 84),(R Z4161 u127 127),(R u7 Z1137 7)⟩⟩,⟨⟨Z180,Z1760,Z3545,Z180⟩,⟨Z581,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3974,Z581⟩,⟨Z809,Z2439,Z4090,Z809⟩,⟨(R Z1203 u20 20),(R u56 Z2768 56),(R Z1203 u20 20),(R Z1203 u20 20)⟩⟩,⟨⟨Z334,(R (R Z1843 u44 44) u164 164),Z3752,Z334⟩,⟨(R Z702 u94 94),(R (R Z2222 u105 105) u123 123),(R Z4015 u126 126),(R Z702 u94 94)⟩,⟨(R u84 Z906 84),Z2541,Z4114,(R u84 Z906 84)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u56 Z2869 56),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u37 Z1911 37),Z3922,(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z758,Z2333,(R Z4036 u27 27),Z758⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2641 u113 113) u123 123),Z4135,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1606,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1728,Z3412,(R u1 Z45 1)⟩,⟨Z525,Z2029,(R Z3959 u127 127),Z525⟩,⟨Z794,Z2383,Z4074,Z794⟩,⟨(R u7 Z1149 7),(R u37 Z2703 37),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z185,(R Z1787 u3 3),Z3641,Z185⟩,⟨(R Z597 u92 92),(R (R (R Z2167 u74 74) u105 105) u122 122),(R Z3999 u90 90),(R Z597 u92 92)⟩,⟨Z864,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4099 u126 126),Z864⟩,⟨(R u84 Z1219 84),Z2798,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1866,Z3854,(R u7 Z341 7)⟩,⟨(R u7 Z713 7),Z2254,(R Z4020 u90 90),(R u7 Z713 7)⟩,⟨(R u84 Z944 84),(R (R Z2565 u58 58) u178 178),Z4118,(R u84 Z944 84)⟩,⟨Z1553,(R (R (R u56 Z2884 56) u64 64) u184 184),Z1553,Z1553⟩⟩,⟨⟨Z450,(R u101 Z1938 101),(R Z3936 u126 126),Z450⟩,⟨Z768,Z2340,(R Z4040 u27 27),Z768⟩,⟨(R u93 Z1060 93),(R (R Z2646 u113 113) u123 123),Z4141,(R u93 Z1060 93)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1655 u92 92) u94 94),Z3322,(R u65 Z23 65)⟩,⟨Z456,(R u37 (R u7 Z1971 7) 37),(R Z3943 u27 27),Z456⟩,⟨Z774,Z2345,(R Z4045 u27 27),Z774⟩,⟨(R Z1123 u94 94),(R u60 (R u56 Z2652 56) 60),Z4148,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1750,Z3430,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z568 u44 44) u140 140),(R u57 Z2074 57),Z3966,(R (R Z568 u44 44) u140 140)⟩,⟨Z799,Z2394,Z4082,Z799⟩,⟨Z1182,(R u56 Z2757 56),Z1182,Z1182⟩⟩,⟨⟨Z290,Z1814,Z3663,Z290⟩,⟨(R u93 Z637 93),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4005,(R u93 Z637 93)⟩,⟨Z884,Z2483,Z4105,Z884⟩,⟨(R u57 Z1245 57),(R u56 Z2813 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1889 101),Z3902,(R u71 Z365 71)⟩,⟨(R u71 Z736 71),Z2264,(R Z4026 u90 90),(R u71 Z736 71)⟩,⟨(R u84 Z997 84),(R (R Z2592 u113 113) u122 122),(R Z4128 u126 126),(R u84 Z997 84)⟩,⟨(R u93 Z1580 93),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u93 Z1580 93),(R u93 Z1580 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 (R u1 Z1672 1) 37),Z3352,(R u65 Z33 65)⟩,⟨Z462,(R u101 (R u71 Z1997 71) 101),Z3948,Z462⟩,⟨Z778,Z2351,Z4066,Z778⟩,⟨(R Z1128 u94 94),(R u60 Z2661 60),(R Z4156 u126 126),(R Z1128 u94 94)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1755,Z3500,(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3971,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z803,(R (R Z2432 u109 109) u127 127),Z4087,Z803⟩,⟨(R u56 Z1197 56),(R u56 Z2765 56),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u71 Z321 71),Z1831,Z3742,(R u71 Z321 71)⟩,⟨Z693,(R (R Z2217 u105 105) u123 123),Z4010,Z693⟩,⟨Z897,(R u57 Z2493 57),Z4109,Z897⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 Z1907 37),Z3914,(R u1 Z389 1)⟩,⟨(R u71 Z748 71),(R u37 Z2278 37),(R (R Z4032 u90 90) u126 126),(R u71 Z748 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2616 u59 59) u179 179),Z4132,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1585,(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1698 65) 101),Z3385,(R u1 Z39 1)⟩,⟨(R (R Z519 u3 3) u27 27),Z2022,Z3954,(R (R Z519 u3 3) u27 27)⟩,⟨Z788,Z2368,Z4071,Z788⟩,⟨(R u7 Z1139 7),(R u84 Z2683 84),(R (R Z4167 u126 126) u127 127),(R u7 Z1139 7)⟩⟩,⟨⟨(R u84 Z181 84),Z1763,Z3610,(R u84 Z181 84)⟩,⟨(R (R Z593 u74 74) u92 92),Z2154,Z3975,(R (R Z593 u74 74) u92 92)⟩,⟨(R u1 Z814 1),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4091,(R u1 Z814 1)⟩,⟨(R u84 Z1209 84),(R u56 Z2769 56),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1844 u44 44) u164 164),Z3754,(R u7 Z337 7)⟩,⟨(R (R Z703 u74 74) u94 94),Z2250,(R Z4016 u127 127),(R (R Z703 u74 74) u94 94)⟩,⟨Z909,Z2548,Z4115,Z909⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u56 Z2875 56),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z443,(R u37 Z1913 37),Z3924,Z443⟩,⟨Z759,Z2335,(R Z4037 u27 27),Z759⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z2642 u113 113) u123 123),(R Z4138 u126 126),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1614,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1732,Z3415,(R u65 Z68 65)⟩,⟨Z529,(R u56 Z2031 56),Z3961,Z529⟩,⟨Z795,Z2385,(R Z4077 u126 126),Z795⟩,⟨(R u71 Z1163 71),(R u37 Z2706 37),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1788 u3 3),Z3644,(R u84 Z186 84)⟩,⟨(R (R Z598 u74 74) u92 92),(R (R (R Z2168 u74 74) u105 105) u122 122),(R Z4000 u27 27),(R (R Z598 u74 74) u92 92)⟩,⟨Z869,Z2477,(R Z4100 u126 126),Z869⟩,⟨(R u84 Z1220 84),Z2806,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z342 7),Z1867,Z3866,(R u7 Z342 7)⟩,⟨(R u7 Z714 7),Z2256,(R Z4021 u90 90),(R u7 Z714 7)⟩,⟨(R u84 Z945 84),(R (R Z2588 u113 113) u122 122),Z4119,(R u84 Z945 84)⟩,⟨Z1562,(R (R (R u56 Z2885 56) u64 64) u184 184),Z1562,Z1562⟩⟩,⟨⟨Z452,(R u101 Z1939 101),(R Z3938 u127 127),Z452⟩,⟨Z770,Z2341,(R Z4041 u27 27),Z770⟩,⟨(R (R Z1072 u69 69) u117 117),Z2647,Z4142,(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3317,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1656 u94 94),Z3324,(R u65 Z25 65)⟩,⟨Z457,(R u37 (R u7 Z1973 7) 37),Z3945,Z457⟩,⟨Z775,Z2346,(R (R Z4048 u27 27) u126 126),Z775⟩,⟨(R Z1124 u94 94),(R u56 Z2653 56),(R Z4151 u126 126),(R Z1124 u94 94)⟩⟩,⟨⟨Z141,Z1752,Z3445,Z141⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z2076 57),Z3967,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z800,Z2401,Z4084,Z800⟩,⟨Z1184,Z2758,Z1184,Z1184⟩⟩,⟨⟨Z293,Z1817,Z3665,Z293⟩,⟨Z652,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4007,Z652⟩,⟨(R Z887 u20 20),Z2484,Z4106,(R Z887 u20 20)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u56 Z2815 56),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R Z3904 u90 90),(R u71 Z366 71)⟩,⟨(R u71 Z739 71),Z2267,(R Z4027 u90 90),(R u71 Z739 71)⟩,⟨(R u84 Z999 84),(R Z2593 u122 122),(R Z4129 u126 126),(R u84 Z999 84)⟩,⟨(R u93 Z1581 93),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u93 Z1581 93),(R u93 Z1581 93)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u1 Z1677 1) 37),Z3353,(R (R u65 Z34 65) u69 69)⟩,⟨Z493,(R u101 (R u71 Z1999 71) 101),Z3950,Z493⟩,⟨Z780,Z2353,Z4067,Z780⟩,⟨Z1129,(R u60 (R u56 Z2664 56) 60),(R Z4157 u127 127),Z1129⟩⟩,⟨⟨Z178,Z1756,Z3501,Z178⟩,⟨Z577,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3972,Z577⟩,⟨Z804,Z2435,Z4088,Z804⟩,⟨(R u56 Z1198 56),(R u56 Z2766 56),(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1839 u44 44) u164 164),Z3743,(R u71 Z330 71)⟩,⟨(R Z700 u74 74),(R Z2218 u105 105),Z4011,(R Z700 u74 74)⟩,⟨(R u84 Z902 84),(R u57 Z2499 57),(R Z4112 u126 126),(R u84 Z902 84)⟩,⟨Z1384,(R u56 Z2860 56),Z1384,Z1384⟩⟩,⟨⟨(R u1 Z396 1),(R u37 Z1908 37),Z3916,(R u1 Z396 1)⟩,⟨(R u71 Z751 71),Z2329,(R (R Z4033 u90 90) u127 127),(R u71 Z751 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z2618 u59 59) u179 179),Z4133,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u93 Z1590 93),(R u93 Z1590 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1712,Z3386,(R u1 Z43 1)⟩,⟨Z520,(R u56 Z2025 56),Z3955,Z520⟩,⟨Z790,Z2373,Z4072,Z790⟩,⟨(R u7 Z1146 7),(R u84 Z2689 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u84 Z183 84),Z1765,Z3613,(R u84 Z183 84)⟩,⟨(R (R Z595 u74 74) u92 92),(R (R Z2164 u105 105) u122 122),(R Z3978 u126 126),(R (R Z595 u74 74) u92 92)⟩,⟨(R u1 Z819 1),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4092,(R u1 Z819 1)⟩,⟨Z1210,Z2771,Z1210,Z1210⟩⟩,⟨⟨(R u7 Z339 7),Z1858,Z3757,(R u7 Z339 7)⟩,⟨(R (R Z704 u74 74) u94 94),Z2251,(R (R Z4017 u27 27) u90 90),(R (R Z704 u74 74) u94 94)⟩,⟨Z917,Z2560,Z4116,Z917⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R u56 Z2880 56) u64 64) u184 184),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z444,(R u101 Z1934 101),Z3926,Z444⟩,⟨Z761,Z2336,(R Z4038 u27 27),Z761⟩,⟨(R u93 Z1051 93),(R Z2643 u113 113),(R Z4139 u127 127),(R u93 Z1051 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1734,Z3424,(R Z87 u74 74)⟩,⟨Z535,(R Z2061 u120 120),(R Z3962 u90 90),Z535⟩,⟨Z796,Z2388,(R Z4078 u127 127),Z796⟩,⟨(R u71 Z1165 71),Z2753,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1791 u3 3),Z3645,(R u84 Z187 84)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z2169 u74 74) u122 122),Z4002,(R (R Z625 u5 5) u29 29)⟩,⟨Z873,Z2479,(R Z4101 u127 127),Z873⟩,⟨Z1222,(R u56 Z2807 56),Z1222,Z1222⟩⟩,⟨⟨(R u7 Z343 7),Z1868,Z3868,(R u7 Z343 7)⟩,⟨(R u7 Z722 7),Z2258,(R Z4022 u90 90),(R u7 Z722 7)⟩,⟨(R u84 Z948 84),(R (R Z2589 u113 113) u122 122),Z4121,(R u84 Z948 84)⟩,⟨Z1563,(R u57 Z2926 57),Z1563,Z1563⟩⟩,⟨⟨Z453,Z1957,Z3939,Z453⟩,⟨Z771,Z2342,(R Z4042 u27 27),Z771⟩,⟨Z1089,(R u56 Z2648 56),(R Z4145 u126 126),Z1089⟩,⟨Z1641,Z3318,Z1641,Z1641⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2477832 ok2477832)
