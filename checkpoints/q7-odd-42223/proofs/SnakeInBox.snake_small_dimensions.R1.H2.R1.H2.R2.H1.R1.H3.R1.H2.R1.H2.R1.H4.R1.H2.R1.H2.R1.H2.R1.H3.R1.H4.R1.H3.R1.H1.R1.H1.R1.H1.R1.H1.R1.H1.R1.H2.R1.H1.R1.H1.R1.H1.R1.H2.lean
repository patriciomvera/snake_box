import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139650191573046) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 14832738501) (lf 139104127639725)) (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (lf 8707655931444491223180) (lf 47834259308566) (lf 2072812)) (node (lf 47832447049751) (lf 1482916) (lf 139103053652125) (lf 3211591)) (node (lf 2080595991) (lf 125907840344261) (lf 486445941139456036) (lf 126454038577176))) (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 1324114369164197927) (lf 12396576851988690042896) (lf 16040943847)) (node (node (lf 5436219409) (lf 16913317990) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 123709622493385) (lf 3162371)) (node (lf 18143619768341) (lf 12550815914) (lf 140202833862875) (lf 3211615)) (node (lf 53330676293663) (lf 127008023060679) (lf 495453140528414790) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 1044931881714614408) (lf 6107619411) (lf 130857723297968)) (node (lf 3422724115) (lf 1450129) (lf 6376087579) (lf 3162383)) (node (lf 118757994471560) (lf 8523276335) (lf 53332622835744) (lf 10470088732)) (node (lf 88521223381137) (lf 128107668906181) (lf 7047258185) (lf 125355869110316))) (node (node (node (lf 24740957921293) (lf 16913072200) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064422562) (lf 46734747664404) (lf 1859763)) (node (lf 29138736029701) (lf 12282388643) (lf 12839352759550854397980) (lf 3211559)) (node (lf 51129505521685) (lf 680003) (lf 7181475939) (lf 2064519)) (node (lf 6644097059) (lf 1794243) (lf 7449960491) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 109963645616186) (lf 1335429) (lf 1335429)) (lf 15369281699) (lf 8707854109071898083468) (lf 16980484301)) (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 9076798002144061571270) (lf 2089087)) (node (lf 87421443301523) (lf 3691307031) (lf 9298154428528259072156) (lf 3244363)) (node (lf 778271) (lf 125907571875973) (lf 130307497435301) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 117660629778496) (lf 4630683653) (lf 4630683653)) (lf 12282355879) (lf 114912724066449) (lf 16040911023)) (node (lf 11879456909) (lf 1369121227842879504) (lf 1008925627905638600) (lf 3260675)) (node (lf 13745371906056) (lf 4362559543) (lf 140202699612375) (lf 3342687)) (node (lf 53328528777233) (lf 1646665) (lf 495452590436827174) (lf 98967589650476))) (node (node (node (lf 1188989885118226436) (lf 15435874371) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1400875) (lf 14430150867) (lf 129757943038128)) (node (lf 5570224147) (lf 3959857203) (lf 14967070875) (lf 3293455)) (node (lf 102815008792731) (lf 11732696716321784971294) (lf 123710025212065) (lf 12483354682)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 15638257865) (lf 100067638165556))) (node (node (node (lf 86321394720901) (lf 14362001487) (lf 86321394720901) (lf 86321394720901)) (lf 59926672416805) (lf 990910679573217476) (lf 17114783959)) (node (lf 46731190509573) (lf 6863008549520194945170) (lf 139103053766869) (lf 3326247)) (node (lf 414348759850500108) (lf 1728707) (lf 7181459491) (lf 98966247473176)) (node (lf 11476967587) (lf 1679437) (lf 15906726059) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 12148056197) (lf 909391) (lf 139104127590573)) (node (node (lf 2214731789) (lf 139652339056726) (lf 2214731789) (lf 2214731789)) (lf 385067) (lf 9076798002144061472918) (lf 8523735135)) (node (lf 118208171548823) (lf 100617260679318) (lf 53332690034719) (lf 3178833)) (node (lf 10671579287) (lf 8412670172896167502018) (lf 1062975421309026468) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 16913006656) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 123709085524113) (lf 140203773452463)) (node (lf 14026940553) (lf 12953460911) (lf 1008925627771322520) (lf 3350935)) (node (lf 119307817394327) (lf 4362526767) (lf 9371954918371161129118) (lf 3285391)) (node (lf 53330676293657) (lf 57729259986953) (lf 8781695141208057757862) (lf 11543273516))) (node (node (node (lf 10268778629) (lf 17046683715) (lf 10268778629) (lf 10268778629)) (lf 102816082665643) (lf 14430134419) (lf 811091)) (node (lf 29138736029715) (lf 3691405347) (lf 53332555817045) (lf 3211543)) (node (lf 102815008776339) (lf 1581232) (lf 123709890896033) (lf 13422878792)) (node (lf 123708011454609) (lf 876611) (lf 1908965) (lf 13087703092))) (node (node (node (lf 112711552868493) (lf 15435874383) (lf 112711552868493) (lf 112711552868493)) (lf 486415151055323172) (lf 120960776315076) (lf 16577650871)) (node (lf 83418980732527781374738436) (lf 3557179412) (lf 139103322218709) (lf 3244337)) (node (lf 87971467575436) (lf 55530505183301) (lf 15772475619) (lf 10201096216)) (node (lf 8338730055520019054755) (lf 5436448781) (lf 1941613) (lf 12214460470)))) (node (node (node (node (lf 1089541) (lf 16912957498) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1958095) (lf 69826438324327)) (node (node (lf 3288473609) (lf 139653010145376) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 119311441764505) (lf 17114775790)) (node (lf 118209782210711) (lf 135252212498582) (lf 69825364418591) (lf 3293523)) (node (lf 18144022470681) (lf 1630279) (lf 57731273252903) (lf 13892812828))) (node (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (lf 15637733541) (lf 1728595) (lf 16040960177)) (node (lf 7674638256168252833928) (lf 12953460909) (lf 8255152219) (lf 3326217)) (node (lf 972865490711134344) (lf 8523358239) (lf 53332690051105) (lf 3187075)) (node (lf 123705863954589) (lf 468414498119122952) (lf 1908841) (lf 13892943916))) (node (node (node (lf 110511187435657) (lf 117661166649416) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 46734814781461) (lf 2023651)) (node (lf 46732801122323) (lf 12550840499) (lf 53332555767837) (lf 3244315)) (node (lf 981871590655615122) (lf 12953452704) (lf 1013431976446263456) (lf 14362402902)) (node (lf 2617548835) (lf 1794253) (lf 7449976939) (lf 116560312827956))) (node (node (node (lf 918828892453707908) (lf 17046683727) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390292645) (lf 47834326425623) (lf 8255266875)) (node (lf 30238650343447) (lf 12148162724) (lf 139103322218653) (lf 3277119)) (node (lf 120957017759884) (lf 55531042021381) (lf 1876069) (lf 116558433779736)) (node (lf 55528894275619) (lf 7315496973) (lf 15906726117) (lf 123157516910646))))) (node (node (node (node (node (lf 1161964990027153412) (lf 105565599039546) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 10773348923200854310916) (lf 15906480325) (lf 16980484325)) (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 1062946280693907596) (lf 51682885550102) (lf 2072796)) (node (lf 10256632915856673923090) (lf 1499191) (lf 9298167940976811344076) (lf 3227975)) (node (lf 253979) (lf 112713432342661) (lf 468429893160960036) (lf 16912678936))) (node (node (node (lf 2483134469) (lf 12885549120) (lf 2483134469) (lf 2483134469)) (lf 11745419427) (lf 12396644407632502292496) (lf 17114718443)) (node (node (lf 2951695242168969035784) (lf 139653412798566) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1450033) (lf 123709622493337) (lf 3195139)) (node (lf 13745439023113) (lf 12550815898) (lf 140202833862871) (lf 3244383)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 495453140528414758) (lf 126454307012636))) (node (node (node (lf 40133852209157) (lf 15033983072) (lf 40133852209157) (lf 40133852209157)) (lf 127554490237064) (lf 5839151123) (lf 1071986469257216176)) (node (lf 5570207763) (lf 12953460881) (lf 14967087323) (lf 3211535)) (node (lf 1269787) (lf 8523276319) (lf 53332488618016) (lf 11543830572)) (node (lf 106113677893785) (lf 8560262142083443769540) (lf 15638257893) (lf 126455380754476))) (node (node (node (lf 42334217805837) (lf 139651399532616) (lf 42334217805837) (lf 42334217805837)) (lf 1417261) (lf 414377900465750036) (lf 1728691)) (node (lf 46730922074117) (lf 12282388627) (lf 123709890978005) (lf 3227943)) (node (lf 144131132739452940) (lf 811075) (lf 6778806307) (lf 17046757502)) (node (lf 3422904355) (lf 1925315) (lf 4501501009324950700074) (lf 16912908340)))) (node (node (node (node (lf 1597573) (lf 12482895930) (lf 1597573) (lf 1597573)) (lf 12148121765) (lf 663631) (lf 16980484269)) (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 8191327264458147414166) (lf 69827243663455)) (node (lf 100615582834835) (lf 30239925518358) (lf 1826911) (lf 3260747)) (node (lf 10805829787) (lf 125908377247941) (lf 1062977070778040516) (lf 100066027552796))) (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 15503581351) (lf 15101206733) (lf 17114718383)) (node (lf 14026940557) (lf 11879702701) (lf 1008925627905638552) (lf 3285391)) (node (lf 17593863946248) (lf 4362559535) (lf 140202699612319) (lf 3309933)) (node (lf 53330676293661) (lf 44535120453701) (lf 131407143297191) (lf 100067101294636))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 58826892337187) (lf 14698586323) (lf 1007715)) (node (lf 5570256915) (lf 3557187619) (lf 14698569883) (lf 3326223)) (node (lf 120407194837147) (lf 1581121) (lf 123710025179297) (lf 12886007872)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 1908967) (lf 102266661453876))) (node (node (node (lf 95117487743109) (lf 15033172047) (lf 95117487743109) (lf 95117487743109)) (lf 59926672416781) (lf 120960776315090) (lf 17114783927)) (node (lf 46732801187861) (lf 1482805) (lf 121510733455517) (lf 3195179)) (node (lf 414348759850450956) (lf 1859779) (lf 15504023779) (lf 100065759117336)) (node (lf 11476983971) (lf 5436448837) (lf 16040943787) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 15369412773) (lf 1712335) (lf 139104127393965)) (node (node (lf 3288473613) (lf 125359358771296) (lf 3288473613) (lf 3288473613)) (lf 385063) (lf 9076798001593970114710) (lf 69827176546398)) (node (lf 118209782161559) (lf 135252212596902) (lf 69825498701911) (lf 3211601)) (node (lf 14966579355) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 14027399313) (lf 9372022478413690945710)) (node (lf 11879587985) (lf 12953460909) (lf 1794139) (lf 3178761)) (node (lf 119307280507017) (lf 4362526751) (lf 9371954918370892693662) (lf 3309935)) (node (lf 53330676293649) (lf 44535120437257) (lf 9076843046387410583718) (lf 13087637548))) (node (node (node (lf 110511187370117) (lf 17047249022) (lf 110511187370117) (lf 110511187370117)) (lf 102815948431523) (lf 14698569875) (lf 811059)) (node (lf 46730922074131) (lf 3691405331) (lf 53332555816989) (lf 3227927)) (node (lf 120407194820755) (lf 1581216) (lf 1013431976714764496) (lf 1105999)) (node (lf 8265006124671624773776) (lf 876635) (lf 15638241481) (lf 109963242962996))) (node (node (node (lf 95118293049477) (lf 15436734566) (lf 95118293049477) (lf 95118293049477)) (lf 486415151055323148) (lf 1761367) (lf 8523833451)) (node (lf 1237015) (lf 29140413874196) (lf 123709890928797) (lf 3309873)) (node (lf 120957017759898) (lf 55531042054213) (lf 15504007331) (lf 13087473688)) (node (lf 1351717) (lf 6241755205) (lf 59930565189677) (lf 13893025846)))) (node (node (node (node (lf 872488965) (lf 139650460008506) (lf 872488965) (lf 872488965)) (lf 56628540137507) (lf 1712209) (lf 69826438291503)) (node (node (lf 5435957257) (lf 126459138850916) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 123709622509769) (lf 17114775774)) (node (lf 7895918115861830975622) (lf 1107986125593821334) (lf 105785658228184424664121374) (lf 3195229)) (node (lf 35736342749213) (lf 56630687899719) (lf 61029808365639) (lf 116558702215196))) (node (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (lf 15637733513) (lf 5839167571) (lf 16040927441)) (node (lf 1204243) (lf 11879686289) (lf 6241869851) (lf 3178765)) (node (lf 118757994471574) (lf 8523309111) (lf 53332622934096) (lf 3195259)) (node (lf 106113677910169) (lf 468418346611163144) (lf 7047274597) (lf 116559775957036))) (node (node (node (lf 13490069641) (lf 123158724870216) (lf 13490069641) (lf 13490069641)) (lf 129205167022243) (lf 51132995510293) (lf 2023635)) (node (lf 15944596496389) (lf 12148170915) (lf 53332555702301) (lf 3277083)) (node (lf 981886983952629915) (lf 1597507) (lf 1013430876934635680) (lf 15033491552)) (node (lf 6644080675) (lf 1925325) (lf 7315742763) (lf 117659824472116))) (node (node (node (lf 253969) (lf 17047347326) (lf 253969) (lf 253969)) (lf 130303739125925) (lf 52232641372183) (lf 8255135803)) (node (lf 47830836387863) (lf 1482930) (lf 139103053717709) (lf 3350935)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 57731139018789) (lf 117657945423896)) (node (lf 29140078338053) (lf 3984911095072614285324) (lf 16980484331) (lf 125356540198966))))) (node (node (node (node (node (lf 1106053) (lf 12482797626) (lf 1106053) (lf 1106053)) (lf 11611185315) (lf 13758931085) (lf 15906676941)) (node (node (lf 1302663) (lf 16913170516) (lf 1302663) (lf 1302663)) (lf 1062944631225090188) (lf 122610110881943) (lf 16980476124)) (node (lf 10256777031044749778962) (lf 3691405335) (lf 8265136760400524181660) (lf 3342663)) (node (lf 253975) (lf 125908377215173) (lf 486444291670442020) (lf 139648178307096))) (node (node (node (lf 4630618117) (lf 13893107776) (lf 4630618117) (lf 4630618117)) (lf 12282290339) (lf 123709085556937) (lf 16040943791)) (node (node (lf 9731940489) (lf 17047715966) (lf 9731940489) (lf 9731940489)) (lf 35737416622125) (lf 119311307448473) (lf 3227907)) (node (lf 144128933447761928) (lf 102816283967642) (lf 123710025162911) (lf 3277151)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 468430992672604198) (lf 16912711708))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 127555161342088) (lf 6107586579) (lf 130857723101360)) (node (lf 1812127763) (lf 1466419) (lf 14832853203) (lf 3244303)) (node (lf 10404369013426501148690) (lf 11732417493144888000542) (lf 123710025212121) (lf 12080701492)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 128108608659657) (lf 16912842796))) (node (node (node (lf 9887797112474236461060) (lf 14227767375) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055131685) (lf 50583239688212) (lf 135255098540210)) (node (lf 46732801155093) (lf 12550824099) (lf 139103322218715) (lf 3260711)) (node (lf 3394345040695296950284) (lf 1614019) (lf 7181492323) (lf 85772107743256)) (node (lf 3615787041520735256611) (lf 1925339) (lf 16040960235) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 13893058618) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 647239) (lf 15906480301)) (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 401455) (lf 9076798002144061571222) (lf 8523833455)) (node (lf 118207768879251) (lf 100617327796375) (lf 53332690034775) (lf 3293515)) (node (lf 10805829783) (lf 117111747289221) (lf 1062977070778040484) (lf 102265050841116))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 15503646887) (lf 14027432081) (lf 140203773485287)) (node (lf 10805715081) (lf 12953460911) (lf 977398781112287384) (lf 3293443)) (node (lf 17593863929864) (lf 4362559519) (lf 140202699579551) (lf 3211631)) (node (lf 35736342700049) (lf 40136939708425) (lf 9076870068535266394310) (lf 102266124582956))) (node (node (node (lf 9731907717) (lf 2064451) (lf 9731907717) (lf 9731907717)) (lf 10994520702001000833058) (lf 14295916691) (lf 1007699)) (node (lf 10403111059) (lf 3557187603) (lf 999920078253867162) (lf 3178773)) (node (lf 102814874558611) (lf 4362477601) (lf 123709890961617) (lf 1105987)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 15638257865) (lf 105565196386356))) (node (node (node (lf 95118293082253) (lf 15301640271) (lf 95118293082253) (lf 95118293082253)) (lf 59926403915789) (lf 118761551708356) (lf 16577781975)) (node (lf 46732801122309) (lf 29140480991253) (lf 139103053766813) (lf 3244331)) (node (lf 121506840682651) (lf 1613893) (lf 15772459235) (lf 102264782405656)) (node (lf 12013854883) (lf 6241787981) (lf 15772442795) (lf 13087719478)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (lf 15369281669) (lf 1695943) (lf 9298226494919463764140)) (node (node (lf 5435957261) (lf 126458870415456) (lf 5435957261) (lf 5435957261)) (lf 7449468967) (lf 123709622509781) (lf 140204310388959)) (node (lf 100615985488019) (lf 135252212596886) (lf 53332690001951) (lf 3342673)) (node (lf 14966579351) (lf 8412634141899923931268) (lf 1892455) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 11879637157) (lf 15101206673) (lf 16040960233)) (node (lf 14027071633) (lf 11879686289) (lf 6376104027) (lf 3211529)) (node (lf 119307817394313) (lf 8523358263) (lf 1843297) (lf 3342703)) (node (lf 87045020344130017658339344) (lf 57729796874249) (lf 9076870068535266164902) (lf 109962706092076))) (node (node (node (lf 13490004101) (lf 13893173320) (lf 13490004101) (lf 13490004101)) (lf 129205167038635) (lf 1744981) (lf 679987)) (node (lf 29139004465171) (lf 92484965266054652776169490) (lf 51133398294557) (lf 3277079)) (node (lf 120409073868947) (lf 12953452704) (lf 1013431976714764448) (lf 1695879)) (node (lf 8265006124671624741008) (lf 12175328519692063703106) (lf 1908937) (lf 12080242740))) (node (node (node (lf 112710479093893) (lf 2064463) (lf 112710479093893) (lf 112710479093893)) (lf 486413501586505740) (lf 52232641470535) (lf 8523833435)) (node (lf 30238247673875) (lf 29140413874196) (lf 139103322218701) (lf 3309875)) (node (lf 990879889489084556) (lf 55530236715013) (lf 15772442787) (lf 109961363914776)) (node (lf 29140078338083) (lf 7315497029) (lf 59930162339885) (lf 116560447045686)))) (node (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (lf 1324087980348203042) (lf 53331750395977) (lf 13503516619794991923246)) (node (node (lf 3288604689) (lf 16913301604) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 123709622509721) (lf 17114710238)) (node (lf 7896026205551422750854) (lf 1531963) (lf 105785658223678075989245982) (lf 3244381)) (node (lf 35736342749209) (lf 12027664488512367419458) (lf 56631493189671) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 96768164659336) (lf 6107603027) (lf 16040927409)) (node (lf 1543675923) (lf 12953460881) (lf 6376087635) (lf 3195149)) (node (lf 118757524684936) (lf 8523309103) (lf 436900847076114464) (lf 3219847)) (node (lf 123705863954585) (lf 468418346611146760) (lf 57731273498697) (lf 117659287601196))) (node (node (node (lf 13490135177) (lf 125357748158536) (lf 13490135177) (lf 13490135177)) (lf 837765199746654370) (lf 50583239802948) (lf 2023603)) (node (lf 29139004497941) (lf 12148170899) (lf 51132995575837) (lf 3178785)) (node (lf 981886983952621714) (lf 565315) (lf 1859683) (lf 15301927012)) (node (lf 2886000675) (lf 1794255) (lf 7449960547) (lf 123157382692916))) (node (node (node (lf 1216014783430770704) (lf 117661971955796) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 792728653582860428) (lf 51682885648454) (lf 13946306040904549089338)) (node (lf 47832447000599) (lf 12148162724) (lf 121510330736797) (lf 3178821)) (node (lf 2214846487) (lf 97926681079912863791333380) (lf 59930162274341) (lf 123155503644696)) (node (lf 55528894341157) (lf 14027432133) (lf 15906726061) (lf 126456051843126))))) (node (node (node (node (node (lf 1204357) (lf 13087752250) (lf 1204357) (lf 1204357)) (lf 12148056227) (lf 15906611405) (lf 15906676909)) (node (node (lf 1433735) (lf 139652204838996) (lf 1433735) (lf 1433735)) (lf 1062946280693858444) (lf 122609976533143) (lf 16980476124)) (node (lf 10256777044239291965458) (lf 30239992635415) (lf 9298167940976811278492) (lf 3195211)) (node (lf 6375596055) (lf 117111478853765) (lf 486445941139210276) (lf 94568469331996))) (node (node (node (lf 2483200005) (lf 116561118134336) (lf 2483200005) (lf 2483200005)) (lf 15503515811) (lf 14027432137) (lf 17114718439)) (node (lf 10805715085) (lf 35737416605713) (lf 123709622395033) (lf 3252619)) (node (lf 17593863946260) (lf 102816283967642) (lf 140202833862815) (lf 3318163)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 495453140528185382) (lf 139648446742556))) (node (node (node (lf 1188963496839159812) (lf 15302418532) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 127555161325704) (lf 102157552558725185994768402) (lf 130857454665904)) (node (lf 3422740499) (lf 3691421747) (lf 14832853147) (lf 3260687)) (node (lf 87421711769747) (lf 11732696719620588290078) (lf 123710025212113) (lf 12214919222)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 15638257893) (lf 139649520484396))) (node (node (node (lf 9887797121270329483268) (lf 14228774996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055082509) (lf 119311307530437) (lf 17114783975)) (node (lf 29139004465157) (lf 12550824083) (lf 123709890977949) (lf 3309863)) (node (lf 414348759850500116) (lf 1630403) (lf 6913024035) (lf 94568200896536)) (node (lf 11208532131) (lf 1053962173398220994) (lf 15906726115) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 116560715481146) (lf 1335431) (lf 1335431)) (lf 15369347237) (lf 778319) (lf 139104127590605)) (node (node (lf 1187857) (lf 16913186902) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 9076770979996205891734) (lf 8523833439)) (node (lf 100615985504407) (lf 135801968320663) (lf 69825498701915) (lf 3342667)) (node (lf 14966595743) (lf 125908377182341) (lf 1044961022799544484) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 15101206729) (lf 140203773485231)) (node (lf 11879456905) (lf 1450159) (lf 1008925627905540248) (lf 3326211)) (node (lf 88520954929289) (lf 8523358267) (lf 8265145767599913156766) (lf 3244399)) (node (lf 53328528744465) (lf 44535120453641) (lf 9076870068535266394278) (lf 105564659515436))) (node (node (node (lf 110510650499205) (lf 2064579) (lf 110510650499205) (lf 110510650499205)) (lf 10994736881380318601250) (lf 14698602707) (lf 1007667)) (node (lf 945853788618670227) (lf 3959873587) (lf 1810525) (lf 3195157)) (node (lf 120409073885339) (lf 4362469408) (lf 123709890961569) (lf 1597575)) (node (lf 123708011454617) (lf 876621) (lf 15638241481) (lf 12080144436))) (node (node (node (lf 112710479126669) (lf 15302516836) (lf 112710479126669) (lf 112710479126669)) (lf 216197523944275980) (lf 120960574963908) (lf 16577781943)) (node (lf 83417800140907063963435012) (lf 3557179428) (lf 123709890928845) (lf 3178801)) (node (lf 121506572230797) (lf 46734412161093) (lf 15369789603) (lf 105563317338136)) (node (lf 15235113123) (lf 7315529805) (lf 1071986469458690218) (lf 109963377180726)))) (node (node (node (node (lf 873787397950718084) (lf 126456320278586) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113556504708) (lf 1827023) (lf 1957999)) (node (node (lf 2214731785) (lf 16913268832) (lf 2214731785) (lf 2214731785)) (lf 909359) (lf 119311441764553) (lf 140204243271902)) (node (lf 118209782145171) (lf 1107986125593821334) (lf 69825498701855) (lf 3227987)) (node (lf 1318945) (lf 8412670172895966150788) (lf 61029942616135) (lf 10469629980))) (node (node (node (lf 882795696314450053) (lf 1597519) (lf 882795696314450053) (lf 882795696314450053)) (lf 11208532105) (lf 8265082710607389065360) (lf 16040960209)) (node (lf 14027202705) (lf 1450157) (lf 6241869907) (lf 3227913)) (node (lf 87971199107208) (lf 8523358255) (lf 53332690051153) (lf 3252619)) (node (lf 88521357631641) (lf 468418346611163204) (lf 9076870067985174806694) (lf 11543371820))) (node (node (node (lf 10268844169) (lf 116561655005256) (lf 10268844169) (lf 10268844169)) (lf 102816082649251) (lf 51132995624981) (lf 67076786634802)) (node (lf 46731190509587) (lf 12282405043) (lf 53332555767885) (lf 3195163)) (node (lf 837756402579759250) (lf 12953452704) (lf 1013431976714698912) (lf 14228185172)) (node (lf 1335331) (lf 1679555) (lf 1925227) (lf 13893009460))) (node (node (node (lf 112711552966797) (lf 2064591) (lf 112711552966797) (lf 112711552966797)) (lf 486415151055273996) (lf 52232641470487) (lf 8523833403)) (node (lf 47830433718291) (lf 3557064724) (lf 123709890863261) (lf 3244351)) (node (lf 120956816408716) (lf 55531042086981) (lf 8634112179769926238370) (lf 10201194520)) (node (lf 55528357404707) (lf 7315628109) (lf 1639370194860736556) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (lf 1324114368627269666) (lf 53331750363153) (lf 13503584176538449985582)) (node (node (lf 5436088337) (lf 139653278580836) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 119311441666201) (lf 140204243271902)) (node (lf 1253401) (lf 102816351084699) (lf 123710025195735) (lf 3277149)) (node (lf 53328528793625) (lf 12027736546106405347394) (lf 61029808136231) (lf 123155772080156))) (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (lf 127555161342116) (lf 5704933395) (lf 130857723298000)) (node (lf 1812111379) (lf 1581233) (lf 8255168603) (lf 3244301)) (node (lf 972865490711134344) (lf 8523309087) (lf 53332622934048) (lf 10201653272)) (node (lf 123708011454623) (lf 119311039013061) (lf 7047274569) (lf 123156845821996))) (node (node (node (lf 7379382255801213173892) (lf 126457259802696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 50583239802900) (lf 1859795)) (node (lf 46731190542357) (lf 12550856883) (lf 12839366271999406604316) (lf 3178789)) (node (lf 1286173) (lf 581699) (lf 6913040483) (lf 15436144742)) (node (lf 3422871587) (lf 1925327) (lf 8255299691) (lf 125356405981236))) (node (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (lf 1062946280693907620) (lf 51682885648406) (lf 16980476124)) (node (lf 47832446984211) (lf 12148162724) (lf 139103053717661) (lf 3227973)) (node (lf 270367) (lf 117111747322053) (lf 486445941139456068) (lf 125354526933016)) (node (lf 55528357404677) (lf 14832771277) (lf 139104127639781) (lf 16912924726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa453c38508d1 0x1202454c4d30a1a 0xf8c00b48ab81fa 0x22b60f4825f07c7) (w 0x22be2e5822d0489 0x22c61038211002d 0x2182459c20b05f1 0x1ce437748b58d02)) (q (w 0x22de03e82a90d82 0x218245cc2b70c81 0x1aba45ac8b50c16 0x19fa357c0030d62) (w 0x1cdc38448bb89e2 0x22f600183d50d4a 0x7cc0fe82ff0fa5 0x180c42e855f0b02))) (q (q (w 0x217c32e86810be2 0x22d43da86970cce 0x13c421b48b590c2 0x8541fe82c10726) (w 0x162c33f86410c7e 0x16ec42e86030b1a 0x217c43088b50b72 0x20d434b86590cce)) (q (w 0x13d41f3485590aa 0xb1c17948b589ca 0x23063018680917f 0x189c42f85bb10ba) (w 0xb1c17848c390aa 0x231e2278492918b 0x1a92464c2c905dd 0x1a9e00186a58d4e)))) (q (q (q (w 0x1f4351873d0d85 0x7cc11f48cb8006 0x157c2d185810432 0x180c42e86390c6a) (w 0x230c30b86810be2 0x18e642a862710be 0x155a42ac06d050d 0x84c17e48c3886a)) (q (w 0x233e16482f0919b 0x234616080570489 0x232469c2bf047d 0xd5246ac1bf03a2) (w 0x86412048d78572 0x236e0f5823291b3 0x2e246ec1fd05dd 0x7cc17748df80da))) (q (q (w 0x238e2e8885c91c3 0x1b2a31cc63910c1 0xc2a358c07d0d62 0x1aca365c5a30ca6) (w 0x1f402486c10e72 0x239e0e6808c91cb 0x11aa474c2d905f1 0x112424448eb889a)) (q (w 0x23be27f868491db 0x14fa478c1a3069d 0x6ac29f48f38a26 0xbea47bc4d911eb) (w 0x112424748f985ba 0x23f6278846a91f7 0x1c1a47fc4ff0d05 0x1f41ea86c30e7a))))) (q (q (q (q (w 0x240e32e82fa9203 0x163a482c19302b1 0x1cc437249078cc2 0x242615f86468dcb) (w 0x5a485c4a50279 0x22c2403c8070e92 0x33a458c8350ea2 0x219c046490d889a)) (q (w 0x16ec2c1490f8eae 0x10bc1e549118abe 0x20ee41d80169227 0x1192375c73d0dd5) (w 0x1844340491589b2 0xadc15f87ae922f 0x1b5e39e86d69233 0x192248dc3a10b65))) (q (q (w 0x10ec230491d885e 0x248632f846c923f 0x1a02491c44b08d5 0x81c17c49258c16) (w 0x9140f38216924f 0xab40464217848e 0x89417083109253 0x24b632e83189257)) (q (w 0x2222497c2d705f1 0xd9c1e44931923e 0x1a62499c01706ca 0x89411e49358cd6) (w 0x8941708316926f 0x24ee1c2858e9273 0x123a49ec9111059 0x1f4a49fc3a10cda)))) (q (q (q (w 0x24c443f49418baa 0x1a62498c4a7093e 0x8b412149438c4e 0x100c200867e928b) (w 0x25263358314928f 0x252e15b860b0c91 0x16324a6c4cf0cfd 0x18442c6494f8c06)) (q (w 0x254e2b5858a92a3 0x91a4aac2090485 0x9124abc2b7041e 0x8a40464959855e) (w 0x9140f3824692b7 0x10bc253855a83cf 0x156a4aec4f9038a 0x197c2354425884a))) (q (q (w 0x9dc2ed824e92bf 0x8a4188424f84de 0x176e155808c84ef 0x22124b0c18b0645) (w 0x12944984963922a 0x25960a483229263 0x1124235496785be 0x2641a7496989fe)) (q (w 0x148c334869a92d7 0x25be00e82f692db 0x23a24b8c6031059 0x1c1c1ea49738416) (w 0x25d60a6890c8e0f 0x11ba4bbc6710629 0xafc1234979899e 0x25f6128832092f7)))))) (q (q (q (q (q (w 0x25fe4be89650119 0xd624c0c6190d25 0xa6c1224983839e 0xabc32342a18542) (w 0x195423049858c56 0x26c1db498785e2 0x10ec23f49898772 0x64c26485309317)) (q (w 0x17642ee857e931b 0xbd616482f48bb3 0x263e1d385cd0745 0x16024c8c73d0d45) (w 0xb0c49449938abe 0x24a62ea86488587 0x2656313822d0b5d 0x265e02983870791))) (q (q (w 0x17e44ccc56d0b15 0x2676157808c9337 0x267e28f844f0911 0x268631085710b59) (w 0x268e10a838f0b1d 0x11a24d2c44b08dd 0x1ce436649a78716 0x3c600180f10d42)) (q (w 0x63c366c0b30119 0x26ae10a82429353 0x1be636387310df1 0xc8a4d6c07d0692) (w 0x39417b49af85be 0x269627489a49363 0xc5a4d9c5c7047d 0x6f447349b58226)))) (q (q (q (w 0x100c017839291cf 0x854121858d0b1e 0x95414249b79346 0x26ee07981269373) (w 0x19fa4dec3890b1d 0x98245ac56d116a 0xa1a4dfc29d03d6 0x1aac38549c180ee)) (q (w 0x89418946ab87aa 0x109625384248e17 0xc524e1c197069d 0x3ac46749c58226) (w 0x27260728460938f 0x11924e5c5c70b19 0xdcc48f49cd86e6 0x160c3288460923f))) (q (q (w 0x3ac26c89cc939f 0x274e0d8812693a3 0x15fa4eac113091d 0x10ec22e49d78abe) (w 0x1c2638483d493b3 0x117a4edc117062d 0x6ac1a749dd8876 0x278630989c093bf)) (q (w 0x1b024f1c1f305f1 0x108403e87110e72 0x279e089813c93cb 0x23224f4c1fd1221) (w 0x157c2d049eb83fa 0x1b0e361807c93db 0x117a4f7c39b0b49 0x27ce17989f18caa))))) (q (q (q (q (w 0x232a4fac37313ad 0xbba07ac0f901ea 0x159c45e49f7858e 0x197417c49f98aca) (w 0x27f61b9846093f7 0x11b24ffc0e50259 0xbfa500c2fd0cc6 0x17ac3214a038cc6)) (q (w 0x281e27484cc940b 0x2826224849708d5 0x11aa505c0dd05e1 0x196c2344a0d89fe) (w 0x2846163830a941f 0xf52509c5f10d09 0x1124257470f8e1e 0xbc250ac46f08e2))) (q (q (w 0x285e07589f193e2 0x14c250cc2b306a1 0x286e2478491089e 0x16b250ec6090cfd) (w 0x1ada50fc6670c4e 0x3cc24046b78e6e 0x1bfe39b86fe9443 0x288e39c86a10005)) (q (w 0x289603681c102f1 0x289e220850d08f9 0x97a514c2150b19 0x15b43194a2b8bd6) (w 0x3944f84a2d8ad6 0x28c63a4808c945f 0x287a1abc2bf06ad 0xffc3244a338ad6)))) (q (q (q (w 0x26ae02a89aa946b 0x120251bc5cf0b15 0x104c3234a398876 0x15b42c64a3b8832) (w 0x28fe2e88a3d8bf2 0x2772520c0eb05e1 0x7f43bf4a4381d6 0x291e02b80b8948b)) (q (w 0x292621d839b0901 0x20a2525c113027d 0xd9c1e14a4d93ba 0x130c2444a4f86ca) (w 0x17941f34a51898a 0x294e3238649080e 0x4da52ac2290625 0x17442c94a578216))) (q (q (w 0xc4c087895a94b3 0x434246495b862a 0x194422c858294b7 0x1cc106828488b3) (w 0x297602083ca850b 0x142252fc0eb1189 0x65c1aa450982be 0x1724313864686ab)) (q (w 0xe5e1b2839694c3 0x91a531c0e50ec9 0x293c5294a65841a 0x237e21988de949f) (w 0x204c40d85131021 0x299e263832294a7 0x1b1a534c5f1050d 0x1be403e46c78e62))))))) (q (q (q (q (q (q (w 0x4ea535c3470df3 0xe842484a6d81e6 0x196c2484a6f8cda 0x83c2c9448b8916) (w 0x1ce436e44918c0e 0x6d603e81b50d82 0x1b7629d83ab08f9 0xc82538c45908b9)) (q (w 0x7b43324a738cba 0x17a4539869883db 0x181c2c94a758bca 0x27ce07289f294ef) (w 0x29e601d803d0621 0xc8253dc6230d31 0x29fe16f8a7d84aa 0x28c2540c05d0281))) (q (q (w 0xb7c53c4a31901a 0x122a53cca31011a 0x643534a838226 0xec01c8136950b) (w 0x1d8c335831a950f 0x1a6a544c03b007a 0x46418a4a8b8986 0x133c4f84a8d8ce2)) (q (w 0xc35286d8951f 0x237e02c88de8d4b 0x176a548c2530641 0x126c2a945db8576) (w 0x1ce436f4a93885e 0x1a8600182030d42 0xc5254ac8cf1005 0x194c2c04a97822e)))) (q (q (q (w 0x2a6e1b983b69533 0x168a54ec50b0d3d 0x1a8c0014a9f8c2e 0x2a8607288ce8d47) (w 0x1a7a1a2c6f90689 0x264436846f98cd6 0x1b1c03e49918006 0x10ec07e847e8d8f)) (q (w 0x19b41d085ac9547 0x205c2df8808954b 0x2aa62af85a2954f 0x2632218c4310119) (w 0xa7c515498d882e 0xe961b383a49457 0xe8a319c4190c65 0xd9c1d343a386ce))) (q (q (w 0x14ce20b8532874f 0x15da297c4170a5d 0xd941ca457786d6 0xe461b28390872b) (w 0x8ca298c4170a61 0xa7446d4233807a 0x47601d811c91b7 0x10da08dc03b0235)) (q (w 0xe402f44138826 0xe4e1b2839280bf 0x28b221bc4171351 0x102c21149a98832) (w 0xdee1ae837a8847 0x147228dc40f0a35 0x104430e451d881e 0xdf61ae837c8c3b))))) (q (q (q (q (w 0x187a210c40b0841 0xd84223461f8822 0x255e2e88956888f 0x25f2516c2df04ed) (w 0xd9c4c7497d85be 0x2aae2dd8992931f 0x265a4dcc6011371 0x112c5034997894a)) (q (w 0x22d61b588b4940f 0x25fa4fcc36313f1 0x2c4db497f85be 0x293e51d8a4e936f) (w 0xa354c6a90005 0x1b1403e40038d5a 0x1b06360807c8d5b 0xb5203ec6c900f9))) (q (q (w 0x1c341ea42d58dea 0x1b1638b844687ab 0x19f2223c719088d 0x1ce4360467d8e76) (w 0x1af639e86bc8d83 0x1c6a364c73d0d9d 0x1cf435146cf8e7a 0x1bd639e87068d47)) (q (w 0x1c0a33ec73d0cf9 0x1cdc36947038e6e 0x1b8e39b86e28da7 0x1aa2362c7370d89) (w 0x1c9c00146a98e62 0x1f6393807c8007 0x111a1eac72707a9 0x1bec35c44478e4e)))) (q (q (q (w 0x1ba637d86e88d73 0x5a1b5c36b002d 0xf5c00b436586ca 0xda61b4801687af) (w 0x5a1adc35b002d 0xf8400b436786ce 0x1bee41b801687c3 0x5a383c835002d)) (q (w 0x214c00b470d8f66 0x1c6642380168e2f 0x5a38dc793002d 0x20fc00b47279096) (w 0x1cde3e880168e63 0x5a39cc81f002d 0x1dcc00b473b8fda 0x1dce42780168e7b))) (q (q (w 0xf9a00bc843002d 0x2c1f340138026 0x5600a83e68017 0xe721f3c74f07cd) (w 0xd7c1cf439d86be 0xe76206839c873f 0xe921cfc40d073d 0x10541d143a5882a)) (q (w 0xe9e20a83a68747 0xd6a3a7c03d11b5 0xfc1b3435b8e9a 0x1bee3a986fa86cf) (w 0x263a1f3c75507cd 0x1d443834755882a 0x1c363a1870c8e0f 0x1c6238bc7630e2d)))))) (q (q (q (q (q (w 0x1d0438d47198eba 0x1c9e3af87268e37 0x20ea398c7590e61 0x1d1439b47418eae) (w 0x1ce63a587388e6f 0x1cf239dc7470e75 0x1d843b9473d8e7e 0x5e3ad80168e7f)) (q (w 0x1d023a8c36508dd 0x95400587578026 0xf823b9c86704a6 0x19642da415582aa) (w 0x198c23745b18b62 0x4240a880ce8b6b 0xc8a084c2e7089a 0x158432b47938cba))) (q (q (w 0x1f4602680b88f67 0x11ba3f6c1550645 0x1a9a40fc4070806 0x2e241ac2cb059a) (w 0xf8241bc0590866 0xc9a41dc2e705ca 0x15b4332483f85be 0x28b402b808c9087)) (q (w 0x211e0858109026e 0x8940f886590625 0x94e16f8253040a 0x212e15a82ab14f1) (w 0x213e1ad86fb1195 0x214e10c8a6d0615 0xe4a46dc06d04f9 0x263e2c7858d0806)))) (q (q (q (w 0x14fa536c50b0d35 0x543ab4aad8a16 0x54009871a8eaf 0x540098806955f) (w 0x4c00a870c9563 0x2ad616d873e9567 0x1ce255bc0e505e1 0x2ae600a80130016)) (q (w 0x54009800b0e6d 0x2af621f845e9577 0x2aca55fc0130e31 0x2ace3dc86090016) (w 0x2b0628785171201 0x2ac2561c60b0d0d 0x157c2d24ab18016 0x2b1e381839e958b))) (q (q (w 0x10745604ac98d5a 0x135c3874acb883e 0x2b3e3578acd89a2 0x2b4606f84d908bd) (w 0x2b4e08c85310911 0x5400580130e75 0x68c3cf4ad58fe6 0x1f5c55d4ad78362)) (q (w 0x2b6630785ff1577 0x2b6e19b83390d59 0x16b256ec517020d 0x123a56fc3990c2e) (w 0x10ac3244ad395a6 0x2abe0058aae95c3 0x2ae2571c43b15a1 0x2c3ab4ab9904a))))) (q (q (q (q (w 0x2b962ff86848eaf 0x162a573c0410259 0x117a2e2c3810b8a 0x1a4a574c43d09a2) (w 0x41a575c411081e 0x10ec21f8aed9322 0x2bc6289810695df 0x2bce21e84b508bd)) (q (w 0x118257ac6110d09 0x118257bc36106ba 0x15021f9c45f07e6 0x199257cc40b081e) (w 0x119257dc36906d6 0xbea57ec3ed07d6 0x134429f4aff85ae 0x2c0e0c281269603))) (q (q (w 0xd04361419f833e 0x6c41a74b058686 0x2c260798314960f 0x1f02585c6030f41) (w 0x180c3ef4b0d8c06 0x540058abe961f 0x2ae255fc86f0c12 0x180c55f4b118c12)) (q (w 0x2c4e301867e957f 0x1cfa3abc8670ead 0x21dc00a800b0026 0x9bc1fc806490cf) (w 0x6b435643f984e2 0x2c5e335869a962b 0x117258cc44f0cc9 0x1cea58dc36106ba)))) (q (q (q (w 0x103c29d4b1d85ba 0x76c32b4b1f8816 0xf561ea872a83b7 0x19bc2b9822f0b5d) (w 0x158c353472b8b92 0x19442d24b218e12 0x2c962b0857e9647 0x5f60be81870a7d)) (q (w 0x195a593c43f08c1 0x194422e45dd8bba 0xdbc4804b298afe 0x1a4a595c46515d2) (w 0x1a4a56fc47d15be 0x185c2d04b2d8a26 0x2cc63178698965f 0x163a53dc66b14f5))) (q (q (w 0x1a8a599c3851242 0x232a59ac2d105a6 0xd9207bc0fb01ee 0x7c2465c2e105c6) (w 0x44c47d4b3784b6 0x110c45e4b398ce2 0x149c2184b3b8882 0x1c22218c5550ab6)) (q (w 0xb7c18a47038e06 0x2676160899c967b 0xc8a0f5c1eb04bd 0x2a4259fc2e7029a) (w 0x2cfc39f8a9185ca 0x2d0e10082f29683 0xd920f5c29d03d5 0x12942364b45871e)))))))) (q (q (q (q (q (q (q (w 0x253e2e8894e968f 0x2ac25a4c2130601 0x15ac2d94b4b89f6 0xb7416d8b44969b) (w 0x1a5a500c2fd1402 0x81c4034b2f965e 0x6940934b458422 0x20342748b4a969f)) (q (w 0x1a0434186011697 0x17ec5a5868296a3 0x144c29d4b4b8d02 0x2d56274868296a7) (w 0x2ada5abc39b0b41 0xa6c4d44b59858e 0x11fa14dc6490c7e 0xe1c2364b5b8caa))) (q (q (w 0x2d7e274846a96bb 0x16825b0c5710cc9 0x1041dd4b638ca2 0x2d9e33a890096cb) (w 0x11f25b4c44908d1 0x19cc5b34b6b8876 0x1b0435d806496cf 0x286c3318a8c96db)) (q (w 0xdb42bf4a1b891e 0x3cc0cb813e96df 0x144c28a89ac96e3 0x2dd6369810296e7) (w 0x169a5bbc0bd0205 0x17a41304b798432 0x834039828704fa 0xbc01a824284c3)))) (q (q (q (w 0x2df62eb88bc96f7 0xcdc5bfc3391201 0x2e0e05a83c49703 0x1a6a5c2c2190b51) (w 0x2a641774b87831e 0x20d406882f09713 0x2e2e36186ad0d46 0xbdc17780e11069)) (q (w 0x2cbe2858b2e971b 0x2e3e28a850d1201 0x4725c8c197026d 0x6cc1a74b93832a) (w 0xcc40d98900972b 0x11b25cbc34f0666 0x38c3514b998cb6 0x3f45244b9b81a6))) (q (q (w 0xb6c16e8806973b 0x2e86390851a973f 0x24025d1c39b0905 0x7641774ba58c32) (w 0x2ea60fa8b8a974f 0x191a5d5c05b078d 0x52c2664bad8baa 0x2ebe591847c8297)) (q (w 0x2ec604d80970a81 0x2ece31386670d31 0x2ac2519c5c31465 0x70c1ac4bb58a02) (w 0x181c107858c976f 0x10bc3234bb98ad6 0x2ef619a87e69777 0x2ed24e0c2b71381))))) (q (q (q (q (w 0x16ba5dac80d09da 0x2a925dfc6210ae2 0x28722b8c6210ae2 0x3ac48f4bc18a02) (w 0x2f162e189529787 0x1a9a5e3c1fd0551 0x194c2c14bc983f2 0xbc25e6c2ef1797)) (q (w 0x20d43518bcf81aa 0x29025e8c1f90402 0x2d2c4074a418ca6 0x91a520c8191482) (w 0x172c50f4b4b80ba 0x203c07589fc943f 0x261a4fec4390892 0x2f560758bd386e6))) (q (q (w 0x27f45ea88fd101d 0x19bc1894bd7893a 0x1f9c5edc22d17b3 0x15fa5eec2c5058e) (w 0x13c4238836d1426 0x20445e1880f0946 0xd3c0d1876d17ae 0x17044ef88131482)) (q (w 0x2f741784bc39032 0xb84028880697af 0xc64189823d0216 0x250c40d4bdf845a) (w 0x7cc5ef87e7066a 0x206a5f0c76d0546 0x2f84333866f177a 0x2f0c5eb80dd102e)))) (q (q (q (w 0x168a5dec809102e 0x512145c28f0516 0x24c0b1816b0976 0x2f1c049c07b034e) (w 0xb3441a86d90de2 0xa3e145820105e2 0x29042e0828b178d 0x27f424c846c8977)) (q (w 0xeec1b6839b1022 0x12ec0508099077a 0x374001876d0de6 0x2904402828f01aa) (w 0x203c10081f90b82 0xcc4356428f97aa 0x12ee1a7819b034e 0x12ec17880d50d4d))) (q (q (w 0x1b8c35644bb858e 0x16842d28297043a 0x1f9c59c88110736 0x69c3b684a30976) (w 0x202c1a7819b0346 0xa3c4ef8813100a 0x16541d28bd5101e 0x1d240fc8201177a)) (q (w 0xa3e40485c11482 0x128c23884f11031 0xdb4407876d0977 0xbdc2c180eb01ba) (w 0x170452089df1026 0x1ab24fec28f1012 0x150c29f80a10312 0x19fc40c4b39851a)))))) (q (q (q (q (q (w 0x204c0d58b39099e 0x1db42f8880b0976 0x39c1b686a7101e 0xb2c16680eb01ba) (w 0xbbc17b85830b02 0x20242e08a41100a 0xdea147c9fd051e 0x11542c1858107ea)) (q (w 0x914087899c8977 0x8b402e866f062e 0x12ec2dc85bb102e 0x1f9c511876d0dfa) (w 0xb2c16680dd01ce 0xbbc17b82c5058e 0x29044068749100a 0x267225dc28f0752))) (q (q (w 0x9140a0813d031a 0x63409e49fd845a 0x43c09f4bbd8282 0x2f5604c89ac9787) (w 0x67c09680991715 0x67e14681ab01ba 0xd3c15185d5048d 0x2f8602e81ab17af)) (q (w 0x1db246cc5d511b1 0x6ac1a7819f17c2 0x7cc14788051016 0x67e25d820103f2) (w 0x9044c288e710a5 0xd3c151842f0baa 0x35435386ad034e 0xcd419882f11036)))) (q (q (q (w 0x201440582c70666 0x2f8602e880d0e92 0x5025ebc1a717ad 0x20343a4822911ce) (w 0x212c4738bc297c7 0x1f9c5f1823d0556 0x1284406874917c2 0x614092484b80ba)) (q (w 0x1ad404980491716 0x20d414586a30db2 0x68c178834f059a 0x204c425876d01ba) (w 0x201440585bb033e 0x7cc14783a91482 0x7f43d6820103f2 0x10409240938976))) (q (q (w 0x19bc18d824101e6 0xb1416387e7045a 0x37414785cd03e6 0x205c0d1834f0546) (w 0x37417884bb0126 0x7f442587ac824b 0x7cc14781250eda 0x67e25d81f90402)) (q (w 0x63c425c6270d3d 0x23c11588531462 0x206c35682410cce 0xd3c19a83310546) (w 0x25143f3880b0666 0x1a9c0cf88130356 0x1f9c16382f101aa 0x1db4252805d128a))))) (q (q (q (q (w 0x24c40b85cd024a 0x12ec0f981f90402 0x285a049c28f100a 0x734218412589b2) (w 0x206c335895b0106 0x1742538bd715b6 0x67e40687491016 0x4b41a780990091)) (q (w 0x133c0cf876d0346 0x1f9c35186b5142e 0xb1416382cd106a 0xbc40f981f90402) (w 0xa3c1d4880505ee 0x203c092881301d6 0x1bf41bd40938126 0x143436e419f9446))) (q (q (w 0x10f41bb8b7c851f 0x117c2328ab1087e 0x202c26784f509ca 0x203c341880d100a) (w 0x7e410087ad16a2 0x10c606e82f703fa 0x22ea159c2b31305 0x3ac2c0880f0be2)) (q (w 0x7f417782f70ca6 0x24c40182b30f5a 0xacc218876c8567 0x3ac250880e8567) (w 0x235417b84e50ab6 0x18a430481fd1562 0x2eec48e87ad0c42 0x205c21782bf1296)))) (q (q (q (w 0x16e42e085bb1012 0x200c40687490566 0x512159c8190126 0x2d4440744318d4a) (w 0xbc40fe80eb0f5a 0x12ee40c82c705de 0x44c338849911f5 0xe9414788110d4b)) (q (w 0x67c35383a90e12 0x195416582cd01ce 0xbbc17b83f50be6 0x202c0fe8aab1222) (w 0x285c4078749100a 0xacc40984bb0fce 0x42c485428f8b2a 0xa3c5a887ac90a7))) (q (q (w 0xa3e50b880f1032 0xab4046810f0631 0x23845ef42bd857a 0x8b433782bd17ba) (w 0x12ec3f3828f102e 0x24c401880d0e92 0x5f426084308127 0x14fc16582cd0402)) (q (w 0x282c17b812702ce 0x24c3b680dd034a 0x24e1598813100a 0x2064147c4cf0d05) (w 0x158459040938126 0x134c287853e8567 0xc6616388dc857b 0x10c623086510afd))))))) (q (q (q (q (q (q (w 0x2bea25dc1fd1711 0x4c00583e705d2 0x19a44634749802a 0xf8439883670076) (w 0x231e3348b18900b 0x1a4a366c18b0d99 0xe6c28985a10c96 0xc46496831091ab)) (q (w 0xc8a3ccc799155d 0xd9c2d948e785b2 0x24b62b582150412 0x1de24c1c2e313b5) (w 0x90a4edc0eb01ba 0xd9a057c23f015e 0x95c0f84a4185c2 0xb841178316955f))) (q (q (w 0x2c86290869a9633 0x4b247ec49511f9 0x46a021c0e10086 0x16c123411b8322) (w 0xd841ae846296a3 0x2eee16e873896fb 0xe5a5ebc62b0d31 0x249a5eec3c70806)) (q (w 0x84438b4bdf85b6 0x84c49d4be1840e 0x2f8e26c853e9277 0x1545f2c215048d) (w 0x46e066811a97cf 0xc5a5f4c1f50d4d 0xe241e34beb845a 0x2c8c2404bed80aa)))) (q (q (q (w 0x268c32f846e97df 0x1c2e170870a97e3 0x2fce15a804d14c9 0x2fd611f802d0489) (w 0xc5a41fc11b107d 0xe525fbc03b007a 0x2fe6236846b0802 0x15b427e84eb0015)) (q (w 0x2fc64d1838f17e2 0x2fee103821106d1 0x22f2501c44d1406 0xbf25fec37106ea) (w 0x27ba483c02f120e 0x5da4f7c5bd0abe 0x107c2a04bff829a 0x107c0d985429803))) (q (q (w 0x114408b84929807 0x2b162de8ac4980b 0x301e2b982270b5d 0x2952604c04d048d) (w 0x2a340464c0b85be 0xe8e01f83a2981b 0x303e331830d0925 0x2d32608c5ff0d01)) (q (w 0x174c4cc4b4d8b8e 0x174c4d54999870a 0x304e16f83129357 0x3056116866f1699) (w 0x120260bc6590b19 0x1c3f64b6396c6 0x562008c2e70022 0xc8c05c840902da))))) (q (q (q (q (w 0xd4016827904f6 0x160213cc06b000e 0x1c5a13dc55f0b7a 0x1fb643d80150026) (w 0x30661ba82010b05 0x1a0260dc0fd169d 0x9541924c1d8c02 0x4765de811c983f)) (q (w 0x160a610c21105f9 0x308e2af85bd06e6 0x1fb643d800b0fd9 0xd3c19581b30d59) (w 0x1cc0a68716984b 0xe92613c17902e6 0xfc1d343a5807e 0x1d5601f8754874f))) (q (q (w 0x2ac25cfc2d9173d 0x182c5864ab1901a 0x2f163018bc4961b 0x30122b8c5c90ae1) (w 0x19c44c14c058ce2 0x2ace3058ab29307 0x2cda2e2c56b0b89 0x15ac4e54b3785ca)) (q (w 0x275633889d49397 0x2f9a614c66b14a9 0x174c5f64be78ba6 0x16f62de89f497db) (w 0x282a4fac65d181d 0x18344e04c0f8592 0x24ee2e9893a9383 0x26da496c5c71259)))) (q (q (q (w 0x19c456949ab9356 0x2b4e1b08b3a936f 0x67a130c00904c1 0x170c5dc419f86ba) (w 0x2b062078ac09677 0x2dca5c7c40f171d 0x103c5654b73881e 0x2ee61ae8bfc9597)) (q (w 0x2ce24fec5cb13f9 0x2df45954b3995f2 0x105420c85b09657 0xf401f85b096fb) (w 0x15d62ba8b3697fb 0x4247ec44911f9 0x19ac5c34011801a 0x2bbe1b08aee966f))) (q (q (w 0x1f1a423c00d108d 0x17c4305858103fa 0x30ae274867e970f 0x30b61c284a51241) (w 0x162a617c9210b15 0x53c2664c318cbe 0x30d62f483269867 0x219a61bc14f02ed)) (q (w 0x219a61cc60d0bfa 0x1fea61dc6050bf2 0x30fe44f8c3d866a 0x310636386d5020d) (w 0x1a0252dc45114b5 0x17ec56a4c438bf6 0x1a045e084ed188b 0x13b43414c478d06)))))) (q (q (q (q (q (w 0x312e2f483209893 0xc8a626c2110601 0x94413e4c4f829e 0x7cc26789f298a3) (w 0x3156108873a98a7 0x1a4a62bc07d0e65 0xb6c58e4c59852e 0x316e0398286963b)) (q (w 0x1a1a62ec5b505fd 0x7f417b4c5f8bf6 0x5d60a7817498c3 0x1704218c3730861) (w 0x3196311864498c7 0x1ffa633c1fb1069 0x173c6184c47988e 0x1a0a634c46f142a))) (q (q (w 0x183c56a4c6b89f2 0x2af2636cae50d0a 0x39422f4c6f81a6 0x31ce073883498e3) (w 0x1a0a63ac2d905f5 0x102263bc681080e 0x7cc2c0440989fa 0x26464c88b7698f3)) (q (w 0x1a8a63dc0ed01b2 0x5263ecb1b01b2 0x2df263fc50109da 0x7f45554b7d8b96) (w 0x320e0fe85809903 0x1f5c16c8c7905f1 0x31e62af85bb1906 0x31e2641cc810fad)))) (q (q (q (w 0xafc1a84c798be2 0x20341948824990b 0x17c457f8c82901b 0x1fca641cb7d10e6) (w 0x31e46428c83101a 0x21cc1ee83df157e 0xa9c3614b7d96fa 0x21da641c6f5054a)) (q (w 0x27ea5bec7b916fa 0x16b411949fb846a 0x106433082d705b6 0x27ec17c84150116) (w 0x1fca045ca3b046a 0x21cc63c880d125e 0x22c1a585cb0472 0x8b419a87f28117))) (q (q (w 0x8d60fe8aab10e6 0x105c20c869d10f5 0x22c11a87d685f3 0x22e3dc85f105f2) (w 0x22c4378abf1875 0x22e5be83dd07be 0x22e0458c851049 0x30e211ac0bd0615)) (q (w 0x22c1ee82f98c16 0xf761b985868117 0x16921efc49911d9 0x82c180441588f2) (w 0x10661068c5a882f 0x1ac23dcc1f30601 0xa9c5ca47d78366 0x2402406cadb0fe7))))) (q (q (q (q (w 0x3944e948258142 0x21ce27c868690df 0x22e43b808b0d01 0xc5a43bc6711389) (w 0x84c4a7487b8216 0x28ee079848293f7 0xda25bec51311ed 0x31cc17b4b95889a)) (q (w 0x316e289898a9873 0x11f2639c07302ed 0xd41ca4c798736 0x19c416f89c4990f) (w 0x32261b683c6938b 0x2722645c2d71199 0x130c4af4c8d86e6 0xe8424b88ed136e))) (q (q (w 0xb7c18b49b78cbe 0x13a427d8798991f 0x13ac4334c9189fe 0x324e44287a509fa) (w 0xfb629f83ed0a81 0x1ffc3fa84ff0f15 0x2c3430387c4992b 0x325e1c48364961b)) (q (w 0x30ca64cc0f31679 0x125c4534c33889e 0x2c405b82449937 0x26ce49689b28163) (w 0x32762c2836d08e1 0x4c00583e715f5 0x11c264fc08b14ce 0x131c0ae4ca1871a)))) (q (q (q (w 0x2320aec17102f2 0x22c4bf408d8116 0x22d604588b492ff 0x176a161c08b0585) (w 0x22c53c45db8116 0x256e045895a94f3 0x211a00ac08b0029 0x22c00948478116)) (q (w 0x2e045800a8027 0x27f24cec08b1339 0x22c50d49fd8116 0x2fc60458bf09437) (w 0x1d22606c08b1819 0x22c36647498116 0x22e0458c7e8d9b 0x2ea263fc4491935))) (q (q (w 0x12d428e4ba983f6 0x1ca428e4c9b8a86 0x32960d8812a9947 0xef2653c4fb1571) (w 0x8641884ca986da 0x32b61468b8a9957 0x1d5a657c1850255 0x1a0c3008cb189da)) (q (w 0x226427c87a69967 0x21fc27c879a996b 0x32e62f283e6996f 0x32ee01d803d0621) (w 0x14b465ec62b0119 0x2c4265fc69b0d32 0xb7c3324b118bf6 0x330e00a87069983))))))))) (q (q (q (q (q (q (q (q (w 0xd92650c4fd1941 0x10cc5274cc5870e 0x331e307867e949f 0x4c00a800b0e4d) (w 0x4c00a83649993 0xe3c1c583e71997 0x2c00a8016999b 0x543984ccf8026)) (q (w 0x331a668c00b0026 0xb8c5204cd389ea 0x335622886649483 0x13ec66bc4e90fd9) (w 0x246e4db891a99b3 0x5dc0c680a703a9 0x33342c7418d82e6 0x336e1b689a4936f))) (q (q (w 0x337622a8c911925 0x337e1168a411699 0x1992670c4fb199d 0x171c2b589a319be) (w 0x16cc5fa8a4099c7 0x1642672c661045a 0x184c42a4ce78bfe 0x140456a4ce9856a)) (q (w 0x311c3c54ceb89da 0x172c31385b0988f 0x16dc3aa85ae99db 0x33be28f87ec8eab) (w 0x26aa678c0510279 0x8b41884cf38b8e 0x33de0e0814099eb 0x33da67cc0590119)))) (q (q (q (w 0x43c0464cfb80b2 0x2fdc18983150462 0x33f602581408463 0x33fe30b850b0d39) (w 0x256a4aac22512a9 0x8bc2d94d0197ee 0x341630885909a07 0x237a683c0b70c81)) (q (w 0x11c215dc2bb0382 0x18c43aa48df89fe 0x34264ce88ae8c63 0x2c00980150e31) (w 0x34360e0808c9a17 0x1cf2687cbc90d59 0x12644b44d118026 0x254610789509a27))) (q (q (w 0x1a5a68ac5291865 0x172c45c4d178a52 0x11b40178bf89173 0x72c0dd808c9a33) (w 0x576036815c8377 0x11b20e5c43314c1 0x14040054a61871e 0x2c00a8d109a37)) (q (w 0x337a68ec4fb1a23 0x337e330822d19e6 0x33ce1dc8989008d 0x1f0a68fc14d019d) (w 0x17409e4917922e 0xb401a83c69a43 0x340e2b98d02805b 0x348e17e821117f1))))) (q (q (q (q (w 0x45c067898d1809 0x42c4ba4c0588a2 0x2df43d0497585be 0x19841894b7d9116) (w 0x19bc2e58d258b66 0xd44e54d27845a 0x34a65e286030726 0x29c61b98a711399)) (q (w 0x34ae280807502f1 0x201a58cc66f1631 0xcbc40c4d2d919e 0x34a62008d289a5f) (w 0xbba698c32f0f19 0x4943d24c399872 0x34d633987089a67 0x1cc269bc2cd0205))) (q (q (w 0xaec4bf800d000a 0x103456442bb9522 0x34e62898b6a9593 0x2ddc08180c705e1) (w 0x2f3e1668bce9a77 0x66e0cd81a70d59 0x5cc342814f1621 0x6a46004d3d89fe)) (q (w 0x30060898cf48353 0x7cc17782c50625 0x19bc02e85cd128a 0x8b46094d3f845a) (w 0xcbc4084d418cde 0xc4c33087549a87 0x8b433786930c2e 0xe8c69347558a26)))) (q (q (q (w 0x1f2a693cc011a7e 0x1f946a08d45865e 0x19dc3aa4d279a4e 0x35064148d411006) (w 0x349c41588331802 0x349e26c8a429803 0x22126a3c32f1029 0xc4a6a4c88f18b6)) (q (w 0x19bc60082d7045a 0x352e27681729803 0x1c6c39b81250e81 0x353e3048aba9a9b) (w 0xd3a67cc03919f1 0x1b4c4064d51854e 0x526a9c3391a76 0xc840a7825b1782))) (q (q (w 0x49443e4d558646 0x1e1a6abc7db0f3a 0x1e526acc1251aa6 0x35763d18d5b8736) (w 0x346a6afc5010fd9 0x6dc0b84d1b89da 0x20f4289847c9ac3 0x2b6a6b1c35f06c2)) (q (w 0x27c0da4b7596ea 0x17ec2768cce9acb 0x35a61cd8d389acf 0x1446b5c32f100d) (w 0x35b629f8197026e 0x20226b7c32f102d 0x8a41884d71865e 0x6dc6bac08d1ae7)))))) (q (q (q (q (q (w 0x1402881370382 0xb8416f8d6b1aef 0x12a4089887705c6 0x4943d14d7988aa) (w 0x21dc2544d7b8fc2 0x1a2c2d14d7d88aa 0x13646984d7f8c96 0xb7c249850b1ada)) (q (w 0x35f433182e305c2 0x12a40898671074a 0x35b66008d7908aa 0x6dc6baccbb1ae9) (w 0x1746bcc1370382 0x11fc6a9870c9afb 0x10ec29f84cf1586 0x1d4c39887370a26))) (q (q (w 0x2340068005001e 0x90a6c0c303145a 0x4da6c1c1f30baa 0x259c6ba8d858382) (w 0x36265c8853e9b0f 0x354c3d68ac3099e 0x202c529843b08fe 0xcbc6c387cb1022)) (q (w 0x17424f8303023e 0x133c5614d879ada 0x11fc29f8d591b17 0x10ec28981250f2e) (w 0x35645f187889ab3 0x2f8e22a8d570a26 0xc0c08f8d871722 0x2e466b6805d093e)))) (q (q (q (w 0x79c12380310e61 0x1742ea899d106e 0x350a6c3c98b1ab3 0x361c046898b1816) (w 0x302c6ac808c9b1b 0x36342898d430a26 0x363e62d888c9b1b 0x9646688d2b0e61)) (q (w 0xc8c190814f04ae 0x262c0468d431b23 0x356453c4d879b0e 0x23226acc31d1b22) (w 0x1f6c6ac88111b06 0xc3c32e8d870a26 0x127c07981311b1a 0x2e4401d810b021e))) (q (q (w 0x355a6accd6d00ba 0x127c22a8d5918b6 0x2e465c880f31ada 0x3432602c2e31809) (w 0x343609b8c5b836e 0x1f8a6acc5d50489 0x262a6c1c7a5024a 0x223c2898d7d01e6)) (q (w 0x2e446b6849f1b06 0x35b6197880e9723 0x12646bec87705be 0x361602b8d849b07) (w 0xee23a8c3690ea1 0x23fc2544d878736 0x36565c88d831b27 0x1d4438d84cf11e9))))) (q (q (q (q (w 0x2f3c687891091eb 0x21643ce888b083e 0x11c6c384209a1f 0x91c35987110b72) (w 0x11e04780b30d82 0x343c023896103a5 0x11bc1b6838f006a 0x14fc2a083ed099e)) (q (w 0x14409b819715f2 0xc5432d88f50032 0xce419b892b1976 0x11e16f811f1ac6) (w 0x289c0d483ed16fd 0x6ac46a86190c36 0x1e243ed839b0b7e 0x2dfe3e787d50fa6))) (q (q (w 0xaf434986190e1d 0x2be43ce8b670d62 0x40c5d14d0f87da 0x2b6c38a86d30842) (w 0xce419b8d0f0d62 0x2be4047854107da 0x211c0848197011a 0xc0c08f800d0176)) (q (w 0x28b40238d979ac6 0x2e9446a404796fe 0x20244088aa7083e 0xcdc57c854107da) (w 0xce40d582bd065e 0x12a46b180471a62 0x2e446008d951b06 0x253c5e3889a808f)))) (q (q (q (w 0x1f40f986590de6 0x2b6c19b8c39062a 0x6ac0d4834f0672 0x35bc16f88ff0f46) (w 0x2124438888310be 0x2e4460080470fc2 0x124c3318876808f 0xe946c98671174b)) (q (w 0x364e023850b1802 0x39c2a184db13f1 0x194c2b282f11596 0x1a4418882190b46) (w 0x16fc0d58bcf066e 0x1f6c41e88590f3a 0x143c2078d83111a 0x30040238d930a26))) (q (q (w 0x361448740479722 0x24026c9ca2d12ce 0xcdc0508b671302 0x15041f683391303) (w 0x1e6c0d582bd069e 0x144c197880f1b26 0x21f444188651072 0x3004023849f094a)) (q (w 0x2e8c40840479722 0x364e6b7832f1012 0x294e6c9832f14a5 0x6a419c83371a1d) (w 0x364e42c879d0356 0xd3c2a083ed1049 0xcdc0d583390c32 0x11042068d5d0d26))))))) (q (q (q (q (q (q (w 0x364c23f84830c9a 0x2fa415444419ac6 0xbc417786f301ce 0x195419b8adb00fa) (w 0xd3c23f83390352 0x22343d181ab179e 0x1f84424887110be 0x159c54244418882)) (q (w 0x86411285a30e62 0x20f461c81f3047a 0x29e44be87bc8de7 0x1bcc56d808f054e) (w 0x2f3c4ef82a30d22 0x1f6c42c879d0b7e 0x11042078513111a 0x12a4529831d11fe))) (q (q (w 0x256c0188836904b 0x9140f3830f0e82 0xb7c2ea899d048e 0x2094252832f101e) (w 0x42c08781310266 0x11c079803b0226 0x35d2018cb911802 0x2b6a023cd8512ce)) (q (w 0x2be42a0834f0142 0x23d40288137032e 0x2182098c92b1976 0x1b4c09848258736) (w 0x2dfc6cb83391a76 0x22845168303023e 0x4c669780470882 0x4c441bc513111d)))) (q (q (q (w 0x30046c184a911eb 0x221253cc0311722 0x20942414a85894a 0x20dc69dc8a1111e) (w 0x29e40798113106f 0x2e446008031150a 0x29e60db808c8063 0x2caa542c0511a19)) (q (w 0x1e3c26c80eb0352 0x1ce43498619150a 0xb8c33b833f067a 0xc4418a88030452) (w 0x24e441089c51976 0x20bc4118671093e 0x1d2c686433d9802 0x12a402e83110452))) (q (q (w 0xc43e68455067a 0xc4410c8bae867f 0x20842df839b1657 0x126425288291723) (w 0x3004417833f104e 0xcf4413433f8062 0x349c414433d8932 0x209c2528b90975f)) (q (w 0x1e3c19e8829175e 0x1f34600882f067e 0x262c414433d8062 0x12945d18820867f) (w 0x44c414833f104e 0x3004417833d01e6 0xe945d2433d8062 0x20a43388113093e))))) (q (q (q (q (w 0xc419e850b0a26 0xb5c43b40319802 0xc657f8030867b 0xcfe10382110e61) (w 0xc0410382110e81 0x81c10887389723 0x2e964e288129747 0xcbc4094baf865e)) (q (w 0x8726c1c0471a1b 0xc426cac6a30dc2 0x2cac5bcc69116f2 0x222442d85bf0736) (w 0x29e66c28a789b33 0x8642dc86190b45 0x7cc18882470e12 0xa8c0158653106a))) (q (q (w 0xbc417b83f309aa 0x3ac50b834f1262 0x204c5168a790f3e 0x4dc21d8197065e) (w 0x3664252805d10fe 0x22243ad884110d6 0x8f2498c895175e 0x8644ce8baf91c2)) (q (w 0x120432a86510b4a 0x1d6c42d85bf0736 0x2f9a6ccc8890fba 0xb346ca4d9b933a) (w 0x157c32b85a30596 0x1a443478d9b1126 0x1d6c4208019066e 0x7a60f483209b3b)))) (q (q (q (w 0x7a46cfc99d0479 0xc0c6ce8017044a 0x7a616f882b0eb6 0x224c4aa8d9b002d) (w 0x7a43ad85b90b76 0x10ec4c5882b1a1a 0x22246cc84a510fe 0x44c085810f0266)) (q (w 0x22543ee893101e6 0xc6018882b1802 0x24c61038211002d 0x8f2018caff0061) (w 0x2df44404d998452 0x1f4c6b487d896fb 0x2246ba4d9d8fb6 0x30146c28717150a))) (q (q (w 0x19c408989390ec6 0x22643f281250f4e 0x127c44383a5067a 0x10cc4ad4c058932) (w 0x914123830d005a 0x3686087805d133a 0x1c5a6d1c7630baa 0x35e40858da30e16)) (q (w 0x26741224da380ba 0x369e3b18da58baa 0x36a610285db0479 0x43c6d1830f1b4d) (w 0x12a43d3805d1af2 0x30141d38455024a 0x368e01888991802 0x27e407881d90b49)))))) (q (q (q (q (q (w 0x110c05e84809b4f 0xfac0158da7017b 0xee41dd88c9119e 0x35e402380411036) (w 0x21e4428811f02be 0x14544c840478736 0xbc423e848101ce 0x169432986510ace)) (q (w 0x1e9c5e783110432 0x2144181811f008e 0x11e1cd8a270b7e 0x86447087631b3d) (w 0x120432a86510b4a 0x16fc079810f0266 0x221c25288630736 0x129443180471146))) (q (q (w 0x22444518da3110e 0xc444c8c01180a 0x264657f87e491c3 0x2752018c03111c2) (w 0x2c02470c6631482 0x106c2a14b018a1e 0x301605085409803 0x15041f688a91301)) (q (w 0x6ac289834f0672 0x367e1fa819e9303 0x144c23f4da38596 0x2a4402587309b4f) (w 0x2b40464dab92fe 0xb7c09e813b04ee 0x14e0298a409b5b 0x29061c285cf0785)))) (q (q (q (w 0x21dc09e80530749 0x14e33881131436 0x36be1f688a91201 0x33da6b0c1491ac1) (w 0xb7c43b897f1b56 0x36c6047897e9b57 0x1b7621d86dd13b1 0xdcc2678b130fbd)) (q (w 0x220a6d9c46108be 0x61423f4d7b9af6 0x36de30588ee9b6b 0x286a653c4e9194d) (w 0x10cc1e54a1b8226 0x36ee21c847c9b73 0x34e251dca3b1655 0x2bea595c79b1aba))) (q (q (w 0x91c09f82150216 0x267402b81c103ce 0x302c5fb8965011a 0x294a5fbc5d105be) (w 0x104419787ad1aa6 0x36f66b88d4311aa 0x35bc6de832f154d 0xc0c08f8bf71a8a)) (q (w 0x2fde01883a51436 0x270453b80510725 0x36dc10785d112ae 0xe6c51d4bf797ee) (w 0x144c6dfc5bf1b7b 0x222c44d885d1b83 0xc41d28a1b17ee 0x370e085813c97ef))))) (q (q (q (q (w 0x25544998bbd1b35 0x366e02e8dc30ba6 0x2326c6c0f31b19 0xb7c605896519f6) (w 0x366c19788151b8b 0x2fde65d803117ee 0x371e2898b090881 0xb7c69881251ad9)) (q (w 0x355c6bd8d9d1b8e 0x42c3798ada9adb 0x256c18a808f00ae 0x20446c982df0d22) (w 0x277c5e782a3065e 0x21a441e879d0b7e 0x36763ed8859111a 0x35aa6e4c2df1b8d))) (q (q (w 0x198c17182e114c2 0x35ae6b68dc91b8e 0x2dfe2898b7f0fc1 0x36746e48d6b1a8d) (w 0x32ec01883a51436 0x242e089890a9ad7 0xc526b6c03100a5 0xe2449988cb0216)) (q (w 0x1742e989550792 0x1e844c0888a9b8f 0x372e44d886d108a 0x35ac6b683a71b8e) (w 0x2fde65d803117ee 0x35ae1b981fd139d 0x2594046805719ed 0x36f267bc2df1816)))) (q (q (q (w 0xcbc6b78809154e 0x2a9e67b8d430a26 0x16ec1cd85131475 0x33de3f087d30fb6) (w 0x27a644689e90f79 0xe9450d8cbb154d 0xcbc0494aa78062 0x2a9c6ce8dc91a62)) (q (w 0xc41d28a1b19ee 0x4fa553cbf71976 0x259404681c11b1a 0x21f46a182df1816) (w 0x4f26b7c05d1b86 0x203c4c58d8d81e6 0x144c1978dc51b3b 0x256a6b7c05d1ade))) (q (q (w 0x13fc67d846b0cc6 0x32ec01880531ade 0x16ec2d24d6f954e 0x286c1cc8d7b0abe) (w 0xc4410c8bf71216 0x44c0188aa700ba 0x32644c5490b9ade 0x10344c0879b1a62)) (q (w 0x35ec2dd8a3b1ac6 0x343a64ccd570a26 0x86404785a30d22 0xa2c16f831312b6) (w 0xcbc0d589df1022 0xa2e6b1879d0672 0x3684687c1e71265 0x365c08785d5133a)))))))) (q (q (q (q (q (q (q (w 0x34c416f8c0b062a 0x144c51d840d1302 0x157c02e8d630516 0x42c662428b8b76) (w 0x106c3858315078a 0x6ac04982df0a82 0x22343d1832f0a26 0xa2e1d3805d0516)) (q (w 0xa2a662c5d51b71 0x35bc4858c991976 0xa2e0188bf7154e 0x106c5fbc5d50795) (w 0x144c0d58c998a82 0xe9c14587db0f12 0x2a9c02e8d6f1216 0x2554398428b8062))) (q (q (w 0x33442ff85d11452 0x222c58984ed0a02 0x120c1cd88569217 0x36044874aa79316) (w 0x197408f896504ee 0x4fc0e081970ce2 0x363455342778062 0xc46e1890b0a26)) (q (w 0x2a9a698c6710cb2 0x42c0978d910a26 0x25940468a2d01e6 0x15c01c86710cba) (w 0x203c6b48808825f 0x34c40978d43065e 0x133c5894d318ce2 0x217c28986dd1ad3)))) (q (q (q (w 0x34c4441889b111a 0x162a36ec28b0ce2 0x1b72698ca290726 0xc4145865b141a) (w 0x28a44aa89328dbb 0x262c44085d30c06 0x196413b80f30076 0x144c018805d1b86)) (q (w 0x354c4a887ac9adf 0x2054405898b0ba6 0xc0c08f8d6f101e 0x354e19785130cb2) (w 0x174c1e48955192d 0x19646a9890a992f 0x370c32d8a0d0ce2 0x1f7a485c03100ba))) (q (q (w 0x370c4858745192e 0xe9c01886dd00ba 0x36aa36ec28b0ce2 0x370c13b89e90076) (w 0x350c43e812f06e6 0x19c467b803110b2 0x202409782769217 0xcbc51d80f30736)) (q (w 0x16ec4858513154e 0x242e01c813c825f 0x205c07989671b5a 0x4bc441832f1b1e) (w 0xf22097c6710062 0xaec4f4836d0baa 0x1741d380311a86 0x369215dc671025e))))) (q (q (q (q (w 0x9dc4b2803b061e 0x367413bc05d0cba 0xc415d8513065e 0x351215dc12f00ba) (w 0x1b7409782bb04ee 0xa2c32d8031141a 0x6ac57c8980825f 0x35ec5958d6304ef)) (q (w 0x26043cd42bb9aae 0x2f8c41c88650dbb 0x3534085813f032e 0x174c1e489550712) (w 0x35ec5be82bb00ba 0xc4181811f1aae 0x4bc1458671074e 0x1cc4104823c92cf))) (q (q (w 0x19c409e810b061e 0x1cc24f4c65b14c2 0x4264958d750212 0x1cc40468209155d) (w 0x424085810f061e 0xa8c65d89e900ae 0x298419789df1022 0x197432c888b0f3a)) (q (w 0x28ea084c6710cb6 0x9dc3ca8d5d0b7e 0x19c46b181090a26 0x2f3c19c8b748213) (w 0x1e8c28981a90882 0x424438888d10be 0x4263388303023e 0x19c40848b7f0fb5)))) (q (q (q (w 0xe142e983c88213 0x42402e8dcb04ef 0x19c41d3803112ce 0x9da084c12f0516) (w 0x2dc44c5496780ba 0xc4181811f17c6 0xaec02e8d570a26 0x1b741458671025e)) (q (w 0x16ec51d8d63081a 0x19c46ab8d7b0a26 0xaee084812f0516 0x2ce436ec4cf08d5) (w 0x2fe2379c2a30de6 0x42c37989e980a2 0x1a442d182190622 0x20f42bc8d93179e))) (q (q (w 0x6ac2dd834f0abe 0xc3c6ac46f38f3a 0xa8c379805d027a 0x22343ce81ab069e) (w 0x19c432d80310fb6 0xaec084812f0516 0x26744cb8d0e8de7 0x42c087888d8baa)) (q (w 0x1e5402e8d210076 0x28ec206839b1302 0x2f1a557c5130b76 0x2b6c3608c390dde) (w 0xce41a780a1066e 0x21c43d181ab0a82 0x144c1d38d63155e 0x6ac02e8c98955f)))))) (q (q (q (q (q (w 0x144c557878916fe 0xe9c01882bb0de6 0x424097828b0ce2 0x4be02e888c8213) (w 0x22043ef81250f41 0x24e467883668517 0x19bc0898a1b1306 0x304c6a142bb845a)) (q (w 0x201a379c22d0cde 0xc5c6478cf105c6 0x193423f80f31272 0x1bcc2898755065e) (w 0x42415d822d0cde 0x24b44a241098062 0x1bce116866f0b8e 0x144c23f864d0ea9))) (q (q (w 0x209c21c8a0c8eab 0x4f4079898b08fe 0x144c6df882100ba 0x42c087812e911b) (w 0x349c413812f9a42 0x144c6df88210e96 0xe9c414888d0f1e 0x1f34018882f1ada)) (q (w 0x223415d8d40911b 0x2212084c0310212 0x3522446c7e31a66 0x17409e892d81e6) (w 0x144c4508dbf10c2 0x232c2364945911e 0x4f402883150cc6 0x2346058d2e9307)))) (q (q (q (w 0x260c08781410382 0x2346058a529437 0x43c50d805700ba 0x32ec4a2898301e6) (w 0x25160848d6d0062 0x35b449680310279 0x6dc09d492d8212 0x20dc0798a2d011a)) (q (w 0xe402b805d1a5e 0x4246b68031125a 0x5b43c98d2e906f 0x5b632d846b0282) (w 0x294c1b282090ae9 0x23d4079810b061e 0x14402e8bf9199a 0x11b4275816d0072))) (q (q (w 0x251432d883708d6 0x5b60848d6d0062 0x15041f6808f13c9 0x10340a0819703a6) (w 0x43c22084830752 0xcdc19c813d01e6 0x34ea187c88f0a26 0xc3c02e813101e6)) (q (w 0x5b4446888f0a26 0x4c608480311ada 0xc5c67882e30e7d 0x5b6116866f1632) (w 0x223c0b680f30ea9 0x42401881310576 0x3482084c1091062 0x36fc4c5885b01e6))))) (q (q (q (q (w 0x12040798b788263 0x10ec42d85bf0736 0xc4084887f0262 0x370c0f48d0c82db) (w 0x20ac02e813d021e 0x366c44941e98b76 0x10ec098816d03d2 0x22543ee875b10fe)) (q (w 0xc402981091112 0x216c67d895a8263 0x10e432d84810736 0x360c50680f30cc6) (w 0x2254415875b0262 0x42401880531112 0x16ec15382028263 0x8741a785a315b6))) (q (q (w 0x1c3c373819b0c32 0x1abc00188350dbe 0xcdc230802b1446 0x135432986550596) (w 0x285c17882f709ba 0x2d8a0b6cbcf01d6 0x16fc5bc80f30d22 0x216a0cdcdbf0736)) (q (w 0x22241d3819b025e 0xc0c0b6887f00a6 0x1d6c420886b0062 0x4c43cf88951056) (w 0x42444b81090fba 0xcbc60988128263 0x4c4116866f1056 0x278c2c141098212)))) (q (q (q (w 0x42657f81088263 0x81c5fd836508d9 0x4f417e8c210076 0x84c5ca8bf882db) (w 0x14401c82fd040e 0x370c0b641e980ba 0xd3a0b6c2d703d2 0x218c2ea82450546)) (q (w 0x1204046839b0452 0x2ef407981970382 0x228c3b18d790282 0x1e9c02988910876) (w 0xc44198899024a 0xa2436341c18212 0x2ddc09d86d514f2 0x3cc29b841f08be))) (q (q (w 0x11f451c83bb0a2a 0x17443185bf0736 0x224421d81c10082 0xc0c08f88a300a6) (w 0x1e9c3b188790062 0x7060848899024a 0xc4084876313f9 0x2e1c33f41e98382)) (q (w 0x135c26882b3114a 0x276406c80ed099e 0x227c2e08373123e 0x17443183a3169a) (w 0x8b415d889103d2 0x214401881c10cde 0x2644084889910f2 0x70608488870212))))))) (q (q (q (q (q (q (w 0x7a616582cd01e1 0x169401381d901e1 0x194422182f105de 0x11c07984810caa) (w 0x214408f85bf0736 0x80c09788628407 0x228c0298891074e 0x1f9444c84550ec6)) (q (w 0x2f32097c15f02da 0x1f1c1b6820383fa 0x17044528db711be 0x218c1d18b4d113e) (w 0x19bc11682bb1a7e 0x7040b687e5025e 0x2ce2097c1090062 0x133c07381d90d4e))) (q (q (w 0x11ac17882ef0b4a 0x120421c86550ca2 0x1154428804701e6 0x16fc1cd8bcf13be) (w 0x22440b687e50356 0x228c43183a50d4a 0x74c05a8bf6808f 0xe9c02e8141177a)) (q (w 0x1e9c44c804700a6 0x20cc01881c1025e 0x1445d740478212 0xc4c0858717058a) (w 0xd3c1518cf50e16 0x6ac023866f045a 0x20cc44c812f0f4e 0xc40e0816d0fca)))) (q (q (q (w 0xd423640318212 0x114468f404797f2 0xcd419787e680a7 0x195c34685a28213) (w 0x27604e8c04825f 0x352a0e0c2d90cc9 0x43402942bb829e 0x359429d405385ce)) (q (w 0x2c4c418430f8a7e 0x158c2b08ace862f 0x11860d087d68883 0x175c5b3861d1659) (w 0x13ec29d8ab9083a 0x144c40e84cf09d2 0x14de41186b10e6a 0x17da2bac4e919c1))) (q (q (w 0x133c18b43d587aa 0x53460f8012862f 0x17ec55945f785ce 0x1d562fd87568dbf) (w 0x1a0c63b868109da 0x446088848a8ec7 0x164a3c9c0d91579 0xfbc1ea47d78712)) (q (w 0xfbe2748ccc87ab 0x2a41bc4ff1625 0xda41908ca104aa 0x2a44331844b089a) (w 0x20d40fa82ee90b7 0x28a4104873a911b 0x15b42ff85d1129e 0x1b0a46fcb1319d6))))) (q (q (q (q (w 0x3b43f9c6a30fe6 0xbbc17b82cb059a 0x2cfc46f8c3f03fa 0xcbc3f38339066e) (w 0x1fc43f581250f16 0x81c62a48df8fd2 0xbf247ac30111f2 0x24b6109894f0cc2)) (q (w 0x2344a2c2ab18a1 0x33ac0bc8a25036e 0x1cec10680731372 0xcbc3f38a91167e) (w 0x49446f878b0f56 0x237e01887e90e8e 0x256e3e48c750211 0xc43f487f511be))) (q (q (w 0x260e1078c1691bf 0x264646f83350f5d 0x1b54082831702f9 0x3b406c81f50d52) (w 0x207408f82f105de 0x25c654417d88e6 0x16fc2a1856d19ce 0x140410f841f1572)) (q (w 0x2c4c37386ad09da 0x7d418b80030d4e 0x1e3c07680d903e6 0x49417882ef0616) (w 0x207441182c702fa 0xaca04bc3410686 0x3b406c85f509a2 0x22fc1ee858314e2)))) (q (q (q (w 0x20b40fe85c106e6 0x208c24f8821012e 0xc5c187417d903a 0x40469388230682) (w 0x1c0a4f1c5131316 0x24442c2839f0be6 0x135c268845b0566 0xbcc0768341061e)) (q (w 0x3fc4f1882d03fa 0x349c69c898b0202 0x12a441483a90a26 0xcd4411881d02fa) (w 0x237c163811f1322 0xe7e19a882682fb 0x237a0bec8df02fa 0x15b44a74703866a))) (q (q (w 0x13b42808ab91323 0x278e308820f0d0a 0xdcc53884410b05 0x1e3c4f1882d0b82) (w 0xbcc07580ed01b2 0x2962220c81d1046 0x1e3c075891506da 0x2c124f2c61113c6)) (q (w 0x1a8c36a810500f6 0x36459349fd8d52 0x1cc48c82869437 0x2cfc2de87390be2) (w 0xd04401821f1522 0x27f4373833b0616 0x8043c78a1b0006 0x20b41b989d103f2)))))) (q (q (q (q (q (w 0x208422081f313ca 0xb1c08f8473093e 0x110640e882304c6 0x26e40a783831571) (w 0x8340398c73006e 0x133c5488b3f0e72 0xcec1a0830f1006 0x349c4c5878f0202)) (q (w 0x12a4414805d0a26 0x47c38188230882 0x237c1cf817d11be 0x23e4626873882fb) (w 0x27463e6844197be 0x2e420bec17d0e06 0x28a63ec8a2591f2 0x2442529c0ed1685))) (q (q (w 0x17045384a5983fe 0x27b62dd89ec94f3 0x122c5378399105e 0xe8421c848894df) (w 0x78441786570cda 0x27b410f41e18436 0x1a8c38286e1073a 0x29e441081e10d5e)) (q (w 0xb1c40e8a5303fa 0x16320f0c7931052 0x7cc2e9856d0bfe 0x140417788211572) (w 0xb1c589809709da 0x20840798a6e812f 0x1a3c0f08a790616 0x208c187850b0d22)))) (q (q (q (w 0x20a41a08343058e 0x284c2c241e183fa 0x133c26b84d10566 0x22fc0f080d908b6) (w 0x25c4168a5303fa 0x2074411811f0f1e 0x25e0928829058e 0x1cc01b89c10721)) (q (w 0x13320f0c20d00a2 0xe0c55c814f09da 0x1174285843903c2 0x26e4411811f061e) (w 0x1e3c039803706da 0x1ce46c5820d00a2 0x2a443c78b3f13c6 0x87c30c85e283c3))) (q (q (w 0x1c3c37686e1049a 0x1abc35386a30616 0x7e41bb857d13fa 0x193432889e5105a) (w 0x2ba422f81f30056 0x3ac3c988bf122a 0x25c3d781e109b2 0xb1c40e8823023e)) (q (w 0xcec40183410686 0x25e38188df02fa 0x160c38485c1158d 0x195c22d86731222) (w 0x294c0fe82b3117e 0x134418b87af105a 0x3fc18781e109ae 0x10ec693898b1a72))))) (q (q (q (q (w 0xd0440180970a26 0x208c08f833b0686 0x1c0c46f82c7103a 0x237c1cf870313a2) (w 0x53c2768c72812f 0x78619a87fe82fb 0x25c018821f9062 0x2f046228684812f)) (q (w 0x9363c58c950576 0x30e45898bc70ff5 0x1b0435684cf0dde 0x6ac0d4853f069e) (w 0x11543f887eb049a 0xcbc3f383390a26 0x12643fb8337032e 0xc404b84a50fde))) (q (q (w 0x1eac2e084ba849b 0x2c4c56185f10ff6 0x93429f84cf0d0a 0x12943fb87ef0a26) (w 0x93601880970932 0x39c1f8826700cd 0x1aec0a2816702d2 0x30e436386c10db6)) (q (w 0x19e2a18b390142 0xce419b82bd0dba 0x1fac5e7834f065e 0x30e2187c1ab0fe2) (w 0xe0e36186ad17a2 0x11244b4830f0f15 0xe460188097049a 0x112c3048c4b15a9)))) (q (q (q (w 0x325450686850cc6 0x2b7a1cfc4550f16 0x1fac0d48b670b96 0xfc628983ed0fe2) (w 0xfc404e8ac908f9 0x1ff432f84390cb6 0x6ac4c0830f069e 0xce419b8109073e)) (q (w 0x1fac1c887f70a26 0xc404b824d0fe2 0xcd44ad424d866a 0x1f22126c24d0062) (w 0x84c691430f866a 0x9340f0439185fa 0x84439f424d8062 0xc0447c839f97be))) (w 0x26e40fe87ae87e3 0x11b45308033105a 0x11ac27d84e91572 0x15f60f984490932))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994135250616324),(5,128657491853445),(8,14698373267),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(22,8560226109437932511365),(24,1144037463540818073),(33,328791912003870725),(35,8412688192243150422181),(41,968376734759198867),(47,900803498022609028),(51,8861379633112344753553750623601128514211698417682),(62,1824000733125787664),(69,1139539363417579677),(70,95668115996806),(73,837725059920863261),(75,76775054641742658860474465),(78,53332622581777),(87,127554490237073),(88,127557375934609),(94,47833453600787),(120,207993875130472238561800372228),(122,1582191373794443236556237485244420),(123,1764762774112797123438590556241924),(132,102266796236865),(136,8191327264457341788313),(141,117658147291287),(142,65289890285392778077814920),(146,53332018634781),(151,38387232159456451075915814),(152,6678523052597913075780),(165,8191345281055679832221),(170,8080516166485946712196),(174,56221433906192572463857809),(182,972894629782790297),(186,8117553783565672751244),(190,9335038892431375573125),(198,67707963330589116440182935),(205,824228557710090313),(207,25390246441303525124358148),(212,436900845800628241),(218,193137990638882247014594314256),(221,869290396399902854),(224,1108009767241474229),(229,1148544912062808209),(237,549484237871685667),(240,138550679953473),(243,127555161317512),(244,207993875831552098353417461764),(245,128654404575399),(246,1108009767241310371),(257,468429891147571245),(267,70126110063690805182267524),(271,138551351492735),(280,9076838516396282552464),(281,1035927981531652258),(282,247725469846380563),(294,76775054551649224091246657),(295,737829794609565677363315097612),(297,102816619536547),(304,6862981524623493144709),(315,8449581680389965529224),(316,296760788041305760079625642302826328760453),(317,486445391383437348),(322,1062944631225032837),(325,8412670159699074383969),(327,2072669),(333,9372008966515230269648),(336,131407210209416),(345,250093812170447533426222448644),(349,1139531114798645405),(350,572010485097168925),(353,106114751643782),(362,122103647846613067556470802),(378,32439150084116),(380,15906586797),(391,819754096751288372),(392,12282282134),(395,125906967044160),(396,55529028624429),(414,118209782390937),(415,963869837133758550),(418,23576414926965172018069520),(426,12953452577),(427,1581216),(429,89070240825411),(434,887298196832829572),(435,109412279795844),(436,950348591616016516),(437,1022406185653944452),(445,11953868503918762827780),(446,11953940561512800755716),(449,250087464424338234599222255632),(456,7969952822025300385970),(457,954875284611965060),(458,1026932878649892996),(459,1026937276964839556),(462,179226167279687),(463,138550613155986),(465,14362935495),(466,15436677319),(467,15436792007),(490,32947139699610773354987564),(491,923326993851793540),(494,3984965149813551734820),(495,9076798001594171441305),(496,986377388634980484),(497,1058434982672908420),(499,128657491853447),(502,53332622811168),(503,9335106469518751998149),(504,2064565),(505,46734747738132),(508,663550369827195340507324743684),(516,71334482607099957166186636),(521,1008921229187940496),(522,31435871780660140518457367),(523,1482925),(524,1062946280693801093),(528,1513254010118275088),(529,1513262256791060496),(530,8302025737800751775897),(536,3984965149813551734804),(539,1004400035360940166),(544,12886384704),(547,14942268070955837972498),(556,3837377677628765667349),(560,15089873544343584096289),(581,999917878962077846),(584,127558718357677),(605,486445941139087405),(644,9298154428528259072029),(653,12913288357932669026334),(654,12913288357382577635358),(663,1008928926708973726),(664,1144037465621479582),(665,1144037465621446814),(667,23112459162591820692609903717377759132492629262352),(696,129208120172745),(698,9335106466769972928608),(699,1053968771944571042),(702,42041196612183241664408953679983845413),(728,1071984270166769830),(730,120960574849203),(734,486445391383535689),(738,1062976521022054601),(748,499958389490360388),(749,97318390186118),(750,549500184615862322),(763,8043699253277296402579),(782,1648378493627318318),(783,1648386740300103726),(792,77078097838972648086167718),(793,1144045712696983726),(796,140202632347720),(830,14499708363115835637818),(848,30225580658762185879732228),(849,1769950939722170372),(850,968391031162069145),(851,1787965338231652356),(852,1805979736741134340),(853,14794766178158820032578),(854,1783468336479453200),(855,1842008533760098308),(856,1842015131635269648),(859,3252489),(860,3350793),(862,3219725),(864,1751943139087859728),(865,1765453937969971216),(866,14647120165776485146642),(867,1805986334616305680),(868,3219733),(869,4058752127205888016406),(870,797232802361991302),(871,3219805),(873,3252503),(875,3219739),(879,139104127500332),(881,3252519),(882,3285287),(884,3350823),(885,3219755),(889,1040457420286083208),(890,14499618272979467206722),(892,140203706269879),(893,89070240825423),(895,3252549),(899,900808995714924616),(900,14610298737421724516418),(901,16510279843),(902,774708206148550700),(903,15053020595190753755202),(907,1144003375592931454),(908,1026909785281298532),(909,729668911339962396),(915,1035916984536039526),(917,1071983718397567139),(920,963859390498111574),(923,810737003167514676),(924,864780198695960640),(925,819744202422255670),(926,729666712316706840),(927,138549337931908),(928,954852191243370580),(932,74357571964423071751127220),(935,126456052408487),(936,8117526748223073468548),(938,9335119974269716103252),(939,1053962173800874068),(945,139102449279060),(953,65894279507321682803384404),(969,50583239565331),(972,1053962173263609884),(985,549497985189953586),(988,1482789),(1000,7674638256168252833925),(1003,8707908163812029923461),(1014,1144042962843959422),(1017,16118471640268921716793797960494366724),(1026,77077212341178725563400278),(1027,837758600931737658),(1030,14610393316862189903917),(1039,130306423800013),(1042,1135017064173068359),(1050,1787965339506991108),(1051,139103590588573),(1053,986391134744920196),(1055,7896048737294730068119),(1057,1108014716319056050),(1059,7859155249146639884435),(1061,140204243214558),(1063,3286111874179291240596150509764612),(1065,7859218299540953260168),(1066,8707655931444088512657),(1069,65289853522527713026613382),(1075,138554170360012),(1079,3579051192005664382998),(1081,139104060448925),(1083,118209782366361),(1085,9076622340864584392851),(1094,14647012061240868757508),(1107,8449599696438547857609),(1108,436899197472735261),(1109,391858252256043033),(1110,52594619603403980974112900),(1111,127005875372168),(1112,900819442350571592),(1113,12148162733),(1114,1139540463466602721),(1115,2877912777172151681040),(1116,130857723289773),(1117,139104060448981),(1118,262470492037476332791580999684),(1119,30240126828564),(1120,2072805),(1121,1013431976714305681),(1122,3691421716),(1123,1148542164492017842),(1124,3959857188),(1125,887309743919513732),(1126,15369412786),(1127,3959857172),(1128,127554490146961),(1129,127556302192804),(1130,38387453524891685003911241),(1131,12953428128),(1132,905320293131681831),(1133,6494033130150792765585),(1134,55528894382125),(1136,7969961814379738636420),(1137,128106527227976),(1138,23576710020813959689478148),(1139,12550840474),(1140,12550840484),(1141,120960776315027),(1142,9076798002144061595846),(1143,139104060350621),(1144,35737349365785),(1145,572010485164728352),(1146,12215296054),(1147,436900846606229533),(1148,1482899),(1149,9076770979996407218326),(1150,139103322169557),(1151,16980287645),(1152,262470492037476332792386404368),(1153,2023605),(1154,1004422574141300882),(1155,8560320674032709083269),(1156,130857454665921),(1157,118757524684935),(1158,959364587500781715),(1159,954858789118541908),(1160,56631627382820),(1161,8560302678878136615048),(1162,436895897662758932),(1163,1139537164930695212),(1164,11878793260),(1165,42207978913407579235229093628992741542),(1166,1062977070509400240),(1167,454911396825079828),(1168,124809067012292),(1169,120960977666261),(1170,2072749),(1171,12148162723),(1172,129756332368048),(1173,12282257558),(1174,16980418741),(1175,12282405028),(1176,1008905833407463520),(1177,574469467638996418572978274436),(1178,17114710199),(1179,824255499839234184),(1180,135252212474006),(1181,1031448573777617077),(1182,8412580045369423429668),(1183,8523368657784919367830),(1184,128105184821300),(1185,17114775783),(1186,842269349196890252),(1187,16980222149),(1188,140200014921878),(1189,139103791874221),(1190,16980475997),(1191,139103590695076),(1192,1139538264443338925),(1193,1062977070912282820),(1194,1044961019913592968),(1195,15369347208),(1196,127555094233224),(1198,1139534414273028249),(1199,124809335472341),(1200,102816283893919),(1201,9298113829601494147092),(1202,102816283877533),(1203,8449581680389965529241),(1204,1139529467410686109),(1205,35736275525641),(1206,17114603735),(1207,29139474128901),(1208,1139541010738348096),(1209,12550840493),(1210,7859155249146438557843),(1211,118209782366358),(1212,117112082825309),(1213,127556302176392),(1214,102816619552941),(1215,6899906537417474179206),(1217,1112518865903722669),(1218,140203303501999),(1219,46733808017428),(1220,468414498119122961),(1221,51682885672982),(1222,139653010940059),(1223,70126147164364328548991108),(1224,139103993372836),(1225,486445941273698340),(1226,9408947490659057287351),(1227,8560248627436069265541),(1228,1062978720045375689),(1229,129208187396292),(1230,11879563398),(1231,9076811514592278274246),(1232,1108014716520554694),(1233,1044961022799683717),(1234,139102919499972),(1235,8449599696438547857613),(1236,1144045712361414830),(1237,1044961022799298693),(1238,38084041271174785981988880),(1239,12550856858),(1240,46732801245209),(1241,9076838541684915880082),(1242,9076766458802244731033),(1243,70730720768154582065520804),(1244,9335110950025413558412),(1245,83015275585556),(1246,8560320698774203957381),(1247,128655344099495),(1248,112711553024157),(1249,10805059632),(1250,118210050842777),(1251,46733204037661),(1252,382851052867067929),(1253,129757876101284),(1254,454914145604149268),(1255,3837377677627759034388),(1256,12885426228),(1257,436884899660742676),(1258,7969961829224420925593),(1259,486445941273698372),(1260,50583374045252),(1261,954846687443263509),(1262,50583374045204),(1263,53330676416541),(1264,9334975835989278490781),(1267,972895729294188680),(1268,68916741670855888258408585),(1269,55529297059885),(1270,60480052568134),(1271,463926292795432998),(1272,50583239565332),(1273,414377898519330841),(1274,8191322751510859112615),(1275,3691421732),(1276,31133492715770148257153028),(1277,139103590695093),(1279,382835107532316680),(1280,8449581680388623073414),(1281,117112149811334),(1282,8707921676260649337003),(1283,1139532766214004890),(1284,120960709206217),(1285,29140413816857),(1286,1139529467276443805),(1287,1112510068736827588),(1288,30240126844950),(1289,16980344941),(1290,8265132254051312369816),(1291,50583239565341),(1292,1581229),(1293,46733808017427),(1294,16980345037),(1295,140203236540614),(1296,83018967040070),(1297,1751936541212688388),(1298,14228562004),(1299,53332421566534),(1300,14227767348),(1301,131403183644834),(1302,102816619552918),(1303,50583239565337),(1304,837765198806908986),(1305,140203236565190),(1306,1062977070240997552),(1307,1062975421309067460),(1308,47834460635158),(1309,6751976761970100199494),(1310,129208187396260),(1311,15772459172),(1312,8449581680390435315910),(1313,414379000178581533),(1314,8412399873894994190360),(1315,7674638256168789745804),(1316,463918596079820822),(1317,7969961814378463568008),(1318,7896071205259382882324),(1319,70125851980432551267664017),(1320,9076793500193768792262),(1321,454910295165779973),(1322,135252212596911),(1323,824246703007883400),(1324,463926291520135173),(1325,9076798002144061104275),(1326,8560262142083443769353),(1327,46732935602205),(1328,1031443076219551877),(1329,5756068744873541599253),(1330,1044931882184147077),(1331,121510733242546),(1332,792728653180010605),(1333,38084041298198582769467408),(1334,17114775647),(1336,3837377681477190885412),(1337,16577421482),(1338,140203639267515),(1339,1044961020786090148),(1340,454914145604149284),(1341,17114685623),(1342,129205167079597),(1343,129205167120557),(1344,118760745992345),(1345,8191327264457341984921),(1346,6420174086915128082565),(1347,10738671751),(1348,100617260425342),(1349,140204243132635),(1350,118209782366367),(1351,121501739556884),(1352,12550774947),(1353,1013431976714756297),(1354,864793387331919892),(1355,1108003718115508371),(1356,486445941139071012),(1357,3837377677628564643910),(1358,140204243271775),(1359,1076417492459208742),(1360,46733204037657),(1361,423386199433338905),(1362,8781695141208057897161),(1363,7822320263809481760790),(1364,495453140528439334),(1365,59380540940324),(1366,122602056810528),(1368,1053962173263855674),(1369,1139541013557887020),(1370,1135006623913361540),(1371,46732801359897),(1372,1053962173263904832),(1373,1053962173263806516),(1375,1139541013557887076),(1376,314468810091802611547631894544),(1377,16980345005),(1378,463926291855884326),(1380,3763460089245669244944),(1381,314468810091802614296880889902),(1382,123314344747336099095494722),(1383,2150175606465360032561455102574596),(1384,436895898602283033),(1385,32039744327098153717481476),(1386,1053962173263822902),(1387,1008892082800304153),(1388,9335119980317432512564),(1389,1783495276662104080),(1390,688333048816540436867087261714),(1391,4990047236500343923828957760905298),(1392,1062977070509433008),(1393,436896998315237401),(1394,139103993372892),(1395,75318694191124),(1396,53332421550100),(1397,8523825231),(1398,212945636025510547506212257796),(1399,25692736069540179337207812),(1400,688333048816540419273290604562),(1401,52232909922324),(1402,139103590645933),(1403,5704802324),(1404,6510207008),(1405,9076599814069012185220),(1406,46734680629268),(1407,1499317),(1408,572010485097603104),(1409,17594266624020),(1411,53330676416537),(1412,135252212596759),(1413,1139541008322428956),(1414,130307496640556),(1415,1139541009933041716),(1416,1139541012483932224),(1417,16980418780),(1418,119686534126683053747322905),(1419,17114579127),(1421,6174711875),(1422,819754649997312054),(1423,6510313551),(1424,140204243165403),(1425,468430991665971238),(1426,486447590608248900),(1428,3984965149814021595204),(1430,572024230268117079),(1431,77078097266947867659722822),(1432,140204243247279),(1433,8560320693277451428004),(1434,1769950941131726852),(1435,140200014782623),(1436,1783478784927080480),(1437,15504023725),(1438,135252481073302),(1439,12550643859),(1440,1135009922045681796),(1442,837769047567384634),(1443,959382182841319577),(1444,1876149),(1445,1044945626281050265),(1447,436865108451442708),(1448,1044945626281050257),(1449,572010485164728400),(1450,16980336853),(1451,4058752127208774099017),(1452,46732935602201),(1453,51682885394454),(1454,972894631594893445),(1455,1139531116745236690),(1456,1108014716453273778),(1457,4058752127208035762198),(1458,617050328923709510),(1459,314473947325474125028840947728),(1460,990910679707459780),(1461,51682885673030),(1462,193141617416327579002919297028),(1463,887268507200036962),(1465,29319956398873819344125968),(1469,127556570628229),(1472,314468809833471633322033029136),(1473,65289410742128095838478472),(1474,752161617823416390),(1476,486445941139087396),(1477,1582191373189980326751671811178500),(1478,1787965339506868249),(1479,262472608284899501994368417808),(1481,1004420376862843026),(1483,2150175605558407404426254113759280),(1484,135804183290052),(1485,14499523684190199685141),(1486,3800421139085892444185),(1487,99517815881786),(1488,14462814860124271362078),(1489,864790645331607616),(1490,8265109719557346164794),(1491,29140413898787),(1492,1582191373189980376295116338569232),(1493,8560226109437932765329),(1494,130855843995824),(1496,53332622319625),(1497,2089191),(1498,9335106465118356217914),(1499,106114684526745),(1500,262473817026211141840735059986),(1501,7084364974254185283648),(1502,118757927362696),(1503,1108014716520554662),(1504,16980222109),(1505,7969817686545936883848),(1506,139103724937412),(1508,119989614136321549866778628),(1509,468429891147554852),(1510,468429891147571236),(1511,3557007379),(1513,454910296507981844),(1514,311984466093463848414794203145),(1515,17114775727),(1516,127005875388582),(1517,15503646898),(1518,4807505549160268381303404256886916),(1519,1482915),(1520,1144013822228578430),(1522,1044961019443609733),(1523,125907571703941),(1524,119988322805685196995837956),(1525,1108012514208530582),(1526,1031438677367636101),(1527,3837386685926659637270),(1528,1044961021926809733),(1529,127554959843461),(1530,127555161342085),(1532,8412688192243150422148),(1534,130857454854279),(1535,990894732896002188),(1536,114905475416096),(1537,436899746289295377),(1539,1108016365787996323),(1540,1044931881580241029),(1541,135252481073327),(1542,7932924208295128989830),(1543,32439150026777),(1544,16980467941),(1545,135252481073318),(1546,127008962560183),(1548,3837377684774920298501),(1549,3579060193705750372372),(1550,16980467885),(1552,12148162693),(1553,463926292661215268),(1554,119687235161515096971542558),(1555,628940037776913479627451900030),(1556,140200014921903),(1557,139104060399829),(1558,1031449123533430937),(1559,8707908163813036957892),(1560,1062977070777917636),(1561,8191345281056015605917),(1562,1067482316853887130),(1563,990912327095394444),(1564,1787965339506868253),(1565,138554371776730),(1566,1026920779122245697),(1567,1144039661892304961),(1568,212949262803023434589264822288),(1569,2072811),(1570,9335119974269179052086),(1571,12214255644),(1572,16980336797),(1573,130307900006578),(1574,1482885),(1575,120409074057373),(1577,995386233062858777),(1579,1652863947285708816),(1580,69827176415279),(1581,783714856385847430),(1582,990909029164687524),(1583,16980467932),(1584,55528894341140),(1585,486444290798067732),(1586,1148547663123841200),(1587,14647012061241271492645),(1588,71335072974976157388144792),(1589,16980385949),(1590,9335083946572611239990),(1591,50583239335955),(1592,414377900465627161),(1594,1532085),(1595,2072781),(1596,463922444504809545),(1597,1724168240718031729039991730528277),(1598,118780356360881986638880772),(1599,1031445275377049801),(1600,486445391383273517),(1601,2150158270771006118245676060352542),(1602,193),(1603,1026932878649893029),(1604,8560226109437932273733),(1605,15369429173),(1606,3726625153942532038681),(1607,1107988324952621206),(1608,1139539363417989148),(1609,1135035763789561884),(1613,866596112242180292797012377630),(1614,66498890031570548171751460),(1615,74357571977933870700314786),(1617,15053110669932885622814),(1618,436884899660742664),(1619,9335106465120168443968),(1621,12282150951),(1622,1582191373190091007216114068488196),(1623,17594266624008),(1624,76473192162263870943240276),(1625,76473302802191516427329620),(1626,9372085521654668328988),(1627,9335047913369357680668),(1628,1076490617700843655),(1629,1499271),(1630,1148549307223376006),(1631,1148553159339278470),(1632,1108009767241474231),(1633,70730204146716229030150216),(1634,972888033719361672),(1635,139103590645965),(1636,1053968771273293926),(1637,8634058123378244501636),(1638,1053968221517553861),(1639,1053965472738410592),(1640,1053962173935091798),(1641,139103590686925),(1642,1108009767576944787),(1643,76776124651994072762384510),(1644,9372085528807870210174),(1645,139102919499845),(1646,128657693253660),(1647,1108012517295579315),(1649,9076838541687399268535),(1650,9076843046384524746928),(1652,9334975834339407011985),(1653,9335106465118087782454),(1654,140203236311206),(1655,76775423635187974798934142),(1656,118757524684933),(1657,79792941346134117385961476),(1658,15503646870),(1660,905319193217540233),(1662,972865490711093381),(1663,17113669727),(1664,1107986125593714832),(1665,9076843046385531412643),(1666,9335083949869669654692),(1667,1071986469257224337),(1668,1040432129840840838),(1669,1053967671761666148),(1672,1053962173263577112),(1673,1139528917520195737),(1674,9408830389920846012573),(1675,1148553160883396823),(1676,8412688192243150422153),(1677,1139539363417530501),(1678,76473192162267170082062360),(1682,9076843046385531412646),(1683,436896998315434013),(1684,76473081517833174044442821),(1685,1139523416405287045),(1686,6862918458832794853396),(1688,71335183677961896250147016),(1690,119688342168835247946956866),(1691,84022336950295508084260887),(1692,572010484829167686),(1694,76472417268394639100190784),(1698,837768495260770356),(1699,1026922978145501249),(1703,9335119983066211582004),(1704,35737148063761),(1706,1139513522008645789),(1709,7379400247656378327068),(1711,76776124651994073097543806),(1712,842260552030036108),(1713,117656267792451),(1715,76473302856244059884986464),(1716,16980418653),(1717,31435797935129351929831444),(1720,900822188578897985),(1721,12282355862),(1722,100615918370960),(1723,824245053740466309),(1726,64987585048016423962181697),(1727,4686026994657910317094),(1730,86321931665553),(1731,3837386685926861209608),(1732,5645379301272529387612),(1733,16979959901),(1738,19949268479188367631859716),(1740,824255500577439880),(1743,32946327961800136819097604),(1745,269896318663066731269622743044),(1747,572010484829143062),(1748,6383321136662450339974),(1751,144295842370688728500011128116725315510288),(1752,6899906537417474097169),(1753,76471199301342883941351444),(1754,51682885648415),(1757,116004785676358),(1759,824215362966577225),(1760,6752080344761731047497),(1761,972878135094829192),(1763,609135718301478805002182140038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe236dc8dd0f5d 0xcec401857d1322 0x1fa416382ef03e6 0x9342748ab90062) (w 0x112424c846b09f6 0xb94193457d812e 0x1ce419d880304b6 0x4f45de810d02b2)) (q (w 0x2ae42be805d16ba 0x1fa423584e909f6 0x12644b484490062 0x163a2bec24d012e) (w 0x6a41c146dd8b8e 0x1b7441681f901e2 0xbbc01381f30682 0x3fc080882f05e2))) (q (q (w 0x119c23e847f0736 0x115408f865f0872 0x144c163881d1046 0x208401887e91052) (w 0x15f404b84a5049a 0x11f41848b228203 0x119e2df839b0906 0xe0c29b8b131059)) (q (w 0x119c69e878f0352 0xcec1a183411006 0x144c40e8823012e 0xc43f4857d1052) (w 0x17042ec4537849a 0x55421b84cc8dbb 0x89c115838f0c86 0x16c44168971199a)))) (q (q (q (w 0x187430b86dd0bae 0x20bc39a8b2d0b96 0x119c40186b116ce 0xdb419d83430682) (w 0x133c20d841f08de 0x65c29f83ed0a82 0x1d2c40e88230a6e 0xc43f488290a26)) (q (w 0x12941d1824d1042 0x406080857d012e 0x2d9c21c865b15bd 0x107c4af846b0b96) (w 0x14fc1f68541099e 0x14dc2338197105e 0x404289881d1046 0xd0c04b857d1052))) (q (q (w 0xc412687e90682 0x10de2258b5e82ab 0x7f429f8d8b0f5d 0x9dc09c882d032e) (w 0x11f423f839901e6 0x1fa416382ef00ba 0x27c1c141398062 0x133c416853b0a7e)) (q (w 0x11b4235878f070a 0x208409c8439141a 0x4041a1834102aa 0xc43f4881d1046) (w 0x15f44148513012e 0x9343e68831049a 0xbf204bc24d0882 0x24c4180410185ba))))) (q (q (q (q (w 0xcd43fc413991f2 0x25c415803102ab 0x9360f989f6812f 0x1fb209cc1390fb9) (w 0x1cc4dc817d1382 0x119e0fa87f284ef 0x1f1c54882770e2d 0xca440d8b3f08ce)) (q (w 0x3b406c81f30662 0x1e9c178833313ee 0xb1c43c8851024a 0x20cc44c80311002) (w 0x6dc2994277812e 0xaec0a78a070932 0x18242fd87ed086e 0x13fc194881b0d0a))) (q (q (w 0x221c01888011066 0x1f1a299c09704ee 0x22a423380671b16 0xd3c44880e713ee) (w 0x126429bc2f1179e 0x6ac163887910a2 0xca419883331132 0x9dc44385330f4e)) (q (w 0x25c41980311002 0x12fc0ed86a68afb 0x14fc0338b39097a 0x39c23589f7099e) (w 0xb1c1788bcf069e 0xca419883330356 0x1e9c43c88510892 0xcc4194857d0a6e)))) (q (q (q (w 0x14cc3d381ab0666 0x21e44288277110e 0x200441982c71132 0xc02018c031012e) (w 0x1f940edc8f917c2 0x229404b803104ef 0x320c5cb4031812e 0x27243b840978666)) (q (w 0x14ce1b0835d1072 0x1cf430082550509 0x140427685f71a22 0x2152142cac31522) (w 0x1d5c3a0861304f2 0x2a4453f8b3f0642 0xb7c4b2897d121e 0x344410689c08a6f))) (q (q (w 0xc8c59f814f0e7a 0x15f654882df14fe 0x2ec2376cac30ecd 0x1b44024807b15e2) (w 0x27241bc86a30d6a 0x195416582cd191a 0x150469c8adc8ddf 0x1bf41be83b3075a)) (q (w 0x843518a230da2 0x195416582cd1392 0xc426786ec8e07 0x1dcc10689e08ddb) (w 0x2cfc190814f0e82 0xbba3b9ca910646 0xa143b347f3906a 0x1db41778835101a)))))) (q (q (q (q (q (w 0x14cc58f80ed065e 0xa1601889f101ca 0x237e0fa86a71019 0x15f4498c3350ed5) (w 0x1db414288df0ece 0x27c43c980e501da 0xc42998b1f065e 0x1eec5d48b8c850b)) (q (w 0xb7c191814f0a6e 0x2ce4050841b0fea 0x150c19a83370546 0x1de440781b1069e) (w 0x2c7c1978339050a 0x27c2142c0310a66 0x19a29bc12514c6 0x2f3c1a782bd066e))) (q (q (w 0x14dc3bc879b0362 0x14cc58f832f050a 0x1d9a142c0310672 0x3b4353880d0afa) (w 0xbdc3b582cb059a 0xcbc3b689f705de 0x1bb229bc0310eee 0x2c4c3bf853703fa)) (q (w 0x1c0a29bc4cf0062 0x2adc43783350dde 0x1d922bec1b113fe 0x49426b857d0a6e) (w 0x2bc409545378062 0x1a8c04c809d0da2 0xb2c16680e115b6 0x6c417782f7171a)))) (q (q (q (w 0x1dcc3dd46ed866a 0x1bbe589888103fa 0x1c0e04c801f1715 0x374178812d0596) (w 0xb7c37686ef0f36 0xcdc40782a30fea 0x6c4197834f066a 0x133c29b877910ca)) (q (w 0xc42998339050a 0x2b6c6d887be850b 0x21ac589889303fa 0x2b6a29bc4cf0eb6) (w 0x2b5c1a7812d0132 0x272401588350a6e 0xbdc4f886550ff2 0x2a8440982f1118a))) (q (q (w 0x21ac420887f01ca 0xa1601882850efa 0x14de35186b50091 0x21342be84d713e1) (w 0xc444b878301ca 0xa161428885050a 0x14042bec6130d09 0x14042768d108ddb)) (q (w 0x1d6e1bb84648ddf 0x5d23b9ca670a09 0x95413f417589da 0x319c4d8480d8c02) (w 0x31dc3b9486f956e 0x34a45e247738d06 0x1b1432b48df9626 0x2ec4095495b906a))))) (q (q (q (q (w 0x25c61bc883492d3 0x260628084ed1571 0x1c524c8c0730e71 0xecc21080490d72) (w 0x150c096809b15fa 0x185c32146b988ca 0xc44d8876e9383 0x168a4f0c285104e)) (q (w 0x264414349e38526 0x1ebc48c860b1522 0x2cfc18b882d03fa 0x1dbc51784d90f1e) (w 0x209c01889e103e6 0x39454a82851056 0xc414288270ede 0x1da2142c2851062))) (q (q (w 0x23e439e43178602 0x1da418b82070422 0x81c108873c9323 0xc44c849e18602) (w 0x34c5674991850a 0x273c2b1856101c6 0x1f7c1b985c10b06 0x22c5e08c9e93cb)) (q (w 0x1f6c2eb8b130ce2 0x29e42898acb0fbe 0x1f3c3ee853f0a86 0x2c4c4f249fd85be) (w 0x1f243e589fd099e 0x1f3c19a832f066e 0x27963ee81b10faa 0x2aea4fec4ed1865)))) (q (q (q (w 0x27f64fe8a079782 0x18ca502c5fb1409 0x28144fe4633853e 0x150c289841b0fb6) (w 0x25944ce85d50a7e 0x27f2502c74505be 0xf2a506c4cf18be 0xe6439b841b00aa)) (q (w 0x144c69c8d550a82 0x281450687db0956 0x2cfc1908323131a 0xcbc3e487cb05be) (w 0x27943e985d5066a 0x1f744c881b10062 0x8435c4055850a 0x279626c8915025a))) (q (q (w 0x6c402a878901be 0x15614287dd1322 0x1f042f882b30b09 0x902506cac30d0a) (w 0x22dc1a74a2f95ce 0x2be419b833914c7 0x2841a74a6f8362 0x29be0d8854314de)) (q (w 0x264253cc2d71165 0x2c1c4c84a6f94de 0x2b0c3d88a0c952b 0x38c069845b1626) (w 0x298c54a8099025a 0x6c419b833915f2 0x133c26884d71322 0x8840f24a0d94de))))))) (q (q (q (q (q (q (w 0xed422e85a10caa 0x15a421083b3075e 0x88658d8ac10496 0x150c110841d11c9) (w 0x1ac438a86e30d22 0x274c5cd80e30256 0xcd456d86d3020e 0x2c6c637853f0a26)) (q (w 0x2be419c83370d86 0x26440d88d510362 0x2bfc0844221941a 0x6e00d8b6c8497) (w 0x1a1412485f104e9 0x92612582d90642 0x92213ac0e300ca 0x1aec13a812d0036))) (q (q (w 0x2be458382a70d82 0x133c19b83390362 0x283411084d709b2 0x49a00dc99100aa) (w 0x552110c6711612 0x6e00d805515fe 0x1ffa02ac501198d 0x92619a815595fe)) (q (w 0x9d6142801b0fc6 0x9d21d7c6070c91 0x9d6344834b08aa 0x1ae22b4c0330725) (w 0xac23246b98362 0x1b4e3dc82748d77 0x53c4bf8ce91575 0x9435c497f8e8a)))) (q (q (q (w 0x37c26c8165122a 0x29fc4bf40258362 0x27f20b2c2df0646 0x1f6c3e98acb0bae) (w 0x14fc2a18513140a 0xc8419b81b10f9e 0x1f2c19a87c905be 0x34d432b497f865e)) (q (w 0xacc353800305aa 0x115c58987df03ee 0x38c4bf84cf09ae 0x6c458087cf01a6) (w 0x1e240b287a9131a 0xb7c1918143004a 0x1f2401887690faa 0x1f8c19787cb066a))) (q (q (w 0x1154142827503e6 0xe36986890696 0xabc14e85d50481 0x1f4c472808f011a) (w 0x1f7c0fb8aef1b66 0x7c35c84cf1626 0xc093812d0082 0x1e244b281650f52)) (q (w 0xc8c1908143004a 0xce43e587c905be 0x7cc1978335066e 0x1f543a287e304ea) (w 0xa1401887690362 0x1b4c344834b08aa 0x1dc22985f68007 0x5340c68bff019e))))) (q (q (q (q (w 0x34e0d686c2804b 0x225c00d81f311d1 0xa143ee832f1026 0xc344834b08aa) (w 0x81c108870c8007 0x84438d401b8416 0x596644857e8287 0x63630188b5129d)) (q (w 0x1682108c43b18f1 0x244a13ac35f06c6 0x1a2c2d042d58baa 0x115e04c83ba88a7) (w 0x17c4555468b8142 0x1b4e6108afa8d73 0x146469b49138ae6 0xc0c51d86571472))) (q (q (w 0x22d42c545198876 0x28ea4bfc5d10c06 0x872229c64b08a6 0xcdc16586d50dca) (w 0xc0c32b8519158a 0x14662af839b0876 0x6a16ac3a705a9 0x13d433f46e591f2)) (q (w 0x27f6109818c9323 0x232502c225047d 0x28362ea899d16a2 0x51e08a8147019d) (w 0x26745068229047d 0xac41a4a3b8baa 0x1cc0a6873694c7 0x536548817902e6)))) (q (q (q (w 0x29be1ae83630afd 0x17da54ac19d1629 0x2e203bcbff00ee 0x13943cc404b8096) (w 0x17ec2728d109543 0x2abe340868318ee 0x31dc26385e915a9 0x239c19086830d02)) (q (w 0x2b5255ec10905b2 0x13d42be46138c26 0x4c0058cc2958f 0x34e0ce80d2959f) (w 0x26d22f3c5e70aed 0x133c4ec49b58ce2 0x2b76372892e95af 0x49a56bc36d15ad))) (q (q (w 0xbc256fc1a301be 0x232573cc3914c6 0x1eaa577c03b0232 0x118c0fd84cf15ea) (w 0x2b9c61c8c3f106a 0xcdc3448adb0706 0xcd43f587f10672 0x118e07582f10caa)) (q (w 0x364578c2cd05e1 0x2b6656c868495fb 0x13943c38a7f0f31 0x8f2582c4f909ea) (w 0x15ac4a84b1580ae 0x2c6616b8b1c92a3 0x2c3258ec6031875 0x19bc6814b0d8af2)))))) (q (q (q (q (q (w 0x2c9e3358b3c9647 0x345a595c66b191d 0x13c42ba4b3d8cd2 0x2d0e3358cc08aeb) (w 0x33125a6c65d19bd 0x12945ae4b5180b6 0x51e171814696bf 0x8c25b8c65d19c9)) (q (w 0x3c6d442318cde 0x2a160028a8496eb 0x309a3b1c8ff0ec5 0x19ac65f4b779522) (w 0x2df63378ce296f3 0xf52159c3630565 0x196448943d58816 0x2dfe17083129227))) (q (q (w 0x9e2573c35d15cd 0x2be46d742798102 0x19e1468066970f 0xf725c6c66b1a01) (w 0x3b463e43dd8b82 0x9e61ec82789723 0x2542233c1fb08cd 0x2f7c38645c78b8e)) (q (w 0xb64610897311f2 0x25ce5a2830092a3 0xbec16e801b0601 0xf1667c83c48037) (w 0x2d16005801515f5 0x15da35bc6b70091 0x2faa0f7c5ed03de 0x13540a245778cde)))) (q (q (q (w 0x1840b1816b028b 0x68c43786d915b6 0x18619c8afd01be 0x31022f6c64f15d5) (w 0xbea0c0c181018a 0x1744f446d98cc6 0x13f427585f690df 0x2f2a012c0250bef)) (q (w 0x14624f4c2ef06da 0x21ca229c39b08a6 0x1a442d045198c16 0x2e5e1cd8211172b) (w 0x3cc3488b850621 0x2e161cd8a390422 0x1744e28bdb05a9 0xd41b242d5894e))) (q (q (w 0x2cce2e98b32806b 0x108a5cdc6050b15 0xd9a211c6c10e22 0x18243ab4ba985ce) (w 0x2e1e30c8b86975f 0x217a5e3c28f0a7d 0x2f2e2dd85c117b6 0x114c4504bd185be)) (q (w 0x1f8c4e28bdb111e 0x20645e882df10c2 0x114e124832f0f06 0x157c1cd8b951b7d) (w 0x27145ed887d1106 0x203c42b8bd105be 0x1ffc19784530ef2 0xb52229c89d066a))))) (q (q (q (q (w 0xcbc40c8b9585be 0x114c3c183350ffe 0xc4001877888a7 0x114c5f0c6890696) (w 0x114c5578be088a7 0x1f842af8b9697c7 0xb7c4e28bdb0fb6 0x1ed25cbcbd10fa6)) (q (w 0xbdc0fe8beb924a 0x2e5e5cb80eb17a6 0x21cc6278c5f1a9d 0x1e525fbc78909f2) (w 0x2fe61b985f110e6 0x182c5598c4f0f0d 0x2a62559cc5f0d0e 0x2a661778bcd17f2))) (q (q (w 0x2a640fe8b051565 0x2fdc5e882df17c2 0xb5416f8be1172e 0x2f842298be315fe) (w 0x2e1444d4a9985be 0x194c4e28bdb1116 0x2ace16f80eb05e2 0x313c4398c5f157d)) (q (w 0xb5442e4b0589f2 0x1f7c58287a11566 0x2f8c57f82df1532 0x2f3254ccbe108a6) (w 0x20240fe85c106e6 0x13e4561895d0f5a 0x20543e580930f1a 0x2f845f18aff1532)))) (q (q (q (w 0x2af254cc453065e 0x252c3d54ab3866a 0x10bc17b81fd0baa 0x252e0758bd30fde) (w 0x1f244a58c6b0f15 0x1a2454c8c3f1566 0x252e229833517c2 0x220c1a7839b0d15)) (q (w 0xe0c5ed887d034e 0x1de45e88857138a 0xb5416f883910ca 0x220419b833917c2) (w 0x203c63a87d905be 0xcd43fa8779065e 0x2ebc43942d59296 0x32dc3cd8c4f18be))) (q (q (w 0x203c3fa82df05aa 0xcbc19a84531296 0x1cf216acbe10a6a 0x308a229c00d000a) (w 0x1902345c5bd04d2 0x17ec550494b953e 0x2a7e07582f69533 0x203434388731541)) (q (w 0x2abc3c1480d958e 0xfdc22e4aa197c2 0x31d44044aaf8afe 0x23e463a89729567) (w 0x1e2428c87a892e7 0x2e160fd82f6957b 0x31ac3b24b9781da 0x1da40f98a9f17c2)))))))) (q (q (q (q (q (q (q (w 0xb545f089fd031a 0x139458949fd8f06 0x21840cd88a0953f 0x27145ca8bdb111e) (w 0xcd43ff881905be 0x66e4fe8be1065e 0x27f60758ae7130d 0xb52573ca910f55)) (q (w 0x34c20cdc19b1182 0x10142b44ae195c2 0x1a1c629880c8ad3 0x1e1a406c60b056e) (w 0x1e625cac80d18d6 0x88c0f84baf8bf6 0x31dc6358a988447 0x1f5254cc6810d06))) (q (q (w 0xaa445b86f113fa 0x4b419c83370132 0xaa60d180df069e 0x98c154880d1579) (w 0x1f22378cc750006 0x1f82231c33508c6 0x26c458987df1556 0x59c1358267099e)) (q (w 0x1820b3c0df02c6 0x37c57b8ab70bda 0x1b5c0a289dc80c3 0x1843ea86c30302) (w 0xb7c2bb8167018a 0xce419b809908c6 0xd3c09680f3066a 0x68c06f8adf0552)))) (q (q (q (w 0x3542062cc75063a 0x1ea20a2cadb152a 0xb7c5fb4167972a 0x2c143d041818f92) (w 0x7cc0fe82c5031a 0x59c0c089b1156e 0x1bc463a8003066a 0x59e12580c5818a)) (q (w 0xcbc15480610f95 0x2052030c167018a 0x1eb40f981fd031a 0x1e343e585191362) (w 0x59c030832f0303 0x160a030c003018a 0x1840aa40c58566 0x5343d44167866a))) (q (q (w 0xaa653189b0829b 0x2a541a7809913fd 0xb2c01582a91716 0x3944d88ab7130e) (w 0x18443a87e3109a 0x18619c833702ce 0x9cc138802300c9 0x19626489048047)) (q (w 0x59e43581b115f1 0x1a6c34c85271979 0xace584898a84e3 0x16a42d183b10739) (w 0x118e627800a8763 0x36d2264c17f1605 0xb7c2bb45a98312 0x9e613c88548bdb))))) (q (q (q (q (w 0x1a0c2fd84e519a1 0x25b44478c770d02 0x14a43118cce8daf 0x225c34d869918ee) (w 0x26ec24746f18cd2 0x197c1c084b1074a 0x2c744e5858d0b26 0xf6408f82130ba2)) (q (w 0xe0463b889c8703 0x8cc51743818cd2 0xa8c31586270ade 0x219c1a78b3d118e) (w 0x84c46085d1147a 0x22c282480d85b2 0x21562948623193e 0x227434d86990d06))) (q (q (w 0x19a422a8381101a 0xe0637881b105b2 0x150421083b50861 0x1c9438885f30a3a) (w 0x1b1c3608901116e 0xd3c0968ae90132 0x1d6a1dac1b100c2 0xe041dac3b509ae)) (q (w 0xe0619983310de2 0x2c4c1518a351575 0xd3c29486230ba2 0x1a6c34c8b0f0fbe) (w 0x1f8c3ee83b50362 0xccc19886690702 0x188c67585048703 0x1a643418c770a52)))) (q (q (q (w 0xed633487ff0d36 0x11541da8af70701 0x18244a6853e8703 0x142c29486231562) (w 0x20640d8869b0d32 0x1b5c33483811026 0x299c2fd8cd08703 0xb643418c770d02)) (q (w 0xed644787db1022 0x1b1e59f839f05fd 0x2152392c2d90f4a 0x1a6c34c868318ee) (w 0x19a422a82d90e4a 0x1d6e3118a068e4b 0x1e2434d86990a52 0xe0406f87250fc6))) (q (q (w 0xed433486d702ce 0x1e345da868282cf 0xe0434c80df0c46 0x19a40b388191016) (w 0xb7c1104167876a 0x1a62110c6f10362 0x1f8c3c48c4f0eb6 0xb7c11080df15fe)) (q (w 0x31dc55842218cd6 0x1a6c34c85290c46 0x19ac1da82211032 0x225a0b3c6d702ce) (w 0x2272110c88f12da 0x218445b85d10d16 0x13451d834f048e 0x1cfc4ce839f011e)))))) (q (q (q (q (q (w 0x46408b8aef1142 0x25dc5ed870b1852 0xb5c33488750ec2 0x8840d887ff111e) (w 0x59c195832d0652 0x13dc44b41198fc6 0xa3c55642218f4a 0x1fe40d883818d36)) (q (w 0x1b4a1dac96d0cd2 0x19a44bb870b022e 0x13de16b80611512 0x188c369c0131689) (w 0x2f0434186991516 0xca427b83b48daf 0x1ea434587de876b 0x10842678ac31626))) (q (q (w 0xfa41a785410a7e 0x188c3588abb0e2a 0x1f84047850b0a52 0x2ecc5bc869b0d32) (w 0x1d14334832d0656 0x6c419487c90faa 0x59c1da896d0fba 0x18244c843b58232)) (q (w 0x1bc65908cd109ef 0x1e7437888f71111 0x1a6428586230dae 0x184544866b0d36) (w 0xed43ed87f705ae 0x4660b383290232 0xca440c82d90d8d 0x2b7c3d241678ffe)))) (q (q (q (w 0x59e3ff80fd02ce 0x262a1dac2d71611 0x19ac1da86c794da 0x4643f18167076b) (w 0x1a042f28cea82cf 0xf9c36946d78d06 0x188c27b8ad48da7 0x1a64590850b1546)) (q (w 0x299c56a46f18d36 0x1a0c63b86810bd2 0x311434045e98642 0x133c4ee472598ee) (w 0x2b542fd867f0eb7 0x16c0038bdc901b 0x62c2568157011a 0x18d431585570aa6))) (q (q (w 0x133433f869d0c6e 0x20342728a9f0a42 0x1e2c06f85e909ee 0x197422a811f0e8e) (w 0x11cc33383a70cb6 0x3f456f8a9882af 0x55e3788c6b02ae 0x1fe436b88f70f15)) (q (w 0x1a6c34c850b1546 0x142c36b869c895b 0xa3c568853f0f16 0x17a621d87f90362) (w 0x22c2978a2b0d39 0x239c1908c4b0292 0x18de34184ed0d02 0x182c31b85fb1769))))) (q (q (q (q (w 0x1e3231bc6830d02 0x11543b9881315a2 0x17a419486370876 0x11cc0ab84ad0cba) (w 0x1a042f286d282af 0x1a0c54584ad98ee 0xed40ab45e98d32 0x46407e86c682af)) (q (w 0x31ac56f8788876b 0x38c04c88e48c6f 0xd3c5ce89d30256 0x1f8431b87dd0362) (w 0xccc07e83b50cce 0x59c0ab87d50662 0x13dc55d40e38232 0x19ac59086990c46))) (q (q (w 0x59c0ab80e30f92 0x19ac1c043b58232 0xed43ee81b10f92 0x4640b3815701c6) (w 0x46619487fe81c7 0x38a0abc50b11ed 0xed63ff816796b2 0x27fa31bc96d111d)) (q (w 0xa3426486d797aa 0x1bc6178834f0592 0x18431b88970362 0xc0c43a80e301ca) (w 0x8442bd837c8c6f 0x3cc2f688a10b46 0x6c426f84b51316 0xa5c149828d069e)))) (q (q (q (w 0x1bdc38e86fd0692 0xfcc01582a91446 0xb3440c89b1130e 0x27c432982c90596) (w 0xc0c426806105e2 0x38c072843b0b52 0xd261da815f0c6e 0x23c4164828d0dad)) (q (w 0x68c43a806105e2 0x18dc072843b0b52 0xed418183490f4a 0x10b413c434981c6) (w 0x23462782f90bb6 0xc8c0a4832104a2 0x25b40b387f884f3 0x39403086f086fb))) (q (q (w 0x25b443580e3076b 0xed21bec37d0606 0xdf40b380e315f2 0x38c5ac83b482cf) (w 0x22520b3c16710d2 0x41c09483b11766 0x1aa435786d50e0a 0x26c401582970526)) (q (w 0xb2c16689c9135a 0x194c32a82c70592 0x394420886b05e2 0x6c40d6819d01c6) (w 0x7aa0b3c06102ce 0x46c668831b158e 0x1a6419083230bd6 0xb2433588111642))))))) (q (q (q (q (q (q (w 0x2d6417887f7058a 0x39408f816712da 0x2daa08dc34901c6 0x2d641da840d081e) (w 0x16ec25d87aa82cf 0x19fc3fd85f10c16 0x13dc40684e5153e 0x3943fc8bb30ffa)) (q (w 0x38a0cec34901c6 0x6720b3c11b02ce 0x39408d82f1058e 0x6760b381b101c6) (w 0x3cc59381811025 0x1c7426f84b51316 0x14cc4c383f30552 0x67417882c913e2))) (q (q (w 0x10ec0b381a30362 0xbac22a811f0236 0x38e1a480e301ca 0x46e4a3860f12a5) (w 0x13940b3cc4b0fd9 0xb643418c770d02 0x6765ac87e48303 0xca440d88a50302)) (q (w 0x60607180611002 0x53c63b81670d01 0x67416c88e70ee6 0x2294194881b0302) (w 0x184071880108aa 0x2a4c631886282cf 0x33bc2f88603113e 0x38c45286090bf6)))) (q (q (q (w 0x2bfc0b3418180c2 0x2294547867e833b 0x38c0ce87e501ca 0x13940c042a980c2) (w 0xaa42fd86090fda 0x39444888a51132 0x38c030819d0fca 0x6040d883b48303)) (q (w 0x1f940b3830310f2 0x59e0718061033a 0x1a0a0c0c0f30aed 0x38c45281670eb6) (w 0x6743f280e500c2 0x26c2030c0e300c2 0x61c28d40e383fa 0x168c2f081e482cf))) (q (q (w 0x17ec55f419d93f2 0xb1c16487e683cb 0x19ac16f85e88553 0x9c633582708637) (w 0x191a1a4c4331251 0x189c2e5899d0162 0xec65eb808c86fb 0xda071c0e30f85)) (q (w 0x312026c04d041a 0x31626b84d108b6 0x2f220a5c52b0295 0x7f413d43b58402) (w 0x137e0fa89f689af 0x11ba27bc1d90d41 0x82411f452b8cb6 0x16a61168cec8af7))))) (q (q (q (q (w 0x120a2f4cccd1735 0x23122f5c0f30a16 0xe1453b463781ba 0x98236bc5d5041e) (w 0x2a5a130c083056a 0x13ac61b46f185c6 0x9617380248dfb 0x1a02382c22d1a49)) (q (w 0x2212376c6ed1966 0x6b46a8475b80c2 0x104462b861e8ee7 0x1f760bf8cae8fab) (w 0x20361cd85bf0b49 0x204e0e681bb0061 0x84c420c5d1048d 0x21ae261846e90ab))) (q (q (w 0x231e39385bb0e31 0x18c2482c2d71841 0x1443a846318456 0xec48549298072) (w 0x47608e813c9217 0x36407680c514e1 0x3161b985c1139e 0x254e33585cb1329)) (q (w 0x2dd21d7c5d1075d 0x1394461496d844a 0xa345b348c38a42 0xf9430a46938d26) (w 0x12545b4497787b2 0x265612d8a2a9323 0xc4a4ddc0df1835 0x13a468e49c98cd6)))) (q (q (q (w 0x1a241428b1313a7 0x20c4d449f18a6a 0xa6c32089470826 0x1da42c989f1057e) (w 0x180c49685d10ada 0x14d40f98689129e 0x92a14dc7830752 0x1dfa125c1f311d2)) (q (w 0x92c3b481fd0536 0xa6e16f8bd88497 0x2b6a48dc66f1235 0x1d9c12582a71872) (w 0x1e0c03384cf1586 0x2f3c19c834f057a 0x1ddc19787750356 0x2e22496c77d0ee2))) (q (q (w 0x1dfc2f8824b0b82 0x2b0c58986850ece 0x92e3be87750f06 0x1d9412584ff0f05) (w 0x1daa125caa1125a 0x24b616c833517b6 0x24b44a3c32f0ed9 0x1daa125c24b0ed2)) (q (w 0x120c07983350bda 0x1dec289832f0eda 0x92c3be83990742 0x24b628984828bdb) (w 0x2cb4326818108fd 0x1dec33086170a26 0x8b448d85b30b62 0x2a84344866f0b9a)))))) (q (q (q (q (q (w 0x24c42f6824b0efa 0xbbc3298c9c8303 0x17b614288328497 0x3f45b18cff0905) (w 0x1e3c2fd89809237 0x260606e8c1a9263 0x26a602281af0255 0x1b4a4f8c0271715)) (q (w 0xda423449fd8cb6 0x54005801306ca 0x8241b349ff87ce 0x2ccc2e989671346) (w 0xe1c1bf8cca940f 0xaa615482ee86ff 0x41618581850209 0x5dc19180731075))) (q (q (w 0x4342474a2f829e 0x2dc45ed410d88a2 0x10141cb4a638b96 0x174c3eb44058066) (w 0x267c29480308faf 0x279a4cfc44f0912 0x90a4f3c05d0932 0x2bc2533c05d0b9a)) (q (w 0xe6c48d4a6d81a2 0x25ac096491b8b7e 0x29c606e81a30706 0x29c43d187631141) (w 0xce403088711092 0x1c0c0964a71866e 0xce419b82cb05ee 0x68c06e82f1069e)))) (q (q (q (w 0x17e4302800a8e07 0x2a26039817894ef 0x42c1718d851719 0x89458a8b8c951f) (w 0x13c43414a9385c2 0x2f7c6268726952b 0x19a434c4a9791f2 0x2ab62728cc89533)) (q (w 0x49a55bc6590d35 0x11fa07cc0f90332 0x64c29741998312 0x2af610985928327) (w 0x2b0c0be85011991 0x1c9c45080731372 0x119c3e18a91167e 0x7cc1948331102e))) (q (q (w 0x1e8c17880d913ee 0xb1c4388849024a 0x1c9e54b87e10666 0x2f3c4dcc46705dd) (w 0x212419889250f86 0x1f8419982c710e2 0x226a568c8a1152e 0x23fc3d14adf93d6)) (q (w 0x1c9c44188a115a2 0x26400f8cac8e4f 0x49c096834f030a 0xbc416582f70362) (w 0x6ac1c088a095a3 0x1c9c3fe866b0f46 0x1f0c0fe889a8703 0x1f8427f8ac31626))))) (q (q (q (q (w 0xe04577c8a1152e 0x2bc654b87e11192 0x1ab458983b51135 0x142c29f809d099e) (w 0x220c57e88a10d36 0x2124146832d15e2 0x1c9c3fe866b10e2 0xd3454b87e11192)) (q (w 0x7d448b4af1902e 0xed435388a11136 0x2324013884915fa 0x245e54b87e1119e) (w 0x309448b8aef1105 0x2324578834f0342 0x2a5c3f08871102e 0xc6c45049178702))) (q (q (w 0x313c4e281928637 0xb7c33583230d36 0x1ff429a8381122e 0xc6c3fe41938e4e) (w 0x2bbc464431b9146 0x3743d1831b102e 0x1e040308ad11106 0x21c442488a30326)) (q (w 0x64e3938a970fc2 0x1e8c44d88371141 0xa143c0870314e2 0x21240c986890062) (w 0x1f841a5853510e2 0x3845c24193952e 0x112424c846a8637 0x15ee112857a8703)))) (q (q (q (w 0x20ba393c05117c9 0x1b7a0c9c193190a 0x127c525483789d2 0x261c01582f69093) (w 0x12944b3487181da 0x24de1048936922f 0x1a0a4b3c20f1a09 0x225460e8ac7155a)) (q (w 0x1e0444d80e30326 0x1f82071ca970fc2 0x1e063c08a971362 0x2282071c0e31141) (w 0x38c0c98895031a 0x22d448e8ae081c7 0x7cc3c0418d8c06 0x2252071c88301c6))) (q (q (w 0x38c3c0c193152a 0x271c44140e39142 0x146430587a31176 0x22543e18a970fc2) (w 0x180c56f45198326 0x2a5c3f088170a32 0x7f41ee45198d02 0x180c4ae889b10be)) (q (w 0x64c44a8a970fc2 0x1f821eec5f101c6 0x21ca40bca9714be 0xf760c9889507ba) (w 0x226c42f8bcb1ad5 0x332427a8cd3084a 0xb7c53d81cd1186 0x3ac071875f04e2))))))))) (q (q (q (q (q (q (q (q (w 0x64c44a83dd0f46 0x1ff2138ca970fc2 0xf743d18271102e 0x47c0cd88a30a32) (w 0x9c63c0888301c6 0x228413889250f85 0x20bc0e7835284e3 0x38c0c9889504e2)) (q (w 0x64e65d874681c7 0x1d040cdc0610335 0xf7622583e684e3 0xf9a212c6b90d01) (w 0x180c55e45198bf6 0x1a0c3b047478b72 0x14623d1c4cf0f03 0x1d84340850109da))) (q (q (w 0x5c4dd871b0f02 0x114c0c98005001a 0x14623c0c00f1216 0x10dc340868309f6) (w 0x2143c0890f0ec2 0x1a9a3c0c07f010e 0x1bdc093812b003a 0x1d4c5358347035e)) (q (w 0x23fc3b043478e9a 0x130c0b946f78e36 0x123a0b9c98d0a62 0x2140b986690db2) (w 0x14fc0d2871b032e 0xfc01d848b0a16 0x5c48584530f46 0x1b66002800d001e)))) (q (q (q (w 0x123c3a0843918e1 0x1401d800d11f6 0x5ca247c03f001e 0x1b643a2848f0cd2) (w 0x14fc0cb81a50e36 0x1e043ac848b0a16 0x5c042803f0076 0x242c2298005001a)) (q (w 0x2ff20b9c7a3001e 0x167c30b875f0b9a 0x1954326830b165a 0x3f4289892d08fe) (w 0xf04435448b8326 0x21434f8bfd0a5e 0x1d7c1e0c6270cce 0xac2bf448f82e6))) (q (q (w 0x6bc4b445cd9556 0x1f7400e85368db3 0x1d7229bc74d0992 0x1e062c187451692) (w 0x7400f8021117e 0xa43c047a38326 0x1e8c09480e1004e 0x86c36c8537109e)) (q (w 0x11cc241848f0b32 0x5c24587170752 0x10e40078005001a 0xc2c14984430ca2) (w 0x4a60c9865501fa 0x1400681a50ded 0x74024448f801e 0x1acc24781270256))))) (q (q (q (q (w 0x14de14987530d82 0x2b4a1e0c3c102e5 0x1d742ec857f07ee 0x2d8c237836d070a) (w 0x133c32884390ea6 0x231c1c2846e87ef 0xf04071821b07ee 0x7404d8543099e)) (q (w 0x14dc0d781270256 0xc2c094851508ea 0x3f423984390caa 0x5c24587170752) (w 0x64c0078005001a 0x1d143a38760803b 0x16641c2830b058e 0x3c002800d118e))) (q (q (w 0x1a72094c5950326 0x1c5c0c986cb0c2e 0xf060078005001a 0x11bc2fc842707b9) (w 0x26c2a184cf18d2 0x174c47283c7035e 0xf04149859d0f46 0xfc01c8753070a)) (q (w 0x11fc28a850b0752 0x122c00e88ab0252 0x12ac002800d002e 0x3f40b98473095e) (w 0xf0600784530326 0x1d821eec52b0d35 0xdb42bf85f10cfe 0x26c2a184cf07ba)))) (q (q (q (w 0x1d4c14988e5035e 0x25aa0d7c55f0752 0xa5c427834701a6 0xb4416982cf166a) (w 0x1e8c0d7830b0d96 0x4a41e0875d0abe 0x122c38b874d0ea6 0x11fc28a850b1156)) (q (w 0x11cc25784ab003a 0x64c22980fd02e6 0x3c002800d002e 0x1d7c333884a8253) (w 0x142c24587170252 0x12bc255801d08fe 0x114c07e817308e6 0x1400680170326))) (q (q (w 0x123c095401d801e 0x11cc25580fd003a 0x64c00b845302e6 0x760078005001a) (w 0x1d2c094c19706a5 0x3400b84530362 0x9020d7c00f000a 0xf401c85d5057e)) (q (w 0xb3e15f823c8527 0x180c1f383951349 0x1d8434085fb0c12 0x1d640b98497000a) (w 0x198c2564347803a 0x19a440284930d2e 0x1401d800d0e2e 0xcec3ac803f001e)))))) (q (q (q (q (q (w 0xa3c0c9853f0a16 0x6bc00e8c75100e 0x3c002800d002e 0x7cc149401d8ec2) (w 0x39445f80610e96 0x12c400e87450326 0x1400683470e82 0x76007845302e6)) (q (w 0x1a0427d8cb90d31 0x1c5c34184e90d06 0xbec5cf87610676 0x3400781931206) (w 0x2f3c033403b800a 0x6ac4ef88a90652 0x3426784ff0e36 0x1d343a9800f000a))) (q (q (w 0x5c34181930666 0x1d140b984990eb2 0x3400287390076 0xfe3b0801d001e) (w 0xfc01e8039059d 0x1d1416382ef03e6 0x2a1a01cc1930076 0x3c38d801d0386)) (q (w 0x26e200ec005001a 0x31d43a282c715fa 0xca419883331462 0x1d343a989250e86) (w 0x1d04043808500fe 0x3400b87390072 0x64c00e800f000a 0x2a2c282401d8ec2)))) (q (q (q (w 0x1c5c3418681080e 0x19745cf87610676 0xe400e815f05f6 0x64c007800d000a) (w 0xec52f87448077 0xe43a0801d0326 0x16007800d000a 0x1a0c63b84e50a31)) (q (w 0x163b080050d02 0x38a006c5c301c5 0x16541d2400f915e 0xe62ca83a6803b) (w 0x38a01dc56b01c5 0x16b4071403d8c4e 0x1fe2d980e2807f 0x38a042c5af01c5))) (q (q (w 0x16dc07140878b62 0x64e2ca823282e7 0x38a0d7c5950e9d 0x19bc07142338b92) (w 0xa4e2e580e2851f 0x38a167c66d01c5 0x8b407143478cce 0xe962b980e2845b)) (q (w 0x38a1d3c62101c5 0x18a407143c18c5a 0xe861d080e287bb 0x38a117c22f01c5) (w 0x16ac0714227844e 0x8ae11580e287cf 0x38a1fbc93f01c5 0x171407144278e56))))) (q (q (q (q (w 0x11d651980e288a7 0x38a245cbb301c5 0x272c071448f978a 0x12b65df80e28957) (w 0x38a258c57101c5 0x2cec0714519954a 0x14de4d980e28a57 0x38a2b5ccf501c5)) (q (w 0x2df407145719646 0x166668480e28ae7 0x38a2cec8b901c5 0x2d3407141cb8396) (w 0x8c611880e28b57 0x38a2d6cb6101c5 0x237c07145af8de6 0x16ce2e380e28b63))) (q (q (w 0x38a2dbcc1501c5 0x15dc07145c397b6 0x171648980e28aef 0x38a2e3c5950bcd) (w 0x268407145c9980e 0x46e08d80e28b97 0x38a2d4c5a901c5 0xdf407145e78e0a)) (q (w 0x18864a980e286fb 0x38a313ca6301c5 0x604071462994ce 0x18b631880e28303) (w 0x38a318ca1f01c5 0xa6c07146679286 0x7be2ca81ee81c7 0x1fa14dc5950c65)))) (q (q (q (w 0x1656149828f045a 0x18ce2ea84331755 0x374336ccdd0ea1 0x1c6a337c00507c6) (w 0x1ce4030874111fe 0x2d0c462873a8d97 0xd6c36587030e2e 0x19bc1b4836b0df6)) (q (w 0x1cdc39c80610e82 0x1d043378d2d000a 0x19be39b873900c2 0x14d4251857513fd) (w 0xca458c8afa8d97 0xdac33781c1100e 0x1bce002834b06d2 0x1843a084cf0ea1))) (q (q (w 0x19c40e046f7800a 0xcd43988ab10e76 0x15d40d888f3065e 0xf841f186f70ea2) (w 0x19bc1b4836b07ae 0xd2c39f80610e82 0xca439d46f7800a 0x239a379c6f30cd6)) (q (w 0x22cc456808902b2 0x2ac45cf832105fe 0xf8c3a884ff0de6 0x1d0433783d707c2) (w 0x1c5c002834b00c2 0x9c20acc73f0dee 0xf5c1f083e30d96 0x56439e86890062))))))) (q (q (q (q (q (q (w 0x19b2138c0050696 0x19a336c00507c6 0x126426787311152 0x1cec199846d0ea2) (w 0xd6c1b2831d1686 0x1cf41b4836b0df6 0x277c5e781ab02b2 0x253c38c466f800a)) (q (w 0x133c3838c030706 0x7cc2368751094a 0x19bc40388c9065a 0xd6c1b289df051a) (w 0x1c5c1b4836b0df6 0x1b2c00b866d04e2 0xf5c1f181590e7a 0x2bea00bc00507c2))) (q (q (w 0x1439d8b190cd6 0xca463a8ab08cdb 0x1c5c00b87370cda 0xf841eb83e304e2) (w 0x3745a74017800a 0x1b2e24b84888cdf 0x5fe28b817f0a7d 0x102228bcae70fcd)) (q (w 0xcac4f84409871a 0xbbc0fa82f1065a 0x2642379c7730592 0x14161470589e2) (w 0x236002808c8587 0xf5a2edc0050bb5 0x141b443d7800a 0xf8e00283e286d3)))) (q (q (q (w 0xf82395c0051265 0x141b543e1800a 0xd96002836486d7 0x28023a1c0051075) (w 0x144ce4745800a 0x1d2e00288ca8e8f 0x1b323a6c0051819 0x145bc46cd800a)) (q (w 0x166600285988e9f 0x1d420ddc0050375 0x146e34751800a 0x1d660028a028ea7) (w 0x17123aec00510b5 0x1451d45c5800a 0x1d860028a0c8ebf 0xec21bec00506f9))) (q (q (w 0x1413c43b1800a 0xd6002803484f3 0xdfa3b9c00518b5 0x14517437f800a) (w 0x1600288128f03 0x1e8e22482cf0cc9 0x88e17282570445 0x2e343b9808102b9)) (q (w 0x2320aeca8f1852 0x1f8654287c3821e 0x1a0a314c22d0c51 0x1e7c44b86091ace) (w 0x225c340887f01d6 0xb245d287f88f3f 0x1843be82f1058e 0x2774444887f1056))))) (q (q (q (q (w 0x1df643f8687099e 0x7f45c485bb0915 0x182c30187bf1126 0x17c443f80031132) (w 0x3214415879f0efa 0x310c2ba477d912e 0x225c3cfc6830aeb 0x74352477d8efa)) (q (w 0x129450346a593ce 0x17ec1d386408f7f 0x26623fcc293057e 0xe1424747fd8bfe) (w 0xd4c15686cc900b 0x4e2156c351135e 0x125c1fb41398efa 0x21e14980868d9b))) (q (q (w 0x12aa3bec03d0d2d 0xe8408648138c06 0x20ae01d8664902f 0xdaa417c20d11b5) (w 0x1124236483b8ade 0xe1448b80391097 0x10041ff83cc909f 0x216e12c808c8803)) (q (w 0xd242fc2970c3d 0x28f42c5844d0412 0x17442fc856d1086 0x166402e83a29087) (w 0x174c4de486b8b52 0x89c14988d290e7 0xb8c43d487f840e 0x220e4df828090f7)))) (q (q (q (w 0x2c9a444c5d51695 0x62c4d748938216 0xd2435c81ca912b 0x102630684088397) (w 0x30e459681fb12b5 0x1ab45b386190aca 0x2b0c3b382a71202 0x19c14684cf09b6)) (q (w 0xaf45e789df0672 0x1e0c00181810356 0x1dc43bb8785065e 0x1dfa001c0310272) (w 0x2c4c3b385f11902 0x1d9427f8ac30d0a 0x1e140c08be10006 0x2e2a001c0310f06))) (q (q (w 0x2be456880e1111a 0x19e0d8834f054e 0x313a0c0c8ff0509 0x17ec3f688dd058a) (w 0x2c4c3428bc1113e 0x6c457c86f31036 0x221c27f88510272 0x1ae600180610302)) (q (w 0x13fc35c8ac30f8d 0xc0308181110e 0x75421484088303 0x2a242da8a1512c2) (w 0x221403984fd071a 0x2cc417438d80c2 0x2a240bb814903aa 0x2b2a0eac25500e6)))))) (q (q (q (q (q (w 0x10262eb884d066e 0x1024430849716b9 0x150c29f888f0892 0x2c0ea84cf11e6) (w 0x1bdc03986fd071a 0x18444280251522 0x6c419788190f8a 0xc400188a50272)) (q (w 0x19c0a240258302 0xce41a7828d00cf 0x604452884d004a 0x4e400181b115f2) (w 0x1e944268702804b 0xce457c8066828b 0x19e0d8834f051a 0x1e1c5618a7f1921))) (q (q (w 0x1c0c3c6878b00ce 0x2be40128145065e 0xc19a82850362 0x26462041458272) (w 0x19bc06e8473025a 0xcd40a287911ac6 0xce41a78a6d051a 0x4e400181b115f2)) (q (w 0x3745684145804a 0x940a287a710a2 0x4e400181b115f2 0x2ec462c83448007) (w 0x7c2648aed0a26 0xbdc462864f0596 0x3740d282f1025a 0x96536866f181e)))) (q (q (q (w 0x2c4c3d781fd1059 0x13fc17b81459586 0x20cc40e80250f1e 0x4e401888230ede) (w 0x60600188310bda 0x17c45888cdb0b09 0xbb458988ef105a 0x943c784ff0ca6)) (q (w 0x208c3b78833103a 0x20c42f681390062 0x5120c0c1810006 0x2074012878f09fe) (w 0xbbc41885ed1046 0xc3b788330302 0x335a001c0310272 0xc663b86830c02))) (q (q (w 0x16820a2c75d08d5 0x21d20c0c40d0822 0x75658f84cf1626 0x602142c8c110e9) (w 0x606142886d0b76 0x6042af88c110d9 0xa16252884e8303 0xbc20c0c18110e9)) (q (w 0x36ec234416182c2 0x128c38284f110d2 0x21a2176c40f081a 0x58423e87971a26) (w 0x14ec57c864f0c9a 0x21d4176813915d6 0xbb6207840d0816 0xd160c0848f10e9))))) (q (q (q (q (w 0xd1443685c11535 0x21d21a2c40d0816 0x21940b0879711fe 0x103c205853b068a) (w 0x121c595416195f2 0x21a411685a90df2 0xb1c23e880b0fe2 0x103c20686550592)) (q (w 0x21e40b08181007a 0x103420583b682c3 0x21b20b0c16106da 0x5860b085c103aa) (w 0xc15f835515f1 0xe29a81610d12 0x6344bf8a9f1999 0x48c1794161857e))) (q (q (w 0x11f424181fd0caa 0x24943bb88690f6e 0xdcc43282ed0e0a 0x17041dd83b706da) (w 0x102c3fc816110da 0x21d4149840f081a 0x5860c080030272 0x1ddc03088fd10c9)) (q (w 0x11f44058869138a 0x1fc4575864d0cee 0x21d40b08823066a 0xc09c840f081a) (w 0xc24588788007 0xe8403f40038302 0x2c37d407f859e 0x4e20b0c0150026)))) (q (q (q (w 0x72409c41818942 0x7262518138831b 0x4e20eac5450271 0x71c09c42ed89f2) (w 0x7160e28138838f 0x4e21a2c4f30271 0x13bc09c435589ea 0xeee2158138871b)) (q (w 0x4e2204c5230271 0x149c09c440d8a42 0x10a629281388823 0x4e2215c5470271) (w 0x10bc09c44698a92 0x10d621a8138885f 0x4e2243c54d0271 0x129c09c44a18aa2))) (q (q (w 0x126e24d81388947 0x4e224ec49d0271 0x152c09c4495892a 0x73e0e78138894f) (w 0x4e2277c54f0271 0x139409c44e389c6 0x139e273813889cb 0x4e2278c51f0271)) (q (w 0x6f409c41bf837e 0x6e60dc8138837b 0x4e20e8c1d10271 0x156c09c41cd839a) (w 0x13d62a9813889e7 0x4e227cc5550271 0x156409c44fd8aae 0x147e29a852e8273)))))))) (q (q (q (q (q (q (q (w 0x104a290c5350a61 0x14d425744138a6a 0x140e29a8502895f 0x141a282c5350a09) (w 0x14d40e945078a6a 0x12a629a84a883a7 0x1242291c575196d 0x20c00244918ba2)) (q (w 0x149624f8816800b 0xdf21ecc3d90bd1 0xc062437d8102 0x6000819c8007) (w 0x23416183dd0c8d 0x31dc2728160818b 0x14ea0b0cc430d06 0x5842058683099e))) (q (q (w 0x89c03f4161881e 0x1024541407f874a 0xf762f88680833b 0x1a1a205c42f0c91) (w 0xe84365440f86aa 0x5860b088748a4f 0xf0a297c2131479 0x13c41d084b106fe)) (q (w 0x1722298c42f0302 0x112c1b4837f074e 0x14d61c3865b089a 0xe842588a5106fd) (w 0x151624b895f059e 0x2322a3c2130201 0x1843d745498c56 0x132c332454b8ece)))) (q (q (q (w 0x194c183880c8997 0x540058270860f 0x26b22a6cab90026 0x58407a454f82c2) (w 0x15460b089f881eb 0x1c222a9c1610d59 0x584360455582c2 0x1f60b0807c8aaf)) (q (w 0x1ac22acc1610d85 0x584387455b82c2 0x17a60b086f48b0b 0x24022f6c1610d55) (w 0x58456d466f82c2 0x3de0b080f68cef 0x2db2355c16115a5 0x5845c546ad82c2))) (q (q (w 0x1ae60b08acc8d63 0x3092360c1611771 0x5840da46c382c2 0x11860b08460836b) (w 0x22da04bc161012d 0x58423346f582c2 0xe0e0b0838288cf 0x2e02069c16101a5)) (q (w 0x58421146f782c2 0x1bee0b088bc8847 0x1a4a000c1610001 0x584568469382c2) (w 0x1bce0b086f28dfb 0x92381c1610e05 0x66c3ec402582c2 0xe04475811c82c3))))) (q (q (q (q (w 0x18063008612823b 0x184e1bd86ff0aa9 0x149e16784490a4d 0x1c1657280550025) (w 0x14c2384c3470ef9 0xb3c1d086cb0466 0x138c3f645318892 0x31fc4cd86cb871a)) (q (w 0x138c453470f870a 0x28f44db475d8896 0x7440df80c48eef 0x1d5a3bec42f018b) (w 0xd542a6479789ca 0x148c34147b789ca 0x16e02d82408a47 0x15c3a082e31a01))) (q (q (w 0x19ac549824700a2 0x19a4204869a8fe3 0x102e2ea840a9017 0x27bc10c8b650479) (w 0x10d409c48178736 0x20be21783ca9047 0x1a0c63b85fb0f2d 0x18243aa47978d02)) (q (w 0x13b434188848eab 0x213e607879b110a 0x21960df81d10119 0xb0a434c5db0c89) (w 0x6fe1a88353037e 0x1202161ca990a3d 0xdd42c140ff81fe 0x1a44553435183fe)))) (q (q (q (w 0xea42dd80fd16c6 0x1e5c442486d8736 0x21d62ea89848f2f 0x1d5a43cc219047d) (w 0x203a446c4e506aa 0x1c2244bc32f18ea 0x71c0464899881a 0x1eec15b87f09137)) (q (w 0x220435181f50ba2 0x7cc41c83830ab2 0x220440b887c9143 0x16e42e888570e9e) (w 0xa8c05087f11112 0x228404781a7069e 0xca419588870fea 0x9c0f9832d065e))) (q (q (w 0x233c06a89db1192 0x69e4078a250fb2 0x4da3a7c6f30ef1 0x17419487f5021e) (w 0x1bcc1a78779032e 0xa8c51287d91072 0x205e15b87bb0e8e 0x43c3308a85131d)) (q (w 0x221c335874f1a02 0x23243fa832f03e6 0x1d1c3dd88170652 0x20e415b82c1055e) (w 0x1d3e2e88a250fb2 0x188c40bc32f110d 0xebc32083fd0eae 0x1eec42786070922)))))) (q (q (q (q (q (w 0x1f642e888390de6 0xca43fa43fd944a 0x1de419788870fe2 0x1f6446481f307fa) (w 0x1e6c3a785d1144a 0x1e6c376888487fb 0xff444089eb0f76 0x69c51287d9101e)) (q (w 0xff62df8b56834f 0x8c2303c7470c89 0x1884116866106fa 0xdf624588168463) (w 0x16be2b5810b0b5d 0x69e40781a706f9 0x22921bec5750cfd 0xa417b474f9182))) (q (q (w 0x51c046402b8056 0x1bea3f8c10b1b0a 0x3a422c881783ee 0x1174232843d087e) (w 0xa4c11684ac81d3 0x135426e8584909f 0x9c06b845d0d5e 0x161c59286510ac6)) (q (w 0x17041b9857f0862 0x17d42f988168863 0xb5c116831289ab 0x158e115895889bb) (w 0x161e2ea842f0799 0x61c14a85d90fa9 0x28e44f785a11312 0xe6c2af83730422)))) (q (q (q (w 0x1ee63dc8aaa902f 0x1e9a450c74f113d 0x16ac18948a3868a 0x190a2d5c28f045a) (w 0x13b46af43e787ce 0x22ae6218683114f 0x1a02456c5d11a61 0xb7466a40318062)) (q (w 0xe4e1dd8392915f 0x15d2459c22d01c5 0x27245ac4cf1806 0x27c29d48b78a26) (w 0x24404a8540813f 0x17425281408123 0x22e664287cc812b 0x2cb236dc9250db5))) (q (q (w 0x20b22cdc64b0b36 0x1054097464b9182 0x19442cd847c825f 0x4bc18544158a26) (w 0x1954182847e825f 0xc2e270853e860b 0x21ca04fc09f0a7d 0x89c1f0447d842a)) (q (w 0x274436d864a844f 0x144c19a8305190a 0x14ea325c7e30b37 0x167c09746db8756) (w 0xd0c56484150b2e 0x4be28983050682 0x166c19d8c751031 0x4bc24143058c96))))) (q (q (q (q (w 0x4be28980fd0db2 0x18722cbc39f0601 0x12bc2358c930bae 0x2cb4097859f0752) (w 0x1f421c864d0e66 0x284423f8483110a 0x3f455189810db2 0xd0c28984730f06)) (q (w 0x4be182859b0682 0x166c1a0c3571061 0x8ac11f4343866a 0x7cc2cfc2b10526) (w 0x2034184892c8c3b 0x105444488610736 0xbbc0f982b10c3a 0x4bc18282c70376))) (q (q (w 0xd0c2cd83351062 0xac60e78356825f 0x23aa182c4a31501 0x11c21a1c1c90aea) (w 0x6341ab44158aea 0x60421784f28b37 0xa9c152855289e7 0x192e0e6808c8c3b)) (q (w 0x1b0a326c4550335 0xcb40fa86a70c3a 0x11341b446c39192 0x245c01c85ae8db3) (w 0x232399c05d13ce 0x92a439c1cd037a 0x13242a7424b83fa 0x203432884809177)))) (q (q (q (w 0x130c28f46518736 0x27bc6e0889e8a3f 0x230e1cd8bee917b 0xc42463c5d10fbd) (w 0x8942bd8747021e 0x234e0cd88569197 0x1dda46dc2290119 0xc546ba865902a6)) (q (w 0x42c1718057121a 0x218c642882111a6 0x232c38382e3171a 0xc420a9c05700a2) (w 0x1c1c0858153046e 0x120a9c8cb00a2 0x232404688091126 0x91c12281f30452))) (q (q (w 0x243409b818b0e8e 0x42c17185b902a6 0x16ec42e85470fa6 0x252443142378b7e) (w 0x42c11b88d311bf 0x16fc642882105c6 0x43c4e18136846f 0x1c1c39382a30e8e)) (q (w 0x21744658153046e 0x16e42df85bb1042 0x2a143ca4237990a 0x1d1c15789df021e) (w 0x232c38387270546 0x2592469cc851042 0x27ac1778809058a 0x277c3da879503fa))))))) (q (q (q (q (w 0x218a472c2a3056e 0xfd4593819f0c9a 0x202401582cb0182 0x27ac10182ef1556) (w 0x2992473c1fd18c2 0x81411f48eb80a2 0x1ed44758707044a 0x217408788e511ce)) (q (w 0x3214410823711a6 0x4cc02382d491cb 0x302c51688630cb6 0x23241708809171a) (w 0x9145fa81f30e0e 0x1d1c0468229047e 0x208408f88d311ca 0xdb420a48d3990a))) (q (q (w 0xb5448881c910c2 0x21741708b8d10c6 0x2fd40f981530e0e 0x234114823f048a) (w 0x3214410811f0e8e 0x2e34431423f91a6 0x72438382d505c2 0x4dc09d805102a6)) (q (w 0x234c11f810f037a 0x8fe6428821023e 0x157c55585f11295 0x1c1c10c821510ba) (w 0x91c0f3824503e6 0x8dc11f80570582 0x8941038242847f 0x10544828706882b)))) (w 0x1444938706882b 0x8fc3e982d7082a 0x47f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17780534069264881301672475809391337476),(1,3726679198787327926308),(2,139648782508177),(5,128657491853445),(6,15638241382),(7,100617126215782),(8,14698373267),(9,128657491853459),(10,128657491853475),(11,9335011857087903858753),(13,1482796),(14,13423403111),(17,663568504858214719061443706896),(18,38386973738387539285483545),(21,4630945797),(22,8560226109437932511365),(24,1144053407868625022),(26,108312969625746),(28,14362927207),(29,15369789542),(30,17114718310),(31,9076870068534930620518),(33,328791912003870725),(35,8412688192243150422181),(37,62870636594534725597626501),(38,882800644452352133),(41,968376734759198867),(42,139103590523037),(45,8560194570494498078865),(47,900803498022609028),(48,5704785945),(50,122606016749714),(51,38386973738388089041428505),(59,8117549279966917795987),(62,222654191878160),(63,1044953324540158054),(66,9076870068534930358374),(67,130855172620390),(69,1139539363417579677),(70,11678236816),(72,53332622319629),(73,837725059920863261),(74,117111478550681),(75,262472608100382516163746652205),(78,53332622581777),(79,53332622934033),(87,127554490237073),(88,127557375934609),(94,47833453600787),(98,8560226105037402456160),(105,1765446791144415257),(113,102816619479142),(116,17614380564840611455486289553618477085),(120,207993875130472238561800372228),(122,163424709612943488351884935172),(123,215421515808933400127878594564),(124,247715023881969684),(127,391858252256043027),(128,12148048019),(130,84023517550922875531362322),(132,102266796236865),(134,9076770979995400216723),(136,8191327264457341788313),(140,138550679445563),(141,1139538264443166822),(142,8117540287061918163080),(146,53332018634781),(148,1581089),(151,69825498636343),(152,6678523052597913075780),(156,999917878492004448),(161,6678464537692285845532),(162,8117540287062253871261),(163,945856537733341331),(165,9408830389920510238877),(166,66497819971824076374573100),(169,70126147047254792164417608),(170,16912916534),(171,1004356048922353693),(172,729663412841750553),(174,77075884013484629795512473),(176,954862085572403252),(178,4706034071859358215387355275894882),(179,12913288357932669026327),(182,972894629782790297),(185,9076870065234516426854),(186,9335038892430503157900),(190,9335038892431375573125),(191,69825498677279),(192,119311307448416),(198,106113677893728),(201,819750800901554279),(204,47834258989078),(205,116556756066369),(206,77076990962255236231798880),(207,25390246441303525124358148),(211,116560715481153),(212,436900845800628241),(215,100067035111527),(218,19344510362924130330935312),(220,88521357631584),(221,106114550341785),(222,88521357598816),(223,1581152),(224,1108009767241474229),(226,88521223381088),(227,88521223315552),(228,119311307055200),(229,9408744797883727650852),(230,88520954880096),(231,106113677860960),(232,106113677795424),(233,7084274890716363227233),(234,122610379333728),(237,17047134334),(240,138550679953473),(242,139104127500388),(243,127555161317512),(244,207993875831552098353417461764),(245,128654404575399),(246,1108009767241310371),(247,125359560679527),(257,468429891147571245),(264,463922444504834121),(267,70126110063690805182267524),(271,138551351492735),(272,1135028615890337820),(273,1017916331868324003),(275,986380137414033510),(277,11745419366),(278,12282290278),(279,100616522457190),(280,140200014717030),(281,15638012006),(282,247725469846380563),(283,900820541056557159),(287,70125077059520830200668232),(292,138550612844609),(293,66498890031570548171382829),(294,11073413173),(295,737829794609565677363315097612),(297,102816619536547),(304,837764648983994501),(312,9334782164709875376193),(314,60480119693379),(315,17046683700),(316,7564007341219380437125),(317,486445391383437348),(322,1031441426146336871),(325,8412670159699074383969),(327,16577388646),(329,1908838),(333,1144045712696500327),(336,131407210209416),(340,102266795630628),(342,12953542839),(344,12953264224),(345,9076622340859752013909),(349,1139531114798645405),(350,572010485097168925),(353,9408911456913363026017),(359,16577650790),(362,1026937271796375576),(374,139103053258848),(378,32439150084116),(380,15906586797),(386,110511657263200),(387,3800421132487614685207),(389,861635587262143582095725035548),(391,819754096751288372),(392,12282282134),(395,90170154450968),(396,55529028624429),(397,29140078239749),(414,118209782390937),(415,963869837133758550),(416,16912744512),(417,1139527813981954144),(418,121510330343520),(419,17114783846),(420,129755862401169),(424,3837377684774920232965),(426,139103053652064),(427,1581216),(429,89070240825411),(434,108312768168068),(435,109412279795844),(436,116009349562500),(437,124805442584708),(445,11953868503918762827780),(446,139104060350560),(447,1053962173867958469),(448,120960709206169),(449,30527812154203187353722896),(454,121510330736736),(456,7969952822025300385970),(457,7822360849539354624096),(458,1026932878649892996),(459,1026937276964839556),(462,179226167279687),(463,138550613155986),(464,118210990497894),(465,14362935495),(466,15235047526),(467,16040943718),(471,125908041466029),(472,140204242616464),(474,14647169694375189192722),(477,14027432032),(480,140203773485158),(482,534852968530387177594783252633),(490,4021867639112643133484),(491,112710814679172),(492,8634121187518869840077),(494,2072685),(495,9076798001594171441305),(496,120407396073604),(497,129203489095812),(499,71335183583371458252169318),(502,53332622811168),(503,9335106469518751998149),(504,2064565),(505,46734747738132),(507,7969961829224621981798),(508,663550369827195340507324743684),(510,495452590436966473),(512,8560284664479895593096),(514,125358554259597),(516,140202699579488),(517,129755862401120),(518,140202699612256),(519,139104060285024),(520,140202699120736),(521,941364485729419361),(523,1482925),(524,1062946280693801093),(528,1513254010118275088),(529,3542139695506580029456),(530,139095133954084),(531,1071967224515027046),(532,122609976205408),(533,122610379268192),(535,14027399264),(536,3984951630217771237405),(538,14026940512),(539,139102919524565),(544,12886384704),(547,14942268070955837972498),(553,1062975419899781222),(555,3837283095438648811537),(556,3837377677628765667349),(560,1842025578270933025),(561,8633995063636337598597),(563,1967557159286397832119031714529298),(564,122610378874976),(570,140203102093414),(574,125909249630341),(579,121510599204960),(581,2089062),(583,139103590449254),(584,15369535661),(586,119311441764448),(589,119311441666144),(590,119311441272928),(592,121510061940832),(593,119310501748832),(595,122610110439520),(596,977398781112287329),(597,129757741351014),(598,1108014716520022118),(599,977398780306587745),(600,129207046316134),(605,486445941139087405),(612,2080579604),(613,1108009767845380251),(618,269901457261869364899290955780),(619,3984960646213118894125),(622,135252212621414),(623,30240126902307),(625,121510733455456),(626,139103053766752),(627,121510732996704),(631,121510598811744),(632,122610245099616),(633,990909029500059744),(634,999920078052524128),(635,30225580658763285592686596),(636,999920078052130912),(638,999920077515260000),(641,9298154428528259072097),(642,8154442781860312612961),(643,9298154428527721807969),(644,9298154428528259072029),(651,819744746271850540),(652,8781695138458540515430),(653,12913288357932669026334),(654,12913288357382577635358),(655,1004424227301081185),(656,1144036915529629793),(657,139094664052764),(658,9076766468696171503718),(659,999917329072070758),(661,15369347174),(663,129208187396277),(664,968391031362732128),(665,116558433640501),(666,8560248632933829091430),(667,9076829505347931750502),(674,8375790200495499944038),(675,15369412755),(676,140203772854416),(677,864785696656367660),(678,9335106463470297022591),(679,4648840745043095699472),(680,3800475185030400983044),(681,217706389553168),(682,1783483732595408962),(683,213858098855952),(684,215507366297616),(685,224853215133712),(689,127555093987430),(692,116561655931021),(693,12282151014),(696,1044943977483362406),(697,1031441426750562406),(698,139103053717600),(699,100617260548198),(701,1044961019913699491),(702,139102986543277),(706,1837526928123854914),(707,972888033585070176),(714,124258102992998),(715,16912916626),(716,100615918256230),(717,12953296992),(718,130857722814566),(719,106114617475174),(724,140201021595750),(725,15369429094),(726,1108014715043725414),(727,1031424930250555494),(728,1139536614034833510),(729,139103590260838),(730,120960574849203),(731,125907370434662),(734,486445391383535689),(737,12282380390),(738,1022416633161990246),(739,1067478471247413351),(740,1108016365787439206),(741,1108014716520284262),(742,3984965150914137309189),(748,499958389490360388),(749,11879686302),(750,549500184615862322),(755,1108013064971018342),(756,1769972933713297474),(757,122605680648262),(758,1806001730732261442),(763,8154420250116200046739),(768,9335119974267702583350),(771,130857723101342),(777,262470492258837264976979705860),(782,1783461189855322142),(783,1648386740300103726),(784,140202900643942),(787,12282364006),(788,905324141422518374),(790,9408947487359381135462),(792,140202900766822),(793,110514207752337),(795,30240126771225),(796,140202632347720),(805,783714856452956256),(806,8523522113),(808,463918595274227734),(819,17114775654),(822,9408654718194666209334),(823,32039854976030799500132368),(827,217711825657872),(830,14499708363115835637818),(837,3800484189480675581997),(841,314470018906856187842930130960),(848,30225580658762185879732228),(849,1769950939722170372),(850,968391030155190375),(851,1787965338231652356),(852,1805979736741134340),(853,3911101602428839280644),(854,22971287808256118655918084),(855,1842008533760098308),(856,163424105150033683786210869252),(859,1787968635558502404),(860,15053020599040051159106),(861,414377897445457925),(862,3219725),(864,32040260867454665727688722),(865,240180317295729885812147503108),(866,14647120165776485146642),(867,1148553150748860438),(868,3219733),(869,9371999953267587006560),(870,7933059333877948137574),(871,3219805),(873,1108014165824995506),(875,125908377215149),(876,117112149655684),(877,3579091739247060246597),(878,499958389288804420),(879,139104127500332),(881,3252519),(882,12148056108),(884,3350823),(885,3219755),(886,1139527265568399444),(887,9335106465116410019864),(888,135254360121491),(889,2435262984144590053401),(890,220701673461628944),(891,38387305887873855056781328),(892,140203706269879),(893,32039854976030798694727684),(894,3578965623612744343572),(895,3252549),(897,4685770268035317473305),(898,9335083946572611035283),(899,900808995714924616),(900,17114579046),(901,16510279843),(902,774708206148550700),(903,628943666104088004931225632864),(907,1144003375592931454),(908,1026909785281298532),(909,729668911339962396),(914,139102852137014),(915,1044961019443748997),(917,70125667436400930001584260),(920,963859390498111574),(921,1031441426146582681),(923,810737003167514676),(924,864780198695960640),(925,819744202422255670),(926,729666712316706840),(927,138549337931908),(928,954852191243370580),(929,120409074065540),(930,1031443076219314340),(931,1450142),(932,74357571964423071751127220),(933,108314177724548),(934,968374537145401488),(935,17047527550),(936,990909026882699396),(937,74357387487973486938742937),(938,1139541012484096084),(939,1053962173800874068),(940,14295916725),(941,138552692711449),(942,8449595192838920413280),(943,110513200857246),(944,110512596877470),(945,16979828820),(953,95668317429913),(955,8560320698775345209508),(958,8560194579840010862688),(960,990912327095525533),(969,50583239565331),(971,14227865684),(972,1053962173263609884),(975,16980287584),(977,1017931727581364326),(985,549497985189953586),(987,9335106465118758625376),(988,99513050914917),(991,8449626716386238865554),(993,824254399589310608),(1000,7674638256168252833925),(1002,4649079464410648657936),(1003,1062975419631042693),(1006,2080579592),(1008,6752292043634789974149),(1014,1144042962843959422),(1016,7748456765357869441171),(1017,1787965339506868228),(1020,139103993077862),(1022,1139539913710674121),(1026,1139536614101950566),(1027,837758600931737658),(1029,17114521696),(1030,463924643527991334),(1033,139103590187110),(1035,38085000704554443385512009),(1039,130306423800013),(1041,999917875270656096),(1042,1135017064173068359),(1045,1108011416508842086),(1047,8560262138234951237728),(1050,1787965339506991108),(1051,1139541012685430828),(1053,125909316288644),(1055,7896048737294730068119),(1056,125905893884040),(1057,1108014716319080626),(1059,7859155249146639884435),(1060,7933005275836261277832),(1061,118761685950660),(1063,135255702298726),(1065,7859218299540953260168),(1066,125906229526664),(1069,1058448728246173840),(1071,201219084509290),(1074,106114550341728),(1075,138554170360012),(1076,1071986467646316702),(1077,9408803348528047005798),(1078,524924963852258191613712850969),(1079,8412688192243150037129),(1080,5704687621),(1081,95668317397088),(1082,140201692831919),(1083,118209782366361),(1084,127555161325607),(1085,1107986124788408467),(1087,106115020120166),(1089,584378427566128469632441680012),(1092,110512731095193),(1094,9335106465120100548692),(1097,1148520721598849171),(1098,102816619438239),(1099,954862635328372801),(1100,140202430218336),(1101,783714856452989024),(1104,17046683748),(1105,9371941402068545962012),(1107,9372085528807869751422),(1108,436899197472735261),(1109,139654956556414),(1110,8707894651364618895560),(1111,1108009767576969363),(1112,900819442350571592),(1113,12550856806),(1114,9335047913917569835025),(1115,572010484828872721),(1116,12080119860),(1117,38083303383393039634563088),(1118,628942455480663468583181426726),(1119,30240126828564),(1120,2072805),(1121,3837386685926860963862),(1122,3691421716),(1123,128105185050676),(1124,3959857188),(1125,1044961019913592985),(1126,15369412786),(1127,3959857172),(1128,127554490146961),(1130,38387453524891685003911241),(1131,12953428128),(1132,905320293131681831),(1133,100616522416272),(1134,55528894382125),(1135,7379521886082231681096),(1136,7969961814379738636420),(1137,128106527227976),(1139,33234411946993812735691004015586746413),(1140,12550840484),(1141,1044931882184286341),(1142,9076798002144061595846),(1143,139104060350621),(1144,35737349365785),(1145,572010485164728352),(1146,12215296054),(1147,436900846606229533),(1148,1482899),(1149,9076770979996407218326),(1151,16980287645),(1153,2023605),(1154,12282404997),(1155,8560320674032709083269),(1156,130857454665921),(1158,959364587500781715),(1160,56631627382820),(1162,436895897662758932),(1164,11878793260),(1165,9408303396187145691161),(1167,454911396825079828),(1168,124809067012292),(1169,120960977666261),(1170,2072749),(1172,8117526748223543328905),(1173,12282257558),(1175,12282405028),(1176,9335119975917640220700),(1178,17114710199),(1179,1031424931794280584),(1180,135252212474006),(1181,1031448573777617077),(1182,8412580045369423429668),(1184,128105184821300),(1186,842269349196890252),(1187,837753102097981464),(1188,140200014921878),(1190,16980475997),(1191,139103590695076),(1192,12550840364),(1194,1044961019913592968),(1195,15369347208),(1201,9298113829601494147092),(1202,102816283877533),(1203,1139536614974324909),(1206,824253850504642696),(1207,29139474128901),(1208,119989614221898740826284083),(1209,1482810),(1210,7859155249146438557843),(1211,1135037413527871660),(1212,117112082825309),(1213,127556302176392),(1214,102816619552941),(1217,1112518865903722669),(1220,468414498119122961),(1221,51682885672982),(1223,70126147164364328548991108),(1225,486445941273698340),(1226,1076489516108578987),(1227,8560248627436069265541),(1229,129208187396292),(1231,74357018553099709329178777),(1233,1044961022799683717),(1234,139102919499972),(1235,8449599696438547857613),(1236,436889297707253777),(1237,1044961022799298693),(1240,46732801245209),(1242,968374537145335961),(1248,1062977069368344687),(1250,118210050842777),(1252,140200014921894),(1254,454914145604149268),(1255,3837377677627759034388),(1257,9335106465120168116248),(1258,7969961829224420925593),(1259,486445941273698372),(1260,50583374045252),(1261,954846687443263509),(1262,50583374045204),(1263,53330676416541),(1264,99516004057112),(1265,495453140528414767),(1266,3579051173862111911956),(1268,887266307975061540),(1269,55529297059885),(1270,60480052568134),(1271,463926292795432998),(1273,414377898519330841),(1274,8191322751510859112615),(1275,3691421732),(1277,139103590695093),(1278,1053962173733765298),(1282,1044935730676400291),(1284,120960709206217),(1285,29140413816857),(1287,1112510068736827588),(1288,30240126844950),(1289,16980344941),(1291,50583239565341),(1292,1581229),(1293,46733808017427),(1294,16980345037),(1296,83018967040070),(1297,1751936541212688388),(1298,14228562004),(1299,53332421566534),(1300,14227767348),(1301,131403183644834),(1302,102816619552918),(1306,1062977070240997552),(1307,1062975421309067460),(1308,47834460635158),(1310,129208187396260),(1311,15772459172),(1312,8449581680390435315910),(1313,414379000178581533),(1314,8412399873894994190360),(1315,7674638256168789745804),(1316,463918596079820822),(1318,7896071205259382882324),(1319,70125851980432551267664017),(1321,454910295165779973),(1322,135252212596911),(1323,824246703007883400),(1324,463926291520135173),(1325,9076798002144061104275),(1326,8560262142083443769353),(1327,46732935602205),(1328,1031443076219551877),(1332,792728653180010605),(1334,3556974611),(1335,59380608049219),(1337,16577421482),(1338,140203639267515),(1339,130307497607301),(1340,12282405037),(1341,17114685623),(1342,129205167079597),(1346,783712657094131845),(1348,990887036516016261),(1349,140204243132635),(1350,118209782366367),(1351,1148518520830763155),(1352,12550774947),(1353,9408663733091710558361),(1358,140204243271775),(1360,954846692409614360),(1364,495453140528439334),(1365,59380540940324),(1367,31435797993682746101833796),(1369,109963310071866),(1370,1135006623913361540),(1371,17114620126),(1372,1053962173263904832),(1373,1053962173263806516),(1375,1139541013557887076),(1376,314468810091802611547631894544),(1377,16980345005),(1378,463926291855884326),(1383,1053962173263970376),(1386,1053962173263822902),(1387,121509256028245),(1388,9335083946572611223604),(1390,12282404908),(1393,436896998315237401),(1396,53332421550100),(1398,212945636025510547506212257796),(1401,52232909922324),(1402,139103590645933),(1406,5704687635),(1407,1499317),(1408,572010485097603104),(1411,53330676416537),(1413,1139541008322428956),(1414,15906676780),(1415,1139541009933041716),(1416,1139541012483932224),(1417,16980418780),(1419,17114579127),(1420,99517815881782),(1421,6174711875),(1422,15906676954),(1426,486447590608248900),(1427,140200283398294),(1428,3984965149814021595204),(1429,1148520721598955670),(1431,77078097266947867659722822),(1432,140204243247279),(1434,1769950941131726852),(1435,140200014782623),(1436,1783478784927080480),(1439,12550643859),(1440,1135009922045681796),(1441,1148542163887808695),(1443,959382182841319577),(1444,1876149),(1448,118760746303633),(1449,572010485164728400),(1450,16980336853),(1452,46732935602201),(1453,51682885394454),(1454,972894631594893445),(1455,959382182840967301),(1457,4058752127208035762198),(1461,51682885673030),(1463,887268507200036962),(1465,29319956398873819344125968),(1467,76774906955189633609343102),(1469,127556570628229),(1471,135252212498595),(1473,65289410742128095838478472),(1475,1416248422593385538386665881712020217504440336),(1476,486445941139087396),(1478,1148518522240049296),(1479,262472608284899501994368417808),(1480,14499555219834226884629),(1481,1004420376862843026),(1483,46732801318917),(1484,135804183290052),(1488,14462814860124271362078),(1489,864790645331607616),(1491,29140413898787),(1492,896319142197739652),(1494,130855843995824),(1495,9335119974269178839068),(1496,53332622319625),(1499,106114684526745),(1501,7084364974254185283648),(1502,118757927362696),(1505,7969817686545936883848),(1507,139094731243552),(1510,468429891147571236),(1511,3557007379),(1515,17114775727),(1519,1482915),(1523,125907571703941),(1524,119988322805685196995837956),(1525,139101643276332),(1526,1031438677367636101),(1527,3837386685926659637270),(1528,1044961021926809733),(1529,127554959843461),(1536,114905475416096),(1537,436899746289295377),(1540,1044931881580241029),(1541,135252481073327),(1543,32439150026777),(1544,16980467941),(1545,135252481073318),(1548,3837377684774920298501),(1549,3579060193705750372372),(1550,16980467885),(1552,12148162693),(1553,463926292661215268),(1556,140200014921903),(1557,139104060399829),(1558,1031449123533430937),(1559,8707908163813036957892),(1560,1062977070777917636),(1562,1067482316853887130),(1564,1787965339506868253),(1566,1026920779122245697),(1569,2072811),(1571,12214255644),(1572,16980336797),(1573,130307900006578),(1574,1482885),(1575,120409074057373),(1580,69827176415279),(1582,990909029164687524),(1584,55528894341140),(1586,1148547663123841200),(1590,9335083946572611239990),(1592,414377900465627161),(1594,1532085),(1595,2072781),(1596,463922444504809545),(1597,1724168240718031729039991730528277),(1599,1031445275377049801),(1600,486445391383273517),(1602,193),(1603,1026932878649893029),(1605,15369429173),(1609,1135035763789561884),(1613,866596112242180292797012377630),(1617,15053110669932885622814),(1618,436884899660742664),(1619,9335106465120168443968),(1621,12282150951),(1624,76473192162263870943240276),(1626,9372085521654668328988),(1632,1108009767241474231),(1638,1053968221517553861),(1640,1053962173935091798),(1644,9372085528807870210174),(1646,128657693253660),(1656,118757524684933),(1657,79792941346134117385961476),(1662,972865490711093381),(1667,1071986469257224337),(1669,1053967671761666148),(1672,1053962173263577112),(1673,1139528917520195737),(1674,9408830389920846012573),(1676,8412688192243150422153),(1677,1139539363417530501),(1683,436896998315434013),(1685,1139523416405287045),(1698,837768495260770356),(1699,1026922978145501249),(1703,9335119983066211582004),(1709,7379400247656378327068),(1712,842260552030036108),(1713,117656267792451),(1716,16980418653),(1720,900822188578897985),(1721,12282355862),(1722,100615918370960),(1723,824245053740466309),(1726,64987585048016423962181697),(1727,4686026994657910317094),(1730,86321931665553),(1731,3837386685926861209608),(1732,5645379301272529387612),(1738,19949268479188367631859716),(1740,824255500577439880),(1743,32946327961800136819097604),(1745,269896318663066731269622743044),(1747,572010484829143062),(1754,51682885648415),(1759,824215362966577225),(1760,6752080344761731047497),(1761,972878135094829192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba20ac8b1125d 0xa41fa819f059a 0x3184555891108aa 0x1ed44e4886305aa) (w 0x47c0eb82e1040a 0xfd60f98c851042 0xdf4177851316b5 0x218407985f110b2)) (q (w 0xb544738aab0d4a 0x1ed40f98237023e 0x22c66428821041a 0x218c4e482c505dd) (w 0x8e41fa87071162 0x8fc2e888e303e6 0x18e21fac4150fa6 0x80a458c98b0a16))) (q (q (w 0x7f45c485f5033e 0xc5442c80f31162 0xb1416582cd10ee 0x19ac00c823711ba) (w 0x168c30b8934833f 0x8dc10c855f1163 0x67c3da82b7047a 0x3046d1419f80a2)) (q (w 0x318446e82031556 0x2fac43048d383fa 0xb5422a88d311cb 0x47c00c819f10c6) (w 0x8fc47185d1046e 0x321441084150fa6 0xa4469419f87ea 0xb54630891108aa)))) (q (q (q (w 0xb045c648d383fa 0x239247ec2e11526 0x1c1c47e886311a6 0x10543e983f5033e) (w 0x47c11f88e30ba2 0x67e6428821046e 0x366211fc2e11719 0x2a3c3ca42ab8556)) (q (w 0x66c46f43f581d6 0x208408582e308aa 0x19ac0024415990a 0x4dc0c583151aea) (w 0xb8c20a8857121a 0x54a20ac19f0216 0x8dc473885d11c6 0x20840cf84150216))) (q (q (w 0x211c6b848d3990a 0x151c16a816d026a 0x2e3443188d30fa6 0x208408f841500ae) (w 0x4d60cf82e3190a 0x224c1fa88cf1011 0x238c0a9895687eb 0xfd443182d50af2)) (q (w 0x3214410811f10ae 0x544516808c82a7 0x2024423800502a3 0x32144108689065e) (w 0x237c171810b121a 0x1f4c08582e302a6 0x67c09a87b5082e 0x42c1718948826b))))) (q (q (q (q (w 0x67e16586a082a7 0x54c1fac005026d 0x228220ac0570216 0xb8c20a8b8d13d6) (w 0x33c32d8314882f 0x105c40d80cf82a2 0xb8c20a8b8d0216 0x33e17180ce82a3)) (q (w 0x20344f785670d41 0x1a944488cab082f 0x2ec07580e7110e 0x1fc2404c8510216) (w 0xb8c4da84510452 0x1a8440b80f08fe3 0x2244469c41703b2 0x202401387a70fe2))) (q (q (w 0x33c40d88cf1192 0x10545c6885102a2 0x47c05d82e30216 0x234a0a8c135046e) (w 0x233c46480bd004e 0x1f4220ac39b10a2 0x2342ed83b70836 0xaac6b0836d0ee6)) (q (w 0x1441068073006e 0x105440d82530e2e 0xe6c3d3811f0f8e 0x195446e88a0882b) (w 0x1f4609b80f30902 0xa9c0798b730905 0x7141a78289145a 0x1fc618181970ee6)))) (q (q (q (w 0x4cc51c846d110d 0x304c32d892b01e6 0xee438b836d044a 0x1fc43e8804100a2) (w 0xa546ca47d19036 0x28e40c381028fe3 0x1a8c07886d10422 0x232405e802703ea)) (q (w 0xe6c20a87d1119e 0x1e9c428811f0606 0x24e46bb8716882b 0x105444881130ce2) (w 0xb1418a44158f4e 0x19c444380eb05e2 0x22f23e8c6a50226 0x35d410c81bd0e9e))) (q (q (w 0x2e9a3a7c0050622 0x1204404cd950caa 0xa343a780f317de 0x21441818197069e) (w 0x20223a7cbcf0736 0x2fbc5b18481052a 0x202407981369013 0xc0c00c80510e9e)) (q (w 0x1d3e5e7839b10a2 0x202432a80e705e1 0x1c5c49580f30902 0x22441cd8bcf0e9e) (w 0xc0c42884150fa2 0x504114864a882b 0x23f43988051047a 0x8fc398464b8e8e)))))) (q (q (q (q (q (w 0x192a11fc05100ae 0x864458464b8392 0x1c5e16286531392 0x133c34c86350cfd) (w 0x91c2a781890a7e 0x6ac151828d111e 0x43c047864b13be 0xc7416f8b27171a)) (q (w 0x8fc33586890606 0x277c14686f48e9f 0x204325832d0d86 0x354073883d011e) (w 0xbbc0f9874f1022 0x1f4617880eb10fa 0xc340468b37026d 0xa8c3de823d0556))) (q (q (w 0x8fc41e89df0d86 0x1d3c40880d501ce 0x3ac43e82ef03e6 0x5443e88b8d05e2) (w 0x2ef4325474f8d12 0x7cc3a7823f0392 0xbc4075887d05de 0x8dc38b868902a2)) (q (w 0x67624e819c8c97 0x2c9c0ce8125034d 0x7432586a50226 0x4946be8886833b) (w 0x1c5e0cd887c8c97 0x1d3e4958cf10e61 0x196c0f8820910dd 0xb8460582570cb2)))) (q (q (q (w 0x15c04641f1844a 0x7c60cb814103e2 0xe0c44585d10af5 0xa8c15382a50672) (w 0x94c3de81f1069e 0xcbc4088717107a 0x8f401a8b9883e3 0x23415182291816)) (q (w 0x5040cb8005069e 0x43c0f8873100a2 0xcbc40887170e9e 0x2b406741f19122) (w 0x7c40858847027a 0x224419788110e2e 0x1444a8d7483e3 0x144138457b964e))) (q (q (w 0x24ac2bd8847026e 0x20a45938891111e 0x7c4414457b990a 0x24943de474f990a) (w 0xce419b8383054e 0x7240d5888f069e 0x224438b883d0e9e 0x1c9a3a7cc851052)) (q (w 0x24dc39887d18ba2 0xa8c2bd810b0266 0x72419789df1022 0x1c5c3a7888b03e2) (w 0x7c664288291122 0x7c60f88aff0fb5 0x15e416a88ff111d 0x32144148891023e))))) (q (q (q (q (w 0x2fc23a7c1f10f3a 0x174405748958ba2 0x8242b78223011a 0x43c44a8731044a) (w 0xcbc40889750af6 0x1e743a7888b0e2e 0x3214414889103e2 0x2f9c05b8bec83e3)) (q (w 0x1441608840816f 0xc34542457b842a 0x198439389ab0532 0x20a40ce879d0ba2) (w 0x1f6c1d185b7190a 0x15ec0f88b8d120a 0x15ee0a887da861b 0x1a2418687310a8e))) (q (q (w 0x1c2c1d185b703e2 0x1f6a186c1f10cd6 0x162432445479192 0x30a404082c10ec2) (w 0xe243a583bf171a 0x16bc01c87530ba6 0xefe0f8866b00ba 0x1984171847d0e61)) (q (w 0xe41df8633171a 0x1742e985af12aa 0x1f82186c1f1061a 0x1e7412382430532) (w 0x128c177812503e6 0x2d7c1e4863310fa 0x18843ed87310072 0x198c16b82e305c2)))) (q (q (q (w 0x1740f88661058a 0x18cc01c822c8533 0x7c414c8b8d1392 0x1f6c16288dc8533) (w 0xc3444583bf85ae 0x1ef415b88ea8c43 0xb8c17087310c42 0x2e34040886a8c43)) (q (w 0x308c0f4471783e2 0x47c0ce8c6105de 0x7c46428829107a 0x7a6186888b10b2) (w 0x91c0f9833f0fb6 0x15c04080190e8e 0x15c16081e68e9f 0x56a44ac1f1171a))) (q (q (w 0x192448685c70996 0x4dc0e680b50952 0x42c4498dc3151e 0x1d1c02b866b0e62) (w 0x2d60f88b8d0102 0x225405a80070e9d 0x7c45c6830d0f7a 0x82c2bd40b58e2e)) (q (w 0xad45f982470e62 0x15c38b80b512da 0xa643108b8d0102 0x1f6a05ac1f10d12) (w 0x1a43f042998602 0x674398879d006e 0x8e418087db02a2 0x20a411482250476))))))) (q (q (q (q (q (q (w 0x8ee0f88689190a 0x1f6c0f4c1fd03d1 0xa4c2ea8019120a 0x132e05a830d1116) (w 0x15ee0f882e11391 0x21ec2bd84cb0e61 0x2d414985d50476 0x23f211dc1f10cd6)) (q (w 0x1343f04205840a 0x1cc43ce82ab00e6 0x20a40a8819d047e 0x1360f88689190a) (w 0x8140268a790fb5 0x21ec398404d83e2 0x8140268239041a 0xa4c2ea823b0f7a))) (q (q (w 0x1360f8866b016a 0x8dc2af8a690afd 0x222c15b800f1112 0x134019836d061a) (w 0xd943de81f1047e 0x220a05ac04d006a 0x1c61ed840300e2 0x1c1ca8853072d)) (q (w 0x7cc105854682a3 0x15c15a815100e2 0x224c43d8b8d1022 0x19ac3de80b505c6) (w 0x1c6026830d03e2 0x1d7a05ac15303e1 0x20402680b5006a 0x222a0a8c1f1171a)))) (q (q (q (w 0x54414c830d03d2 0x6401a822d00e2 0xefc02680b506ca 0x1c6038830d1116) (w 0x8f4335863d0d31 0x21ec11f80350486 0x1340f8866b00e2 0x1360f8866b0e16)) (q (w 0x1a02038cd850f11 0x14a464280b59622 0x63c418808d000a 0x4dc338801d0926) (w 0x198c028813d093e 0x15ac642811310ee 0x5460898d730226 0x32140a886f10e71))) (q (q (w 0x13433881131272 0x8544a787a482a3 0x7a647b871b0f42 0x219c36189670e19) (w 0xf5c38c8afd10e2 0x201c1b283e307c2 0x7a4542835b0e6e 0x1e6c0ce864a83d3)) (q (w 0x7a43a087d9150a 0x24e400e89f50a16 0x19844e286710de2 0x1a94188822910ee) (w 0x134089856b067a 0x11f414541e982a2 0x212424f877311c2 0x21dc330833d00ba))))) (q (q (q (q (w 0x15ac35283110452 0x7a60f4804d0226 0x221c542819d0f35 0x1bc449c87410fb2) (w 0x47c16a82290ce2 0x16941cc89d5093e 0x54419e86a50af2 0x16ec2af83110432)) (q (w 0x198c0f481130ad6 0x36220cec04d10ee 0x1abc6ba86b900ae 0x306450d81f90a5a) (w 0xb5433886f1082a 0x27d4285835f023e 0x6741b985d91846 0xe644ea849f026a))) (q (q (w 0x168c43b86630b4a 0x8640a886a50af2 0x15ac2dd855f0622 0x7c60f4804d0226) (w 0x7c439b8a850f11 0x27d4285819d11ee 0x157c2dd85a50732 0xcf40a8893903d2)) (q (w 0x86443b86710de2 0x44c2b583110452 0x7346ba4151809a 0x1274246813b0852) (w 0x44c43b866302a2 0x4fa026c04d0ce2 0x1f92089c057039a 0x18ca09fc7d90336)))) (q (q (q (w 0x174254415186da 0x51a0cec13b026e 0x2a140468737089a 0x19ba038c78900e2) (w 0x6a430d861902f6 0x144c46a8d7507da 0x15ac3e787e5000a 0x169a002c04d1152)) (q (w 0xe6c0c7869f0c2e 0x51e33585bf009a 0xde1c78215006d 0x29c01b89ef0fbd) (w 0x16fc00281471aea 0x4dc09e84a50fa6 0x15ac188821900a2 0xfd2002c1ab009a))) (q (q (w 0x33c6a2403780ae 0xc5433587e5006e 0x24ac002873705c6 0x134239819c800b) (w 0x1f7c2dd8aa8814f 0x14409e84a908fa 0xb8c34f87370c2e 0x4fc3358b8d0cc2)) (q (w 0x24ac23980a7031e 0x1342b583110432 0x1a7a09fcd75000a 0x157c2d1861702ae) (w 0x12a45f387df0b76 0xc5417187370fb2 0xdc09e80b30cd6 0x1409f8057014e)))))) (q (q (q (q (q (w 0x11cc18882191256 0x29a002c04d0ad6 0x143c480710ee6 0x1649583110452) (w 0xb543f2866b0d8d 0x1f6400280f3023e 0x29242db4037809a 0x1c623983a30fa6)) (q (w 0x85405b88db0485 0x16bc4aa80390e6e 0x11cc038805d0ba6 0x43c08580f3009a) (w 0xde00287d9006e 0x120c30b850b0df1 0x1f4c435839b16c6 0x1408780f308e6))) (q (q (w 0x1c62ea804d0b72 0xf2c39b82250161 0x29e02b84a5132e 0x27bc10c82c10489) (w 0x11cc01c80a70fa6 0x13401b80050216 0x21ac053c0570fbe 0x134002810f08e6)) (q (w 0x147c37c40b180e2 0x1445bd82a108de 0x8a438586630e6e 0x1c4058808d171a) (w 0x42c02684730cd6 0xde01b8005021e 0x1c611487470489 0x1f4c39b8dc10ae1)))) (q (q (q (w 0x1c402e80510746 0x2502038c04d08e6 0x1f2c16f85c31b82 0x42c03880b1865e) (w 0xdc3f28005021e 0x2c43f24071809a 0x166201bc04d006e 0x23402b8037014e)) (q (w 0xde002810f00e2 0x1d1c46587270e6d 0x8240578b8c80e3 0x174403840a785c2) (w 0x14085810f006e 0x1cdc46380a6800b 0x1f94335857910f6 0x8940a98736806f))) (q (q (w 0x58201bc7e5006e 0x29e00281130392 0x2be02e84a3105d 0x7140de84e302b5) (w 0x243409d846b019e 0xb8c0b081c9089a 0x1446388cb0e6e 0xde01b80a70af2)) (q (w 0x42c08788c700e1 0x4da01bc579006e 0x231c038810f037a 0x1440038579000a) (w 0x17a45d04037806e 0x29e1f98af300e3 0x2c6002879f0fc5 0x1a6434d84110a91))))) (q (q (q (q (w 0xb543f2866b000a 0x2ce01b811f0162 0x1f4c1cd8a21026d 0xe405c84050c66) (w 0x11cc4358747086a 0x1f9402687d90876 0xdc08f80b105aa 0x2cc0e680570102)) (q (w 0x2f44044005800a 0x1d0407988cf0032 0x304c1708311101e 0x20e4443866b171a) (w 0x1f0a01bc04d0606 0x2e3433083110c5a 0x8b4147804d08e6 0x11b451c80368163))) (q (q (w 0x4d407981330736 0x198c3a58311046e 0x19ac5c680b110f6 0x14402e804d0d12) (w 0xdb4488403780ae 0x7242ba84710167 0x33e1d181728173 0x44e20684e509f9)) (q (w 0x4ce30785ff0025 0x4fe19489df0f19 0x33f20a3c2b71111 0x55e25283871706) (w 0x2ba016c4330059 0xb410b40af8baa 0x17543a38761011a 0xf3424b8038805b)))) (q (q (q (w 0x58641f8b2682b7 0x1ea20b9c57508d5 0x5fc0da417b95fe 0x19d45808c59013e) (w 0x12940b6418f8a1e 0x1fe119807e82db 0x1a020cec42f09e9 0x105a0dac683106e)) (q (w 0xb0400741bd89ee 0x1f12007c5bb0162 0x3b40de40b1836a 0x16dc17788cf15fa) (w 0xb243d887b50746 0x134239817b0f5a 0x1f0405887bb0a96 0x8a405b87e083d3))) (q (q (w 0x7cc54782430e1a 0x128c09288c90f0e 0x16bc4aa80390ea6 0x1f040f4805d0ba6) (w 0x66c3e3866b0f5a 0x13423987af02f6 0x2de05887bb0a96 0x19e42c28377155d)) (q (w 0x157c35786570cf6 0x7cc0fc862915fa 0x1ec402e800f05de 0x5ec164843b14a6) (w 0x16a2007c54b009a 0x1ed41d185c1102e 0x13423980b7001e 0x1eec0cd854b0f8e)))))))) (q (q (q (q (q (q (q (w 0x3e3d787ad0162 0x2f43f840b79166 0x157c4f7839b07fa 0xbbc01381f9016e) (w 0x13418187b105e2 0x1fc41fe402782f6 0x306445980b793de 0x9c32982cb059a)) (q (w 0x170400783030f62 0xb2013c17b009a 0xbac5c68c290102 0x15e400782df02f6) (w 0xe401387b500ba 0x265a016c04d08e6 0xe4112870d0baa 0x174429804d08e6))) (q (q (w 0xf240f989e883d3 0xac6cf41f18486 0x2f345c482cb059a 0x17540f8402b85de) (w 0x1f1c16a84a503d2 0x5ec2dd8039005a 0x134239811f0f5e 0x9c3da805d0af2)) (q (w 0x88a013c00f1166 0x42c046870d0412 0x26ac4688311021e 0x1f040078c130cb2) (w 0x9c3e085d1004e 0x9c2e887c0805b 0x211c4d1870c83d3 0x8160cd87ba83e3)))) (q (q (q (w 0x21cc406855d03e2 0x1f04459804d1b82 0x89410c800f004e 0x1ebc0f4802d0452) (w 0x1ed4399820483e3 0x9c3e087af03e2 0x1c34160872683e3 0x7c43e38893171a)) (q (w 0x1f04016822503d2 0x9e00782df004e 0x1d1c38682151811 0x5840c880cd0e9a) (w 0x30a459381eb064e 0x210c2e882df1392 0x3c16f87c70cd6 0xb6013854b0f76))) (q (q (w 0x8245a1844b0eed 0x3c2e8802d0ade 0x1f1c013854b0f76 0x36541658ba6801f) (w 0x1c0c3c3402d94da 0x3332066c7b10ec6 0x196c2258c311086 0x3343e241618ba2)) (q (w 0x9c3b3854b001e 0x872007c7af02f6 0x3362d085a5052a 0xd3c0d181b10a45) (w 0x26407b4191851a 0xd3c165820115da 0xbdc093812d0992 0x3740d18bcf05e2))))) (q (q (q (q (w 0x64447f87b10f0e 0x1ebc3b3800f0f82 0x9c2a587bb0606 0x3e642817b0f8a) (w 0x9e25180590281 0x4e202cc1cf06b1 0x8d20bdc42f0946 0x142c63c419185a6)) (q (w 0xec006858e83d3 0x15bc172866483d7 0x207c64382fe83e3 0xf0434f420588de) (w 0x85e63a87a88417 0x1a0a059c0b308d9 0xca43d5422385da 0x18416a4225801e))) (q (q (w 0xa4010812c846b 0x6d43dd402186f6 0x89410b87ac8473 0x8965868680842f) (w 0x4943c38c490dbd 0x8ee34082170472 0x8ec1118a5f0f0d 0x85c11c800f0f56)) (q (w 0x2e4435d88be842f 0x1772111c7930d46 0x6043ae42398bbe 0x112424a846a8477) (w 0x85e10b87c4847b 0x13ca11fc3e50dbd 0x1d9a121c5750efa 0x297c5ac8787176e)))) (q (q (q (w 0x1ea405887bb1232 0x1ebc00787ab0036 0x1124257400f842e 0x85e23784710163) (w 0x7f41ee827b0ff1 0x1a0c27685010eae 0x14043ab8c111102 0x209c514868309da)) (q (w 0x1546088cb084f7 0x23fc13d40559626 0xa3c21380ce84f7 0x104a067c3a5045e) (w 0x10bc1c9422f9a0e 0x6e60dc889a8517 0x3a214cc2c30d39 0x17cc2e083731636))) (q (q (w 0x14442f442a18bea 0x2b0430f87d50e5a 0x157c56285a1052a 0x130405f84d4856b) (w 0x7fc136816902d6 0x170415a83ab0b06 0x9b62fa85f30abe 0xa540c486910fa9)) (q (w 0x9b41af8275158a 0x17cc0d585430a7e 0x20e2136c5c11806 0x9b458d879111de) (w 0x21344a6884d0be2 0x9a41a7426d8be2 0x157c2e0857f0b06 0xa5e14b89e284eb)))))) (q (q (q (q (q (w 0x1e0c3bc88ff0ec9 0x68414b8558856b 0x13418b42c38366 0x1f6c194897285a7) (w 0x2062170cd130fee 0x1f8c3ff88e90652 0x4fa170ca2905c2 0xb843c4878b18ea)) (q (w 0x117209fc2d3056a 0xe6c51342b589a2 0x1a8c22282b5027e 0x6ac0d882c30bd2) (w 0x17cc2fa826d04ea 0x7f40ff81f704d2 0x17042c1857f03e6 0x300c37b426d8abe))) (q (q (w 0x1cb438f861f09c2 0x1ab213ac5e90bda 0xad6199834f0366 0x110c11c80c70901) (w 0x9cc0fb82b51b2a 0x9d42f985e11556 0xdd41b8837306ba 0x168414a8a2704da)) (q (w 0x17044f7855f0736 0x12040c38c7884e7 0x1b9c221807d056b 0x168414a80cd1b2a) (w 0x110c11c407d8736 0x25c2ac86a3166a 0xa54513807d0666 0xc2a161c39b0b42)))) (q (q (q (w 0x16145c7871f08c2 0x76455585f30bda 0xd7413982a70586 0x9b41ba837106e6) (w 0xe6c2d08295144e 0x9ce2e089ef0abe 0x3341d581890a81 0xb860d082d38666)) (q (w 0x6cc20f8bb10145 0x14742ac8091054e 0x246370872105c2 0x1ca428e834d0a7d) (w 0x28e60186190ab6 0x28c0d081890a7d 0x1b3c2708c030046 0x2aac0fb80910d7a))) (q (q (w 0x9d42f0861904e6 0x9b41ae837306e2 0x9d42f985c10abe 0x9b41ae837106e6) (w 0x6840d985588047 0x28e25a85408123 0x187a13acc03083e 0x2b12170c72f0cee)) (q (w 0x12dc1d5865703be 0xb4c29f85410972 0xb4e2e0855f0a22 0x195c56281df0199) (w 0x14fc2a084b70756 0x1f54348868d066a 0x157c17086e305a6 0x3362e0827507a6))))) (q (q (q (q (w 0x12dc36d427584da 0x78c0ee8657158a 0x7762af824f04de 0x7740f981fd027d) (w 0x143c33a834d065e 0x2443ea86ad0dd6 0x9d40d081b30362 0xdd41b9802307a6)) (q (w 0x8e136837104e6 0x77625f84b90a75 0x78e0ef8b350439 0x93e25e84b70a75) (w 0x14ec0d084611945 0x17a433984e10a86 0x4fa0eec6cf03ba 0x2aac13281f3160e))) (q (q (w 0x17a42f985e309ae 0xdd40f18657049e 0x16841d581dd0b46 0xdcc1b882730046) (w 0x17042af826d06ba 0x7cc652813e84df 0x318409fcaab04ca 0x30c06485f30bc6)) (q (w 0x157c12784470bd2 0x17cc09f85e28193 0x28c2a1413f8abe 0x6840d985528147) (w 0x31c09f85850146 0x195c0ef86a3059a 0x1b9c37186e90192 0xdcc1ae81dd04de)))) (q (q (q (w 0x168c139837506e2 0x8c2d083ad0756 0x31e2e0826d0abe 0xd3c19982a70ab1) (w 0x7dc10e80c98122 0x1c7c2f685f31556 0x2442a180a309c2 0x168c1d580c70dc2)) (q (w 0x157c2e080230b42 0x9b41b8837306ba 0x8c2af82968047 0xeac2d040238b82) (w 0x4fe4ef8022818f 0x9d42a086910a39 0x2b144f785a30756 0x1ca401181ab04da))) (q (q (w 0x4fc15382a50ab6 0x58a0eec55f0b82 0x168411c80c30196 0xcd428e85410756) (w 0x99c10e86a70586 0x19bc2f98aab03ee 0x78c2ad872906e2 0x156401181ab03ba)) (q (w 0xa9415385530dc6 0x9b41ae8375027e 0x31a065c55f0b82 0x17042af80a3019a) (w 0x30c11c85e8818f 0x36540b186e10182 0x3060fb8267043a 0x17cc2f4872d10bd))))))) (q (q (q (q (q (q (w 0x2b142d080c11556 0x6240c185410756 0x31c06583390666 0xdd41b8835d0abe) (w 0x8c0d585c104da 0xd42011c13f054a 0x17d42f440c18b82 0xa941a740c38be6)) (q (w 0x32e0fe87f2818f 0x33618c833504ed 0x30d419389950c89 0x10ac1a2886700ca) (w 0x13c408b846b071a 0x19c416f88ed11f6 0x125413181730ffe 0x8f2032c01d0892))) (q (q (w 0x19603288190aea 0x20e451280cb0fb1 0xea433b832f00ca 0x32e2af80c10046) (w 0x221c3f289eb00c9 0xea406680cb03b6 0x19615382a30046 0x192065c49511d9)) (q (w 0x223a032c0231016 0xd3c032887d0f3e 0x1a2c1a740658046 0x66c40b406580ca) (w 0xb4514413f88aa 0x27bc2bc82d510da 0x27dc3fa41639072 0x28943ec893503fa)))) (q (q (q (w 0x185c0608163110e 0xe6c2e0855f0b42 0xb3416580b682c7 0x1f8c0fe89f705de) (w 0x1f2205bc55f109a 0xe6c2d08617126a 0x724507869882e7 0xdb40b9891b0ed2)) (q (w 0x19fc2f884d70afe 0x30401180b70aea 0xe6c2af85a10c2e 0x1942e0813f02c6) (w 0x2da066c0cd018e 0x7dc55585f106fa 0x3341a782a700fa 0x3044f780230f9e))) (q (q (w 0x170409f81630abe 0x108a032c0c700ca 0x1b742fa86ab056a 0x17042d0857f076e) (w 0x7dc011839b0abe 0x17042af85a1052a 0x17044c489ef0736 0x1f652c89110736)) (q (w 0x21205bc0dd18c1 0x306515825d053a 0x3a063c5fb1a9d 0x2cbc10840cd8572) (w 0x27c2ac41638736 0x17043e9409f98b2 0x21cc09c41738fbe 0x77e28a8db483bb))))) (q (q (q (q (w 0x78e43382ed0f31 0x78e0f183550441 0x3a0c9c1e70325 0x4c1b341e7841e) (w 0x16c2107c0150016 0x8462478b1307de 0x260a110c4e703c5 0x13ec33f424f8ba2)) (q (w 0x99600287c884bb 0x19920eec42f03b9 0x3004324426d8e86 0x2bd4007426f8546) (w 0x17ec304854c84e7 0x1a0462589d284eb 0xcd43b582df0d06 0xa764a387831542))) (q (q (w 0x1c2215ac2330a31 0x27b43bf42b98812 0x2a2c3bd8b130736 0x185c63b8d110a52) (w 0x19ac58b8a7b126a 0xe6c4f642c38916 0xb4e2728682859b 0x1a042fd86091a22)) (q (w 0x1e0a185c78305c3 0x7f401542c38586 0x312186c5bb0046 0x3442062c42f0466) (w 0x1a64615825d0c46 0x354361800f0c16 0xb843b882f101ce 0x1da4164829d0f0a)))) (q (q (q (w 0x2914007425d95fe 0x13fc4648ac31626 0x2bfc3b4825d0eca 0xc5e492800e84bb) (w 0xbc406c80ed0d86 0xb843b8825d0ef2 0x3b657f87690592 0x17540e581f300b5)) (q (w 0x2cac0ca87470762 0x157c3ba85a30432 0x1a6c33382c30b76 0xa743c286990c2e) (w 0x1d94092877880b7 0x1dfc58986ef13a6 0xb8434c862300b6 0x3b43b68aff0ed2))) (q (q (w 0x1dba02dc29d0f0a 0x245202dc05b190a 0xa743b740ed86da 0x97647c89e08397) (w 0x219a161c55b0e29 0x326c2a0433d871a 0x1394206819c869b 0xd6e301837c86a3)) (q (w 0x5121c3c8d7001d 0x1fa20a2c00f068a 0xd942364393809a 0x1fc4cb872a872b) (w 0x14941d0805d0466 0x9f4007407f859e 0x946128800e84fb 0x88a1cbc2d71851)))))) (q (q (q (q (q (w 0x19842e24223899e 0xade15b800e8733 0x3a106c20d001d 0x182c00743ab8c22) (w 0xec6306800e875b 0x3a1dbc5fd001d 0x9fc0074287850e 0xa0e141800e84ff)) (q (w 0x97a140c281001d 0x1cc007425f84c6 0xefe131861480e7 0x1e212ac255001d) (w 0x1ac007407984c6 0x1b6036800e80d7 0x3a1e0c957001d 0x176c00743c992fa))) (q (q (w 0xf4e1318a2a8797 0x3a129c253001d 0x286400743d79682 0xfbe548800e87bb) (w 0x3a1f9cb77001d 0x14ac00742f985f2 0x5f60be800e87eb 0x3a201c5b3001d)) (q (w 0x1b5c00744058832 0x1056376800e8827 0x3a20cc491001d 0x98400744238bee) (w 0x109e4a2800e84c3 0x3a13cc279001d 0x1e0400743af875e 0x111613189768853)))) (q (q (q (w 0x3a223c967001d 0x167400744619512 0x123e60e800e8907 0x3a248ca7d001d) (w 0x1dc007415d82ba 0xc6018800e80ef 0x3a249c57d001d 0x180400744b590d2)) (q (w 0x51e0a3800e896f 0x302155c2ab001d 0x23ac00740c184c6 0x3e127800e84c7) (w 0x58a03bcc4f00ed 0x56439e424f8abe 0x12e6009800b02b3 0x1fa43fa80610ed5))) (q (q (w 0x10fc06b845e897b 0x13062728ab8887f 0x12e2265c60f081d 0x64c12244b9802a) (w 0x1dd403088568327 0x234208869a89a3 0x135e3ad878289ab 0x30ba216c42d0a05)) (q (w 0x181422944f7961a 0x1c3c4cd87ed0072 0x173c1c28a410476 0x11c2229c181085e) (w 0xe9c31f45038d96 0x140e0c0842f0a06 0x144606e88a308e1 0x7f41d883b70fd9))))) (q (q (q (q (w 0x604281851105ee 0x213a1d8c453113e 0x228c2354503851e 0x200446280dd0a6a) (w 0x6041d8837f0a06 0xedc15b840a8763 0xdb41bf891103fa 0x60421780390786)) (q (w 0xdfe1d88453113e 0x30ac1d685f10495 0x6041bf84e3114a 0x1692125c453113e) (w 0xadc380839d10f2 0x7e410081fd0d46 0x157c536802b03e6 0x92c23985310b76))) (q (q (w 0xea4229889f0baa 0x1bd2125c45510a2 0xa3409684c9008a 0x22942f8837c86ff) (w 0xe762e081fd1712 0x218c1ce83171149 0x6341c3439d8496 0x2194128827e8763)) (q (w 0xbdc40d81f3070e 0xec43d380dd119e 0xe7444f8b0d019a 0x5640398282819b) (w 0xfcc0dc8b3f04a2 0x105a13fc34507de 0xca40f984ab005a 0xa345368b0d1192)))) (q (q (q (w 0xa0c13f881a8507 0x1e9c1a2823d1122 0xa8c021837f01ba 0x2c340668833069e) (w 0x92c4318851023e 0x15ca066c39d113e 0xd1411e88910ca2 0x37416f87a702c2)) (q (w 0x6142648801005a 0x1ac213fc8510666 0xa0e428854f09be 0xa0c13f86031149) (w 0xa9c152881b0086 0x218c428834f0de6 0x3341ce889f0496 0x4b402088408087))) (q (q (w 0x227c15f82f703e6 0x3360218833073a 0x33406e859b0f4d 0x20ca021c0431066) (w 0x10c4438061037e 0x206c15688008087 0x1e9c06e8c0f118a 0x1bf441940cd9156)) (q (w 0x22ac3d380dd019a 0x9dc452804310a2 0x68c09488328087 0x229402188ab0f4e) (w 0x3360fe83168087 0x29a094c4a30339 0x61c2b3856518f6 0x8dc63c81631472))))))))) (q (q (q (q (q (q (q (q (w 0x19ac3c887951ab6 0x1e2c026843b0f4e 0x32143c780610eca 0x9e013808c814f) (w 0x11cc01c80af014d 0x1e2c0308765009a 0x32143c784550336 0x159c63d82f0814f)) (q (w 0x58c51c85150ca6 0x1e4421d8d5b18f2 0x1e9c3c5866b00c2 0x32143c784550336) (w 0x1343ca85bf014e 0x32143c780610eca 0x77c2ac41638f16 0x2320cec34f051a))) (q (q (w 0xdb409b810f0c66 0xa244c5853913b2 0x65c0d080910206 0x10ec02e86d1033a) (w 0x58c02684730072 0x1d943c58afd014e 0x29e642878f00c2 0x1e8438d83ab0fad)) (q (w 0x7cc0fa81f902a6 0x54e0eb82cb05de 0x29c03d81030d8d 0x54c35486a30daa) (w 0x2bf44388163009a 0x1e9403087650f22 0x66c3d3878b0cd6 0x29e642878f08aa)))) (q (q (q (w 0x2e34047832b0ab1 0x2ba20a9c32d05ae 0x2ec061837901de 0x1e840a18aab1222) (w 0x1e440f98213040e 0x32143c7878900c2 0x23f433640ef8d92 0x308456e80ef0202)) (q (w 0x31d43c682d702a6 0x29c3c480610eca 0x1e3c22a819b0f4e 0x23f2077c78b190a) (w 0x15c52b866d040e 0x30841cb8b8d10e6 0x1e3c030876505ae 0x1e24077878b190a))) (q (q (w 0x11540cd87a7014e 0x1e92053cc850f1e 0x4a43ca40ef8d02 0x1e642de84e5081a) (w 0x1d942fd86091616 0x66c3d387a500c2 0x17c4642878f08aa 0x119c18b40ef81de)) (q (w 0x25cc3c48afd13ee 0xccc3c883290662 0x1e3c3d280a701de 0x130c5d740a7990a) (w 0x1c24341868118ee 0x29c22a819b0f4e 0x29c642878e814f 0x3be33c87b2814f))))) (q (q (q (q (w 0x1b32053c0a70f49 0x2c3425541298892 0x54e33486648287 0x14fc1f5850d0c25) (w 0x17ec66e41638a86 0x1e6c0cec6810d06 0x634053c7a5014e 0x1a0c6088cd8831b)) (q (w 0x8de021878483bf 0x50409d80570f85 0xd14053405790e6 0x92e65a86828277) (w 0x2e402b828f1815 0x2e640088a50392 0x2e444380eb0495 0x76c3f288a503fa))) (q (q (w 0x92e45580a68173 0x318213bc88701d6 0x10c40d87850172 0x2e60ed87e513d6) (w 0x3ac0538cb507e5 0x9a075c1db0fca 0x9e251805d1786 0x21cc075891f10c6)) (q (w 0x20cc0308785009a 0x229440083c9055a 0x72423540eb8172 0x1a1411f87ed0896) (w 0x221c45285750926 0x24a2075c0b901d6 0x8a4155865b16fe 0x7241a1805708d6)))) (q (q (q (w 0x23240f982770aea 0x1e14075881b119e 0x229440080b90086 0x10e0ed87e5113e) (w 0x29c2678a43110d 0x1f944558b1306b6 0x13402188a503b6 0x92a021c2371002)) (q (w 0x10c0ed87e5024a 0xc5a05cc1df110e 0x20cc44f88630046 0x2e605c8043190a) (w 0x29c4ef82a30c4d 0x20cc02188011156 0x74a05ccc850172 0xe0c04a8bbd011e))) (q (q (w 0x277c146805d065a 0xc2075c4a5014e 0x206c16f85c3061a 0x29c092888701d6) (w 0x20cc02188511156 0x1f9405c8801190a 0x304445340eb83b6 0x221c09280a70d06)) (q (w 0x1f94075889f0e66 0x2e4021880103b6 0xc2021c8a5046e 0x76c3f282c711ba) (w 0x29a018c8a50086 0x76c3f288ab14be 0xc444388a50086 0xc4460889e8063)))))) (q (q (q (q (q (w 0x11345a34031914a 0x1ac2021c3850f7e 0x1441b340b98436 0x76e0e280a681d7) (w 0x10c20efc8990061 0x92e26c82378542 0x1dca03bc42300ed 0x4bc44742778c4a)) (q (w 0x1f2464087fa84ff 0xf941db8a7704fe 0x741ef85fb0be2 0xb7c331865d16be) (w 0x198413b85ef05b2 0x1a24290877304b2 0x7161f281b7038a 0x17ec53b82d51061))) (q (q (w 0xf940e1811f038a 0x96433082770bde 0x83421341c58ee6 0x714598803084b3) (w 0x9620e2c7730cba 0xa4c042427f80e6 0x71432e86610456 0x1a0a0e2c77304ee)) (q (w 0x1f420e2c1c51a36 0x1ffa0dbc1b70e8e 0x8ae3f181fd13ee 0x6dc44e82df05b2) (w 0x6de3b9827f038a 0x50409b84851725 0x9de53a8680838b 0xb9c16f80510389)))) (q (q (q (w 0x9342c841c5836e 0x2dac41e427f8cc2 0x197434d428386be 0xa240f080308513) (w 0xc20e2c2df038a 0x9dc00542898d36 0x6dc0e282bb1a56 0xc460882d484ef)) (q (w 0x34ac005811f04ee 0x9de0db81c50576 0x13fc2da803302f1 0x7160db81c504ee) (w 0xd02110c15f0441 0x2d213bc1b7038a 0x71413b81b70576 0x2afa05ac1b706a6))) (q (q (w 0xf8439f86810632 0x1cdc16f873b07c6 0xb6417382e5016a 0x2d418b873e836f) (w 0x2d60db82e705ca 0x6de272835519a1 0x1f20e2c1a7104d 0x132c260427786e6)) (q (w 0x2ae2150cc431626 0x1a0c15dc4e506aa 0x2084056816485cb 0x13340c583fd011a) (w 0x16ec55c85f10c6a 0x13f450e867f0abe 0xa8415d882d1052 0x196c38480391886))))) (q (q (q (q (w 0x1a0a056c62b0c2e 0x1e418b416589de 0x2c25c82c1148e 0x13f408982ed06aa) (w 0x1a740568c4302ca 0x342a03cc80b0d36 0x2aec1fe89fb0abe 0x12e42518a5f0c72)) (q (w 0x15d40db875715aa 0x13f4089835503c6 0x12e2089c7091886 0x21cc0c58a1d099a) (w 0x1e4046811309de 0x19ac30b862b015a 0x1a6c34e8ab70cb6 0x342a03ccc431016))) (q (q (w 0x121c34140ad84ee 0x754343407980f2 0x2b4318411380f2 0x128c0e48acf0eaa) (w 0x334425c836b06ce 0x2c4400a800b0026 0x2c4c0898609075a 0x1e4204840d03aa)) (q (w 0xd9c31840799886 0x54005801306d6 0x18246218709081a 0x310c1698d0a8227) (w 0x2aac0b2c6090c06 0x2ba0eac1130be2 0x2c00984b906ce 0x310c1a88277802a)))) (q (q (q (w 0x28a42de86388543 0x1d0215dc40d086e 0x4c56780170b7a 0xa8415d80150016) (w 0x1e462181d503fa 0x5941d686090be2 0x5e62182e50226 0x44e00b84e50cfd)) (q (w 0x342a0b2c0170cfd 0x16fc127863b0b16 0x7744398acf0272 0x1a5c244862b036e) (w 0xda455c84b900f2 0x4c1b3836b06ca 0xdf43ab800b002a 0x1c246218113002e))) (q (q (w 0x27ec05641d582ca 0x54005801306d6 0x78c52f8abb062e 0x9dc56740ad8eae) (w 0x19a456a81b7015a 0x1c240b281d50cd6 0x44c00b837d1572 0x1a5430340ad9886)) (q (w 0x2b421580170822 0x334421d81e8836f 0x2b3c1be87570812 0x5c0db8bd7078a) (w 0xd9c05684110856 0x4c00a800b06ca 0x44c03c8ab90972 0x5c33f848b1886))))))) (q (q (q (q (q (q (w 0x5c1aa8164802f 0xc0455d4017837e 0x17c44c981f303fa 0x1e63048abf075a) (w 0x21940e8805f0ac5 0xa4c15f8359018a 0x2c1588079015b 0x37c4e640798c12)) (q (w 0x78c2ba888d1a16 0x2b3c34388c1099e 0x16417082bf0816 0x1e420782bf00f2) (w 0x15842f9858080b3 0x31615f840a80f3 0x17ec1ed856d1159 0x16662180588227))) (q (q (w 0x21741dd8113159d 0x16ec0f280c50c92 0xafc02c85b90b7e 0x5962e08ace8227) (w 0x19242d883bb1a16 0xafc02c85b9018a 0x2b20dbc1130ff2 0xd9c2e08707015e)) (q (w 0x2afc00a800b0026 0x44c3fc81b70c12 0x59455f40ad80b2 0x1fe412186870c12) (w 0x2b42ba80590b72 0x794062885c8227 0x2c4c08985bf0b76 0x16602c80ad0aea)))) (q (q (q (w 0x310c2a687b71439 0x5e00b803100b2 0x5a02cc2cf0745 0x1943ef401785a6) (w 0x135c41840658fa6 0x37409d823c815b 0xe344d340c585e2 0x59627580a68227)) (q (w 0x29a0dbc01710c1 0x13b405341d18442 0x223c09787fe83ab 0x56e0ad83c683c7) (w 0x4e624d84f10271 0x29a0f4c2c30841 0x138c235422182f2 0x18fa121c44b0392))) (q (q (w 0x9ec053422f845e 0x1fa127c0dd01ca 0xf2c202407f894a 0x9ee204803084ef) (w 0x129c1288a730d35 0x2cfc0ac84610372 0x5161a283ef028a 0xa340dcc0990de9)) (q (w 0xa861a7812d0992 0x1504095841b14b9 0xe841fb850b01e6 0x125c22482330a4e) (w 0xf6432f81128467 0x173c520899b041e 0x8ec0c08385085e 0x83e2df83bc8227))))) (q (q (q (q (w 0x8ee1a5831d0389 0x204c330829b064d 0x1d0c193429b929e 0xa6c104821507a6) (w 0xffc28283e5098e 0x1d8c58986490c82 0x89400b86030ba2 0x221411d880f0d12)) (q (w 0x225c3ec42258546 0x8ee05388390e06 0x8ec16a822513bd 0x19c20a4225814e) (w 0x28943ec805505aa 0x5c4428839044a 0xc5c4424055910a 0xadc1498262844b))) (q (q (w 0xa6e335870a8477 0x28a2128c2510641 0xc215dc797061a 0xaec02a82c38916) (w 0x1f8215dc881044a 0xae41d142d38556 0x2c4c44242b988ea 0x154018866b1516)) (q (w 0xc2172c7570576 0x2c4a176c05514f6 0xb944428605146a 0xb9617682bb0ba2) (w 0x2e343bc88c10eb5 0x15401882e50582 0xd2c0e282df0576 0x7165f4861c80ab)))) (q (q (q (w 0x8920d7c1af0501 0x27dc06a80e7038a 0x29c4ef8333118a 0x1e5c02a87f50fb2) (w 0x1d8c44240559072 0x233415d405580aa 0x1560d3805505b2 0xf2c0a7842d0095)) (q (w 0x1cc6b08171011a 0x8fc13b404b8ee6 0x9443b9814d1a36 0x1da405a80731ac2) (w 0x54a0a6c05500c2 0x276422e87db0872 0xc841e9829882a7 0x53405a8c4f0012))) (q (q (w 0x15403087691ac2 0x230411a40098fc6 0x1f8c02a80090062 0xc840a4885a8013) (w 0x1d40348abb0646 0x1da405a8c4f0012 0x3192004c05500c2 0x2a43f183e5018e)) (q (w 0xb54018808d0156 0x2aea034c05500c2 0x1da405a8069189e 0x234037805500c2) (w 0x96c0458b1280d3 0x12a40a0406f8fc6 0x133c4ec836d146e 0x4cc382856d0fb6)))))) (q (q (q (q (q (w 0x1cdc12f8c4f00a6 0x1dcc00480b500de 0x1f8c02a80610ed2 0x53c0b78ad880a7) (w 0x2940348053064a 0x2d43f1808d00da 0x14e02a80610ed2 0xc8459f82570e6d)) (q (w 0x1843b480b500d3 0x2594029406d80aa 0x1843b480b500da 0x232029c00900aa) (w 0x5d46a7406d92ca 0x2459f873704b6 0x1dcc02980b50642 0x1543f180610ed2))) (q (q (w 0x14c33f87e280a7 0x2cfc39b825b0116 0x1da405a80090642 0x1a43f1805500c2) (w 0x1540308769016a 0x2c3c34040098012 0xa1a029c7e30af2 0x2041e5806b041a)) (q (w 0x1ae18b87e280d3 0x108432e837702a5 0x155c388869b156e 0x8dc15382a50312) (w 0x1f7c018806b13be 0x150c285805305aa 0x29c26c81ab11ee 0x1543e780610012)))) (q (q (q (w 0x1da419482648013 0x15400487cb00c2 0x14e42286c28013 0x2c4c2678b1b0d85) (w 0xb2418b88dd00a6 0x1202029c87115fa 0x8c40a3843b104a 0x1e0c181804d18f6)) (q (w 0x1840fc8119109a 0x1c9c39f406b83e6 0x75c19487ff151e 0x1ac44e86a10ba2) (w 0x2134361806b856e 0x29c03080530f06 0x2bf419688c9024a 0x66c01888cf10e2))) (q (q (w 0x2b5c223405380aa 0x984169406f84e6 0x1984037871900a2 0x1be547804d02ba) (w 0xb2c17781f5062d 0x206326803080eb 0x119c06483d10cf9 0x20434480d9062e)) (q (w 0x62432b84bf118a 0x88c341408b858e 0x10f421d851d0e42 0x296040868906c2) (w 0xd8c18b8afd08cd 0x22e4fb80a50116 0x29646080cd0ff5 0x12f405a8c4f0e49))))) (q (q (q (q (w 0x2a6053834b0fce 0x2a40c483310115 0x15403a8053024a 0x1b425b806880eb) (w 0x2cfc39d825102fa 0x1f9c25e8517016a 0x1d40044069814e 0x142c02a8081162e)) (q (w 0xc42858b1680db 0x27dc198846680eb 0x1d43ff81890117 0x213402a819b15fa) (w 0x1cc02581788153 0x2cfc128873f0ee6 0x2a4025c3ef016a 0x1843c18125014e))) (q (q (w 0x1b4029881900aa 0x12c05340538012 0x1540308783024a 0x21c403580308097) (w 0x233c197832d15fa 0x29c02588191192 0x1843c18009024a 0x132025c84d00aa)) (q (w 0x22a035c66b0566 0x1ac3ff406d8666 0x1b0c40c80b500da 0x2e5c0cd8afd0062) (w 0x1843c1884d0096 0x1540048125014e 0xa441fc404b80a6 0x18741a781b30122)))) (q (q (q (w 0xb2c41a86a30d7e 0x262c026406b85de 0x1a8c36881030117 0xc0c092806b03ea) (w 0x184040866b00b6 0x132048cafd172e 0x16c048835f16d6 0x24603080810cd6)) (q (w 0x16c04881850115 0x15403080810cd6 0x2460d08bc68117 0x277463d81f900dd) (w 0x3cc5938683099e 0xa6c239898b0506 0xc0c09280a7009a 0x184040866b00b6))) (q (q (w 0x7cc048808b00aa 0x1be025800900a6 0xbcc4e789710aa9 0x2c9c403408b95d2) (w 0xda048ca8f150a 0x3cc04881370452 0x65c026829b1316 0x232434184cf0a7e)) (q (w 0x184335805b00de 0x2040298125014e 0xde02a80090096 0x108463680030ff5) (w 0x14fc1f68541099e 0x1ac389807b0342 0xb2c3f58c4f0d46 0xbbc4fb82a9058a)))))))) (q (q (q (q (q (q (w 0x4940538b9715fa 0xc4fb80688007 0x14c092834b1192 0xdc02a80090096) (w 0x14e18b804a8007 0x15457e806d0149 0x2c6c6b4884480d3 0xc02981fd00d2)) (q (w 0x154004804b006e 0x2bf45f482ee8007 0xf6c1ec4009972e 0x9e42488462806f) (w 0x1a6173807680a7 0x11840c582590119 0x1a439f807302ee 0x9f2037c3ef09ae))) (q (q (w 0xc7c029407784aa 0x1ee1f780690e7e 0x154030800305c1 0x24627d84928103) (w 0x19fa052c48f0972 0x29427480a9875a 0x4b426481b8814b 0x68c06e828d18c2)) (q (w 0x15408f80a48157 0x2ac1a740a580c2 0x211438140ab8346 0xb1c45d40b58156) (w 0xbc437982a7054a 0x3260d180dd069e 0x2ae0558845016a 0x2ac0d180dd0541)))) (q (q (q (w 0xc8c03d83208157 0x15440c87ff05be 0x23fc03dc0a700c2 0x18402a832f066a) (w 0x2d60558031014e 0x213443084170915 0x10bc43a84d4819b 0x2640958107019a)) (q (w 0x1ac4335834f011e 0xcac10e87ff01a6 0x1a8c36886e10652 0x34419688c903f2) (w 0x29442682f101c2 0x2062066c2c9016a 0x15408f80cd028a 0x29405580a700c2))) (q (q (w 0xbe414340cd816a 0xf5c4fb807303e6 0x294053881900f6 0x3460d8834f0546) (w 0x217c25c89ed0415 0x11dc27080ef07d2 0x28c095850b08f6 0x28404c809d069a)) (q (w 0x1c8c3978b390cd6 0xed43ff86b10e3a 0xb24464832903f2 0x18408f80d1065a) (w 0xd3c1468a6d0d12 0x213437e80e10362 0x18ac34f40d1814a 0x23c04e808d0a16))))) (q (q (q (q (w 0x7e43ff86b10cd6 0xa3419688c90652 0x1bf407081b1069e 0x10a440c408f909a) (w 0x112c275814b011e 0x18402a80cd01a2 0x2d405280ab014e 0x2272047c0a5113a)) (q (w 0x2ac05380610ec6 0x17041d98202816b 0x62435980490a82 0x2ac0358a230fba) (w 0x29b41a782a703fa 0xb2c63080e10362 0x1ae04780b511ba 0x18403587631099))) (q (q (w 0x662035c0ab014e 0xa9c152861d01ee 0x19dc03a847e819b 0x3341a781ad0242) (w 0xb2c32a83190ffe 0x5c42688dd106a 0x2d463080e100d6 0x14c44304075811e)) (q (w 0xdb42c189110b82 0x1d4447849508e2 0x18402a834503fa 0x1ac00b80ab014e) (w 0x23c05a88dd0ca6 0x1d6206803080d7 0xc2047c6a70c39 0x1a43a840ab953a)))) (q (q (q (w 0xbda034c3ef08c2 0x29c06e816b04ce 0x6c426784ff069e 0x15400b80a51626) (w 0x322052c06b00c2 0x29442680a70e06 0x4b400f819e816b 0x2d453682f705e2)) (q (w 0x15e405380dd0346 0x7e052884d00d6 0x47c03481c700dd 0x1a60308055068a) (w 0x223c0a180e10379 0x232446780c503e6 0x218403488190592 0x18402a85790226))) (q (q (w 0x294536801f109a 0xdb4107406980d6 0x1064050809910c2 0x7cc37a81430826) (w 0x18402a88c9065a 0xd3c03580a5051a 0x14a034c0690362 0x1ec1eb838f04fe)) (q (w 0x15458680691032 0x57c052806b00c2 0x56c0584053803e 0x12ba034c46f08e2) (w 0xe1466689231a2a 0x1504649841b00d2 0x1f740c488430082 0x153c2d5866b05be)))))) (q (w 0x29b42e8806d0ffe 0xc415382a51032 0x6c4033834f0de6 0x18402a806b023e) (w 0x7c0af80a5109a 0x6780a6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17780534069264881301672475809391337476),(1,116560312934465),(2,824257698123489332),(4,14647097636781151371309),(5,128657491853445),(6,15638241382),(7,135805525598252),(8,14698373267),(9,128657491853459),(10,128657491853475),(11,2072672),(13,1482796),(14,13423403111),(15,85766269476889),(16,97926090784102505085403161),(17,3800484196077745479725),(18,38386973738387539285483545),(19,7416415372031298838624),(21,3837377677078271795236),(22,19949268510717413649752068),(24,2080894),(26,108312969625746),(27,1044961022799683789),(28,14362927207),(29,15369789542),(30,17114718310),(31,9076870068534930620518),(33,1031448573777617049),(35,8412688192243150422181),(37,1135023666410299457),(38,12282175574),(41,35737685032985),(42,14227767361),(43,972878136504164448),(44,135803109433446),(45,1139545957937119256),(47,900803498022609028),(48,5704785945),(50,564561110846405909847411630112),(51,53330676457497),(53,125348688076825),(56,311992929976338370547667189790),(57,86321126219820),(58,122610244370528),(59,8670811984541837787180),(60,481942341511651364),(62,31133566489232894897692717),(63,968391031363149926),(64,1139527266038120513),(66,9076870068534930358374),(67,130855172620390),(69,17614380564842122612760806739702743060),(70,11678236816),(71,163427732038222533911252189188),(72,139102516781100),(73,837725059920863261),(74,117111478550681),(75,262472608100382516163746652205),(78,53332622581777),(79,118479416344720868509450270),(81,53332421509152),(82,139092583424025),(83,1277980),(84,16980344876),(85,135255903158367),(86,138552693751960),(87,110514207400032),(89,7969952822018790170660),(91,454892702442692633),(92,17115149220954057159662332156261302276),(94,47833453600787),(96,609136625364710828609026965549),(97,14499631789826468495405),(99,1139541012483833908),(101,9076798001594171441248),(103,1071974371340607590),(113,102816619479142),(116,17614380564840611455486289553618477085),(117,896305396557430921),(118,887262458610425876),(120,207993875130472238561800372228),(122,163424709612943488351884935172),(124,247715023881969684),(127,391858252256043027),(128,12148048019),(130,84023517550922875531362322),(132,102266796236865),(134,9076770979995400216723),(136,8191327264457341788313),(137,125908377215072),(140,138550679445563),(141,1139538264443166822),(142,8117540287061918163080),(146,53332018634781),(148,968391031363125350),(151,69825498636343),(152,6678523052597913075780),(154,900820541056540744),(156,8080642292567367745632),(157,121510329843740),(159,31435871794170939535073345),(163,110511925698604),(168,110514207334469),(170,16912916534),(171,64382716377393483383636101),(172,729666712316706881),(176,1062975420436734130),(177,17614238565688953992470456692033978372),(178,121510733455388),(179,12913288357932669026327),(182,959377233830912153),(185,1026930678283706420),(189,999909628933513312),(191,69825498677279),(192,119311307448416),(198,106113677393948),(199,314466089824223028444051767320),(200,30239120072723),(201,8560109002102114680935),(205,116556756066369),(206,16980287516),(212,436900845800628241),(215,584362711161498060632718368812),(218,16980287532),(219,13422559304),(221,106114550341785),(223,1581152),(224,1108009767241474229),(226,1338799982066192440911641782140932),(228,119311307055200),(229,105563317854232),(230,88520954880096),(231,106113677860960),(232,128657692295196),(233,7084274890716363227233),(234,139103053766684),(237,88520954478620),(238,8191327256759149731936),(239,120404979794016),(240,138550679953473),(241,1135024766056390753),(242,139104127500388),(243,15369281580),(244,2988714853098133372944),(245,125907236061286),(246,1108009767241310371),(247,125359560679527),(248,1108011416508915875),(258,586852495510515058780119933106),(264,1139539363954753638),(267,8117526769117149986913),(271,138551351492735),(272,120957017620508),(275,986380137414033510),(277,1135007173735915565),(278,12282290278),(279,8781713156154846675041),(281,64987622022541325113753625),(282,1026937271796539457),(283,30528771529025054149287965),(284,61030076661810),(285,84121565839404),(286,120960709206112),(287,139104127639596),(289,120410818682976),(292,138550612844609),(293,30528955996465791244804125),(294,11073413173),(295,76467251603519573124653077),(297,102816619454508),(302,12147949592),(305,1044931880841945132),(306,810732049928732724),(310,9076816018191502762116),(311,8707908091236946681888),(312,9334782164709875376193),(314,1139541012483932287),(317,122609975935072),(322,1031441426146336871),(324,16510599294),(325,954878033189175392),(327,16577388646),(329,1908838),(331,57181517660207),(334,83571407069208),(341,824254950083199020),(342,12953542839),(344,12953264224),(346,1071980970558169190),(347,1450028),(348,1148543812483465312),(350,572010485097168925),(353,1032294),(358,495452590638293065),(359,16577650790),(378,32439150084116),(380,15906586668),(386,110511657263200),(387,3800421132487614685207),(389,10201333784),(390,31133566534274938283925549),(391,819754096751288372),(392,12282282134),(395,2072620),(396,55529028624429),(397,29140078239749),(414,9298212976973085057120),(415,963869837133758550),(418,121510330343520),(419,17114783846),(420,129755862401169),(427,1581216),(434,108312768168068),(436,116009349562500),(445,11953868503918762827780),(448,120960709206169),(449,30527812154203187353722896),(451,12953321516),(454,121510330736736),(456,7969952822025300385970),(457,864775246866546742),(458,7969952822022749962372),(460,124806717653094),(463,138550613155986),(465,14362935495),(466,15235047526),(467,16040943718),(470,16980484140),(471,125908041465900),(474,14647169694375189192722),(479,9298226494919463764013),(480,15369044012),(485,11879563308),(489,131403116462125),(490,4021867639112643133484),(494,1581100),(495,9076798001594171441305),(497,129203489095812),(499,71335183583371458252169318),(502,53332622811168),(503,12550692908),(504,2064565),(506,15368765484),(510,495452590436966473),(512,8560284664479895593096),(513,139103589679148),(517,129755862401120),(520,140202699120736),(524,15369535532),(530,139095133954084),(533,122610379268192),(535,14027399264),(538,14026940512),(539,139102919524565),(543,50583239368723),(544,12886384704),(546,1135037413527871533),(555,3837283095438648811537),(556,3837377677628765667349),(563,1967557159286397832119031714529298),(564,122610378874976),(574,125909249630341),(577,130857722232876),(579,121510599204960),(583,16980467756),(586,119311441764448),(589,119311441666144),(590,119311441272928),(592,121510061940832),(593,119310501748832),(597,129757741351014),(598,1108014716520022118),(599,977398780306587745),(600,129207046316134),(602,1071986467646193708),(604,1053962173263577153),(605,486445941139087405),(616,954873082366459969),(619,138552693424193),(622,135252212621414),(625,121510733455456),(627,121510732996704),(633,990909029500059744),(634,999920078052524128),(635,8560320693277451386924),(636,999920078052130912),(641,15772082278),(643,9298154428527721807969),(644,9298154428528259072029),(653,12913288357932669026334),(654,12913288357382577635358),(656,1144036915529629793),(659,999917329072070758),(663,129208187396277),(665,116558433640501),(667,9076829505347931750502),(674,8375790200495499944038),(678,9335106463470297022591),(680,3800475185030400983044),(681,217706389553168),(682,1783483732595408962),(684,215507366297616),(685,224853215133712),(689,127555093987430),(692,116561655931021),(693,12282151014),(699,100617260548198),(707,972888033585070176),(714,124258102992998),(715,16912916626),(716,100615918256230),(719,106114617475174),(725,15369429094),(726,1108014715043725414),(730,120960574849203),(734,486445391383535689),(737,12282380390),(739,1067478471247413351),(740,1108016365787439206),(741,1108014716520284262),(742,3984965150914137309189),(755,1108013064971018342),(756,1769972933713297474),(757,122605680648262),(777,262470492258837264976979705860),(782,1783461189855322142),(783,1648386740300103726),(795,30240126771225),(823,32039854976030799500132368),(841,314470018906856187842930130960),(849,1769950939722170372),(851,1787965338231652356),(852,1805979736741134340),(853,3911101602428839280644),(856,163424105150033683786210869252),(859,1787968635558502404),(864,32040260867454665727688722),(865,240180317295729885812147503108),(866,14647120165776485146642),(873,1108014165824995506),(876,117112149655684),(881,3252519),(882,12148056108),(890,220701673461628944),(891,38387305887873855056781328),(893,32039854976030798694727684),(895,3252549),(901,16510279843),(908,1026909785281298532),(915,1044961019443748997),(917,70125667436400930001584260),(924,864780198695960640),(927,138549337931908),(929,120409074065540),(930,1031443076219314340),(931,1450142),(932,74357571964423071751127220),(940,14295916725),(943,110513200857246),(955,8560320698775345209508),(977,1017931727581364326),(988,99513050914917),(1022,1139539913710674121),(1026,1139536614101950566),(1033,139103590187110),(1035,38085000704554443385512009),(1041,999917875270656096),(1045,1108011416508842086),(1053,125909316288644),(1061,118761685950660),(1065,7859218299540953260168),(1066,125906229526664),(1074,106114550341728),(1075,138554170360012),(1079,8412688192243150037129),(1081,95668317397088),(1085,1107986124788408467),(1087,106115020120166),(1092,110512731095193),(1111,1108009767576969363),(1113,12550856806),(1114,9335047913917569835025),(1115,572010484828872721),(1116,12080119860),(1119,30240126828564),(1120,2072805),(1121,3837386685926860963862),(1122,3691421716),(1124,3959857188),(1125,1044961019913592985),(1127,3959857172),(1132,905320293131681831),(1144,35737349365785),(1145,572010485164728352),(1146,12215296054),(1147,436900846606229533),(1148,1482899),(1153,2023605),(1154,12282404997),(1155,8560320674032709083269),(1156,130857454665921),(1160,56631627382820),(1162,436895897662758932),(1168,124809067012292),(1169,120960977666261),(1176,9335119975917640220700),(1181,1031448573777617077),(1182,8412580045369423429668),(1190,16980475997),(1192,12550840364),(1201,9298113829601494147092),(1207,29139474128901),(1209,1482810),(1212,117112082825309),(1213,127556302176392),(1223,70126147164364328548991108),(1229,129208187396292),(1231,74357018553099709329178777),(1233,1044961022799683717),(1234,139102919499972),(1236,436889297707253777),(1240,46732801245209),(1248,1062977069368344687),(1257,9335106465120168116248),(1259,486445941273698372),(1260,50583374045252),(1261,954846687443263509),(1262,50583374045204),(1263,53330676416541),(1266,3579051173862111911956),(1270,60480052568134),(1271,463926292795432998),(1273,414377898519330841),(1275,3691421732),(1277,139103590695093),(1278,1053962173733765298),(1282,1044935730676400291),(1284,120960709206217),(1285,29140413816857),(1288,30240126844950),(1289,16980344941),(1291,50583239565341),(1297,1751936541212688388),(1298,14228562004),(1300,14227767348),(1308,47834460635158),(1310,129208187396260),(1311,15772459172),(1318,7896071205259382882324),(1319,70125851980432551267664017),(1322,135252212596911),(1325,9076798002144061104275),(1327,46732935602205),(1328,1031443076219551877),(1335,59380608049219),(1339,130307497607301),(1350,118209782366367),(1365,59380540940324),(1369,109963310071866),(1370,1135006623913361540),(1372,1053962173263904832),(1373,1053962173263806516),(1393,436896998315237401),(1396,53332421550100),(1406,5704687635),(1407,1499317),(1414,15906676780),(1415,1139541009933041716),(1416,1139541012483932224),(1417,16980418780),(1420,99517815881782),(1421,6174711875),(1422,15906676954),(1426,486447590608248900),(1428,3984965149814021595204),(1436,1783478784927080480),(1444,1876149),(1448,118760746303633),(1449,572010485164728400),(1450,16980336853),(1454,972894631594893445),(1457,4058752127208035762198),(1461,51682885673030),(1463,887268507200036962),(1475,1416248422593385538386665881712020217504440336),(1476,486445941139087396),(1489,864790645331607616),(1492,896319142197739652),(1494,130855843995824),(1501,7084364974254185283648),(1502,118757927362696),(1511,3557007379),(1519,1482915),(1543,32439150026777),(1548,3837377684774920298501),(1549,3579060193705750372372),(1552,12148162693),(1553,463926292661215268),(1557,139104060399829),(1558,1031449123533430937),(1564,1787965339506868253),(1566,1026920779122245697),(1571,12214255644),(1574,1482885),(1582,990909029164687524),(1592,414377900465627161),(1594,1532085),(1596,463922444504809545),(1599,1031445275377049801),(1602,193),(1605,15369429173),(1609,1135035763789561884),(1619,9335106465120168443968),(1632,1108009767241474231),(1638,1053968221517553861),(1646,128657693253660),(1657,79792941346134117385961476),(1676,8412688192243150422153),(1683,436896998315434013),(1698,837768495260770356),(1699,1026922978145501249),(1713,117656267792451),(1727,4686026994657910317094),(1731,3837386685926861209608),(1747,572010484829143062),(1759,824215362966577225),(1760,6752080344761731047497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa5401683330171 0x16fc42688c316c6 0x19c08988610636 0x294030805500d6) (w 0xa5c358402d80a6 0xbdc17881f50ca6 0x2134016812301f6 0x114029831b0b7e)) (q (w 0x1ac033811310c2 0xb6052806100aa 0xee2022c3450479 0x114447839b005a) (w 0x44c430801f0b7e 0x18402a806b00ce 0x16ac0f0402d814a 0x29401682b90062))) (q (q (w 0x15403580670226 0x582016c36d00c2 0x11bc2da844b163a 0x154033834500d6) (w 0x7e016801f00c2 0x20c2016cc2d0085 0x1544134043802e 0x14e0cd8054808b)) (q (w 0x170a033c23500a9 0x2c34007406985ae 0x1ae1608348801f 0x158a036c2b7075d) (w 0x1744297406f8526 0x2662e888ca80f7 0x55a052c28f0bcd 0x128c0ee404f809e)))) (q (q (q (w 0x2d61ae86128163 0x9205cc7590721 0x157c2e64025803e 0x27e0bf809e818b) (w 0xc2064c35d02c5 0x19a401840cd8cd6 0x34e1a3803081a3 0xc201ec03d0061)) (q (w 0x18ac01840dd8c46 0x3be296803081c3 0xc207bc5290061 0x104401840fb8c5e) (w 0x41e34e80308207 0xc2089c6990061 0x1a2429040318d2e 0x48e0a780a68243))) (q (q (w 0x29a099c501014d 0x70c053414389fe 0x1ce03980a6828b 0x29a0a4c4e7014d) (w 0x57c28340a782ee 0x5360af81d28297 0x53e30b82cd0079 0x2ae20a9c7471759)) (q (w 0x482099c13303aa 0x5944914121832a 0x56e24f803882af 0x2c4a0aec03d010d) (w 0x57e00b800309d2 0x2dba0b0c28f1981 0x26a42ac846f0186 0xce419b857701e6))))) (q (q (q (q (w 0x1f3c24a84990ed2 0x58c00284ae82c7 0x5c01181610aba 0x5cc23587c905be) (w 0x1f4c0af87df066a 0x57e274844b0966 0x156433780c31649 0x5160a2835882c3)) (q (w 0x5120b7c1230645 0xe9c1174145857e 0x844301800d0236 0xdc41fd411b802e) (w 0x18e2fa84db00c6 0x1a0c27480c70d01 0x4a4090852682e3 0x4a61d281ec8243))) (q (q (w 0x44a0bac1bb06ad 0x334144417781a6 0x5f6066803082f3 0x41a0bfc4b91571) (w 0x10d402f418581c2 0x242202fc647048e 0xd620c5c5d5085e 0xefc3724195831a)) (q (w 0x20ec4c741998426 0x66c0e487448337 0x91c444810100a2 0x5c0cc83008203) (w 0x21820cdc5e5080e 0x184418419f8b7a 0xda41ca41a18396 0x72400580150026)))) (q (q (q (w 0x5c433401389c6 0x69e20384e3002b 0x6b60d382930b95 0x112468c804712f5) (w 0xa4c0c583a3092a 0x69c2fc819b035a 0x21fc61083e2808f 0x11e0d380470cba)) (q (w 0x62c05c84870c8d 0x11c16e8293057e 0xbc02f40478336 0xefc080824703d6) (w 0x12841f283870332 0x62c0ca86470a12 0x66c2038017057e 0x2272017c293008e))) (q (q (w 0xbc2f88017033e 0x2154483805e808f 0x11c15f85d10426 0x1ee444e40478336) (w 0x28a427185f1163a 0x5c01782eb008e 0x285c442402f8562 0x11e26784e30292)) (q (w 0x17e234818510c9 0x32a05cc0cd0225 0x3fa065c27b01a2 0x1b8c353821d0886) (w 0xa5430f81ff0e5e 0xe6c1fe8aab03b2 0x157c065888f13de 0x21344308177003a)))))) (q (q (q (q (q (w 0x175c2f285f1002e 0x227400b8407077e 0x3fe27182f9002e 0x40613d80d10061) (w 0x22142e083731651 0x3fc0bbc861113a 0x3fe2f884cf002e 0x11e58e80470fc5)) (q (w 0x65607f80170336 0x5c58e84e31109 0x8e4038419981fe 0x28e41fe8187060e) (w 0x35c63c836f0aa2 0x10ec4ec839b0052 0x21843ff888f13ba 0x77c0be8101109a))) (q (q (w 0x5c25984c30292 0x540cc8195099e 0x1c607f85f9080e 0x10bc0a98103020d) (w 0x101c00a40d780e2 0x31c200ac0d70bca 0x223c3f187830876 0x18dc3bc40ff899e)) (q (w 0x4e407f8a290fea 0x10bc418805f02f2 0x52427180170336 0x1c400a84c30162) (w 0x2c426b80d701c2 0x38400a84c309c6 0x5600b807101ae 0xa7402ac06100a9)))) (q (q (q (w 0x1c64ee888e80bf 0x37c21788650272 0x35e26780170292 0x1232038c0df00e1) (w 0x206407983270cba 0x4e40cb8c0f024e 0x35c14f80710936 0x130c00b819b0fc6)) (q (w 0x37c21784c5098e 0x1e0c0c584cf0292 0x221400a80170342 0x1f8a038c4e3002e) (w 0x22140d0802f142e 0x54267801700e2 0x11a038c14909c6 0x5dc0298831005e))) (q (q (w 0x542f884cf002e 0x73c0bd404789c6 0x130c00b8831008e 0x1c400a84e300a6) (w 0x2540378872808f 0x164256406f80ba 0x212a02cc293010e 0x1a441fe4071892a)) (q (w 0x157c3558c7901af 0x3fc038888e81ff 0x15fc0fb836d06e2 0x1642af8aab018a) (w 0x5c43085c10bae 0x223c1b6807080b3 0x17042af89ef0afe 0x86419a87ff0a06))))) (q (q (q (q (w 0x5c430883100b2 0xbc25d87e280b3 0x21840bb85c100b2 0xbe400a85f1099e) (w 0x219c2f28b1d113a 0xbe00b8407008e 0x11c43385e50315 0x1660178017080e)) (q (w 0xdb403785bb13ad 0x604217805d079a 0x16441880670baa 0x540238b1d113a) (w 0xbe01780170be2 0x5a40b580bf0d4d 0xce415382670aa6 0xd3c0fb81ff066e))) (q (q (w 0x140c0f0406f9556 0xbc0e581a300de 0x16441880670276 0x2c7443382f9113a) (w 0x101c00a8047109a 0x190426780170be2 0x11e1038a04805f 0x244455585f50041)) (q (w 0x125c05982328043 0xa9419c81e880b3 0x9c2038c9df116e 0x9245ef88f9189a) (w 0x2d5411f854c8167 0x1a1207fc0910d02 0x3cc6d34139840a 0x50c235813d0872)))) (q (q (q (w 0x134002832f0126 0x19c252805d0212 0x30f2049c0b31a8e 0x170a084c473009a) (w 0xcdc45b8693170e 0x21140d589df07da 0xce409787fb0a26 0x55c13a86848277)) (q (w 0xb7c3fd413d8286 0x424445812f0276 0x19c2528093027a 0xcdc1c140938696) (w 0xd3c6b18339116e 0x134084c1ab08e6 0x4ec19a87f68277 0xd2c252813d0212))) (q (q (w 0x1fc18683168277 0xc3c03fc13b08aa 0x4ee239804d00ce 0x4ec3ed812f04c9) (w 0x19c059809300fe 0x1a140b7827480ff 0x1f2416f80a900e2 0x4bc2a083ed099e)) (q (w 0xd2c3ed851311e6 0x1bda038c01f0362 0x1bc2eb80a10bea 0x4842a682bd13be) (w 0x13ec27481430a86 0x6c41a58a09099e 0x3141f580b480df 0x157c2eb83d50afe))))))) (q (q (q (q (q (q (w 0x4842a682bd0b76 0x133c27481430a86 0x1c403780910152 0x6c41d484550696) (w 0x1f7c6a2801f0f9e 0x2cc03f829d003e 0x2162037c01700ce 0x10dc24c8b890b82)) (q (w 0x42434085f104ea 0x3fc0fe801f0396 0x19c0ce834b00ce 0x37042e14071802e) (w 0xcd43fd82df009a 0x20541a5801f0396 0x5c038885d065e 0x1fe0a1868480e3))) (q (q (w 0x157427d816308d5 0xb7c28187a30a9a 0xcd43e587c902be 0x11241a58023065e) (w 0x1f4c00b81ab057a 0x10742eb86f68127 0x13a445a85430a9a 0xd2c0548091099e)) (q (w 0xaf40498091802e 0x5c3e7807f0356 0xa4c4e040938fa6 0x277c19c82a30d26) (w 0xfb4048841b0046 0x6ac15e81a90a82 0x144c03f80170f9e 0x5c3e980930fb6)))) (q (q (q (w 0x9d40af8d4480ff 0x5cc3ef807f075a 0x19c1a5806f00e2 0x22cc3ff406f8166) (w 0x16ec03fc33500e3 0x232048c32f1032 0x94c39f8bbd009e 0x7cc0fe88530556)) (q (w 0x218401584a500ba 0x35c6df404f88aa 0x1fc2af8039009e 0xcd43ff804d08e6) (w 0x1e0c19788190122 0x1bc44e87e3003e 0x20c2027c0670166 0x1fe027806f990a))) (q (q (w 0xb2416380711031 0x24666e822080e3 0x24e40c83291061 0x112050c01f0fc5) (w 0x2841a5806102e2 0x3740bf40a1803e 0x2d608c88188153 0x28416b82d90d06)) (q (w 0x19741e98112818b 0xb6405a40d785b6 0xcf207fc0a105ae 0x123c005410989c6) (w 0x11407f84fb09d2 0x564062834b00c2 0x47c05082db05ba 0x19742f2811281ff))))) (q (q (q (q (w 0x37406b85ee8233 0x13a4059800b0232 0xb740ac866109f6 0x114050811f05b6) (w 0x3fc062834b00c2 0x28416c82d7016a 0x18e20e80628017 0x2d2050c2dd1569)) (q (w 0x27437a40b387de 0x1dc048409d869e 0x6ac059873f00e6 0x7cc04e83cb032e) (w 0x27dc086850b01de 0x12c3f1849907be 0x1ffc05a83330036 0x13c44780d1009a))) (q (q (w 0xc442f5803080e7 0x107c22b4077819a 0xed4078855313be 0x110c4fb8c19118a) (w 0x86c00d84810fc6 0x1dc3ff83330612 0xe6c10c89ed0c2e 0x47c039881713de)) (q (w 0x8c2bc804f109a 0x157c14b83a9003a 0x6c3f140738b76 0x1cc3c18077803e) (w 0x54448840738046 0x7cc44e8039011a 0xc046458117022a 0xc5438582290e7e)))) (q (q (q (w 0x13a048c9050626 0x24432c80cd1276 0x2ce00582fc8123 0x322062c01f0fc6) (w 0x17cc1b6802912f2 0x22745558911024e 0x3f406281f30426 0x18432d80d1111e)) (q (w 0x31600f87e30362 0x113433281ef0641 0x314059839f0426 0x1ffc05a833512a2) (w 0x2c00f87e30122 0x246430878309ae 0x2d624e81030221 0x5c2fd8293045d))) (q (q (w 0x13c1d383db1062 0x140c3f440c58962 0x20a44188017025e 0x1c62062c04f018a) (w 0xbec16d82dd189a 0x35e06683148193 0x3be3408b5503c9 0xccc06a80e70389)) (q (w 0xa07fc8c513ee 0x20b4064801701de 0xd5a064c89d190a 0x86446140ef831a) (w 0xb7c06b831301e6 0x40c0584111819a 0x37408040898112 0xbe403a84f48163)))))) (q (q (q (q (q (w 0x1d625a8015802a 0x13ca009c38d0025 0x53c43988610212 0x42600b80dd01c2) (w 0x21a08ac22d02b9 0x33452a4087845a 0x120c0ef82f8822f 0x21842e0814f027e)) (q (w 0x10bc00a840a8233 0x46400ac2b70946 0x21cc0134119911e 0xc2c08c8044804f) (w 0x208a08cc04500c2 0x7405a4127839a 0x49c070803d011a 0x127413d80150202))) (q (q (w 0xc2c06480430232 0x2d6021804500c2 0x4561d181350229 0x4c208cc3190fc5) (w 0xa4c01f855d0cc2 0xe8c03e80d3029e 0x223c1d485c106e6 0x10bc0708152824f)) (q (w 0x1741828bbd10e6 0x49c43080e18946 0xe8c04341278456 0x21e1d48c23029e) (w 0x2bc04480390b31 0x7f4043886100ba 0x1652002c88f000a 0x1f4116887b0732)))) (q (q (q (w 0xe61d483730746 0x45c01c802710c1 0x49c066800505ae 0x160648043111e) (w 0x9ec52d85970455 0x11cc02680d1093a 0x2d402280c9000a 0x10c02280610616)) (q (w 0x9e10d86fa800b 0x1d2002c0170009 0x196c081846b0856 0x223c0a78113020e) (w 0x7401e403990c2 0x5401c80cb0202 0x5600281c90192 0x5201cc3190191))) (q (q (w 0xc200ac0c90232 0x21cc23480fb1206 0x21bc23581410026 0x4e00281c90eb2) (w 0x1ffc02681090171 0x4c00a80050192 0x31d404940058f06 0x10c002801f0fc6)) (q (w 0x4c0aa87e28027 0x5c0218005003e 0x24c43404005837e 0x33402d40138d06) (w 0x1a045aa8b10802b 0x150c0c481e880b7 0x8dc594837711ee 0x6ac4ef82a5054e))))) (q (q (q (q (w 0x2f7c5dd82fe80eb 0x574075824080fb 0x172405d81910432 0x1cfa043c0d3007a) (w 0x6c025408980a2 0x3c2049c831000a 0x7cc10081f9010e 0x213414982f113ee)) (q (w 0x21e16384550f06 0x21840c8805d11b1 0x8040fc807301e2 0x21c4fb88c503e6) (w 0x1e0c426801b0fc6 0x272043c2b708aa 0x277c14683330156 0x27601e80d30356))) (q (q (w 0x168c23c82390c3d 0x86450881050b4a 0x1b5402e85d50482 0x1a9c35488610e5e) (w 0x7e406a833100e6 0x27dc46281f30402 0x157c3c1884d058e 0x25443f140af8b76)) (q (w 0x2741948819015e 0x1cfa043c2b7010e 0x33c116823b10f6 0x13423980cd007a) (w 0xac0f98146813b 0x2742dd807310c2 0x21c3ff801b0fc6 0x3243c1809308aa)))) (q (q (q (w 0x20c403b8831000a 0xde410089108037 0x6e18b801a80e7 0x26942da89fd08dd) (w 0x2324071881880ef 0xc3408c87ff045a 0x12c3f1845503fa 0x454239804c810f)) (q (w 0xfc404340938fde 0x324002801b1062 0x1dac00f87c8813b 0xad42a2846c815f) (w 0xa05ac449092e 0x2e604e8005033a 0x25cc57f832911e9 0x7f421240b98172))) (q (q (w 0x2e43e6809d0586 0x2e422080c90036 0x7cc1b68c5c813b 0x2e62af8aab0afe) (w 0x5aa065c30d0585 0x30c1bd84d30052 0x2aac48885f504d6 0x187a014c0230356)) (q (w 0x8641bd85a3079e 0x7fc13482410afe 0x1bfc39a802903e6 0xa9c30e85590ab6) (w 0x175419883330546 0x16ec032834f00ba 0x6c0d580230abe 0xc22a80c9013a)))))))) (q (q (q (q (q (q (q (w 0xb0c13287cf000a 0x1154064801b0196 0x2ba014c0050006 0x5c400f8319002a) (w 0xc064801b0052 0x140648087000a 0x56c1e340158036 0x3d40954029879a)) (q (w 0xa2032c1f70766 0x2ca41b685430836 0x175416180878b76 0xdb401440c380ba) (w 0x2c6c2a180e90836 0xb0c065c4d90b76 0x136406185f50be6 0x532061c05d0baa))) (q (q (w 0x11ac5de8747149e 0x2542528759086e 0x175402e80c3008a 0x16ec2f880748187) (w 0xa8c20d82c30c92 0x13643b8834f0a86 0x23a030c1ab00c2 0x5ac5378183017e)) (q (w 0x7dc0ff826702d2 0x1d62dd81ab1556 0xdb430485fb00ed 0x1d4267857f0cfe) (w 0x6ac2af85bb069e 0x190427d80a880eb 0x17c41518c2b0cfe 0x1141618075069e)))) (q (q (q (w 0x17540d580c300c2 0x1de05588f680c3 0x23e15282a703d1 0x21c069803d00ed) (w 0x1742ea81ab09b2 0x11140c983e680ef 0x914041843316a2 0x10043a3814d0296)) (q (w 0x5b42528bbd023a 0x20e02e85d5012a 0x150c1a78333011d 0x32c06984dd0ffe) (w 0x136403b85f50be6 0x6ac02e8083008a 0x5403085d50752 0x324002801b013a))) (q (q (w 0x20e22a80ac80ef 0x1ada043c3a90121 0x306c30e812b01b6 0x1a43ff833301fa) (w 0x1e0c44788f1054e 0x114043803d016a 0x1dc1d481ab0106 0x5404e801b00c2)) (q (w 0x24a030c0050192 0xb0c0118ab30652 0x32400d801500c2 0x1d42684077800a) (w 0x1bfc59c40758046 0x9a433f8021099e 0x1dd41a785f108aa 0xb0c011807509a2))))) (q (q (q (q (w 0x32404e801b0356 0x8603b8061000a 0x58403c837500c9 0x14fc2a084d3012e) (w 0x1ffc19980310a16 0x18c537878300d2 0x6ac4ef82a5054e 0xc601180d30b82)) (q (w 0x150405181890cdd 0xa9415386430836 0x17cc42689df0546 0xf401885f10bea) (w 0x8443080230526 0x6c0d580c900ee 0x1840028015013a 0x86092802a802b))) (q (q (w 0x6c00a83190f99 0x349c01540238192 0xea400280230726 0x27400d87cd03fa) (w 0xb0c00a80c90b76 0x8c00a84408047 0x7f44d8802a8047 0x26c29e402b8b76)) (q (w 0x1ad439080490a3a 0x7dc10d80008063 0x195401886a30bd2 0x3e421f845f15d2) (w 0x1fa41bb8379025a 0x69440e8ae3122a 0x1dbc06f84d90b76 0x1ac2e388ae8003)))) (q (q (q (w 0x1d7c04680471746 0x175400a8a8d0e8e 0x293416b8117019a 0x1f3426c80df0002) (w 0x8c3b780050056 0x32400d809d0752 0x16c0224001802a 0x20c400a80010047)) (q (w 0x322000c2c3002a 0x27400d80050496 0x540008821103a 0x5441880150046) (w 0x7540634001990a 0x2aea002c6830d02 0x563208c2b01ba 0xbea00dc0a105fd))) (q (q (w 0x9c6bf40239632 0x116c32b853b031e 0xb1c45f80d908b2 0x42dd80730abe) (w 0x25345a940278192 0xa420d80270726 0xdb441085d500ba 0x17d42f9893d1846)) (q (w 0x47c0fe8aab0be2 0x400b881d0192 0x50c5098aaa804f 0x7f44188027008a) (w 0x3214000804f0192 0x1664087856a804f 0xe8c052402980ba 0x1fa41c984730052)))))) (q (q (q (q (q (w 0x402782930072 0x9e0138c850053 0x32402784251061 0x394045402b8002) (w 0x17cc29986810f06 0x115455585f10bea 0x203a018c5bb03fa 0x50c17782ad0592)) (q (w 0x2aac2f8807f0d0e 0xac01c8c470062 0x324013800103fa 0x5c0df8830804f) (w 0x402780270057 0xc60998682804f 0x40278831018a 0x1f8a013c027190a))) (q (q (w 0xa2002c027000a 0x27a013c0c90b76 0x1554351850f09a6 0x1e432782cb01ce) (w 0x2f3c17782f71872 0x2074013802100c6 0x13c00280c903fa 0x72a010cc850002)) (q (w 0x84642881d004a 0x86000804f000a 0x84000804f1171 0x13c15880428043) (w 0x322012c0210002 0x14010830b016e 0x5c3f14005804a 0x160108005004b)))) (q (q (q (w 0x419d8c751005 0x32450980b88043 0x8457f8c46804f 0x32140028001009e) (w 0x115403384408043 0x2792014c0050002 0xa201cc0df034a 0x126419f4029990a)) (q (w 0xd94180812f08da 0x313447c86d90046 0x45128bdf04ba 0x1f2011c0050052) (w 0x125c02c8b5d03e6 0x1a3c32b40478892 0x133c16886c50a7e 0x9c05d86c10aaa))) (q (q (w 0x7cc5d1893d00f2 0xcec40182d905fe 0x16ec023882100c6 0x20a440e80450abe) (w 0x69406482bd025e 0x329c09c40278002 0xcec40182d90b5a 0x112401382cf0466)) (q (w 0x694002812f1052 0xa402280210046 0x86000804f1062 0x13c0108aff0fd1) (w 0x1664280050002 0x14000804f0055 0x8619d8818800b 0xf72011c005062d))))) (q (q (q (q (w 0x843ff4005800a 0x140118830804f 0x140278000800b 0x31fa002c5790003) (w 0x8e000812102ca 0x2014c3f50001 0x84c00d402b9692 0x401d800d1346)) (q (w 0x16ac000400d8fc6 0x11e2e980008037 0x2024c3850001 0x180c000404f8426) (w 0x1862e8800080b3 0x2031cb0d0001 0x164c00040658ada 0x1a62c6800080cf))) (q (q (w 0x2035c38f0001 0xe2c00040738b12 0x1de1c4800080eb 0x203cc2150001) (w 0x163c000407d8412 0x20e1e0800080ff 0x2c3a043c9a30001 0x2c4c0004005800a)) (q (w 0x23646080008117 0x2047c9fb0001 0x14dc0004091963a 0x25666680008127) (w 0x204bca610001 0x1064000409b947a 0x1b60368000813b 0x204fca770001)))) (q (q (q (w 0xec00040a18956 0x28e40980008077 0x2052c99b0001 0x1c9c00040a9850a) (w 0x2d623e80008157 0x203dc07b0001 0x20ac00040b78eee 0x2fe0f580008173)) (q (w 0x204cc0990001 0x3c00040c383e2 0x3162018000801f 0x2063c7fd0001) (w 0x13dc00040c983ce 0xb601680008197 0x2066ca3f0001 0xdc00040cf900a))) (q (q (w 0x35641d8000806f 0x9b2000c11b0001 0xcec4478819059e 0x1ac225803b025e) (w 0xa4c05b807f01de 0x1e0c50587ff0076 0x1ae00687ff058e 0xd40528c93042d)) (q (w 0x20643d180c305ce 0x112416780230676 0xec22a812f111e 0x282c3ff80ef0526) (w 0x1ffc163878300d6 0x167c0ba4023801a 0x8c3ff800d049a 0xd600f88308047))))))) (q (q (q (q (q (q (w 0x1ae00680230396 0x1aa011c023043d 0x2c45c407f8146 0x13c01d87db0f46) (w 0x2e0f9812f13ee 0x2bc3f7824f05ed 0x13c0f9800b0f92 0x2c64281ca8017)) (q (w 0x1ac062807f019e 0x2e161806b002e 0x2a000c0cf0001 0x13c050400b8036) (w 0x8e00d802280d7 0x17241d18ba90f45 0xfc005802d010e 0x34c01e82930076))) (q (q (w 0x1d2403985ee80ff 0x296c23680f7016e 0x1e8c09480c105d2 0x2141d184990892) (w 0xf41498037007e 0xb4069800b0076 0x2c00682eb00fe 0x400d80290046)) (q (w 0x29c4ed89628003 0x2fc05a836d0ad2 0xec0b781230e86 0xbcc0f980210002) (w 0x1ffc03880e50072 0x43f188850f06 0x7cc1b680be8017 0x1e0c07289f308ca)))) (q (q (q (w 0x2c26787e3110a 0x89c049400b8002 0x4415f82930156 0x2c0f182cf004e) (w 0x22fc0f980a08017 0x1e0c3ff87e301ca 0x512006c001110a 0x444287e3024a)) (q (w 0xdb4033400d801a 0x2c048800c8023 0x2062006c06b0017 0x24419d844f0382) (w 0x343ff82cf0076 0x20c2005c1e30016 0x14c418400d8096 0x2e000800b0043))) (q (q (w 0x1ce422882e70171 0x200c051807d00f2 0x4bc41482cf0676 0x321400580030fd2) (w 0xec04740238002 0x2e161800b0046 0xb0c0008021037e 0x600d800b002e)) (q (w 0x1b4a005c1671471 0x32a00dc66100ca 0x862528049008e 0x8e07381fb05e9) (w 0x2daa013c07d016d 0x1046c3400b8016 0x404e808306da 0x321401a87e28053))))) (q (q (q (q (w 0x32140e5808d006b 0x1ec653808a806f 0x321401b8831190a 0xec02780b28077) (w 0xee64280370396 0x1ec01c8c850061 0x17c02281cb006e 0x10c642803b015a)) (q (w 0xc6642803b00be 0xde642805b1061 0x4e64280131061 0x11400981250f99) (w 0x19a01ccc85006e 0x18401c804f01da 0x4c418805901be 0x32143b78037008a))) (q (q (w 0x1e0a009cc850086 0x16fc0144035806a 0x67401a40298002 0x22c27d80148073) (w 0x23c4151800500c2 0x160098031003e 0x274c06e80c7045d 0x18402c808b09f6)) (q (w 0xd401c80050062 0xc2c00f8024800b 0xc2a002c0050026 0x1402a80810096) (w 0x47c002c02b0026 0x35401383648027 0x25c086815708da 0x7406884490932)))) (q (q (q (w 0x560008005005a 0xee467981fb12dd 0x67441840138026 0xe04447401f990a) (w 0x32404d8cdd0052 0xb40ce886100c2 0x6744304025800a 0x2f2013c005005a)) (q (w 0xcc444784670736 0x27dc4628333002a 0x56000884d066a 0x233c0fd80bd0d85) (w 0x370408888191192 0x543ff804d0736 0x943f1884d00c2 0x4013801f0b7e))) (q (q (w 0x267a00ac19d000a 0x6c014888f0932 0x274064806900ea 0x18c4308061001e) (w 0x146428021003a 0x1b0a007c1b50002 0x370408888190046 0x2f3c07f87ff009a)) (q (w 0x2a443085bf13be 0x3c01b87e3109a 0x3e0028001002a 0x6ac030826f069d) (w 0x3c02c808b099e 0x3e0158015006e 0x33405b80951241 0x1400782430392)))))) (q (q (q (q (q (w 0x1894017401580c2 0x27dc3ff8057055e 0x1b64235846d012a 0x7cc03e80790fc6) (w 0x90c0e48061002a 0x3c00b8005001e 0x3214022400f8056 0x3c0064015801e)) (q (w 0x6bc120400d990a 0x406480510066 0xa2c0364017800a 0x27400680170037) (w 0x3c0318061056e 0xd92006c0630d02 0xadc04e809904c6 0x36006800500c2))) (q (q (w 0x14425180770b0d 0x128c02e872b000a 0x74427c4017800a 0x76c24e827b0162) (w 0x27c033401f800a 0x4c005836d0966 0x1acc00f888f0736 0x2457e87231446)) (q (w 0x6403c89f703ea 0x1cfc2df8a5f058e 0x5c0db884d0ffe 0x400a806100a6) (w 0x3840024017801e 0x4c04880108033 0x288c28d86b30966 0xe6c1998c790e46)))) (q (q (q (w 0x223c0048afd0876 0x297c4fb801f03f6 0x1ffc0db82c70b7e 0x75c03e8019109a) (w 0x40298061002e 0x1bc001800f002a 0x26007800d0fc6 0x21cc0798089026d)) (q (w 0xe6c28581851472 0x6421d813518f2 0xc029804d0132 0x3c0008015000a) (w 0x26046800900de 0x36007801b0139 0x1424e80d10219 0x24003800c8023))) (q (q (w 0x1e007806f0006 0xdb4259809100cd 0x1acc39080130016 0x7d40fd8a230d46) (w 0x16fc1cd82ef03e6 0x1ffc0db888f058e 0x6400e8011109a 0x5402980bb00c2)) (q (w 0x1c3f1800f0002 0x3c03780030012 0xb8c02980d68003 0x2403780010216) (w 0xac046800f000a 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h3 h28 h30 h31 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h120 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4049,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,(R u101 Z1936 101),Z2788⟩,⟨⟨(R u71 Z320 71),Z4134,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1125,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z512,(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),Z2375,Z3644⟩,⟨(R u7 Z716 7),Z1750,(R (R Z2563 u58 58) u178 178),Z3955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4067,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z942 u3 3) u20 20),(R Z2034 u56 56),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z344 7),(R Z4160 u62 62),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),Z2260,Z3317⟩,⟨Z547,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2411,Z3752⟩,⟨Z768,Z1799,(R (R Z2615 u59 59) u179 179),Z3974⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,(R u84 Z1019 84),(R u57 Z2076 57),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u1 Z395 1),(R u120 (R u84 Z1227 84) 120),(R u37 Z2291 37),Z3382⟩,⟨(R (R Z598 u74 74) u92 92),(R u31 Z1571 31),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898⟩,⟨Z795,Z1858,(R u60 Z2661 60),Z4011⟩⟩,⟨⟨⟨Z261,(R Z4112 u62 62),Z261,Z261⟩,(R Z1075 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z454,(R u121 Z1276 121),(R Z2354 u62 62),Z3500⟩,⟨Z665,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),(R Z3936 u62 62)⟩,⟨(R u1 Z827 1),(R u101 Z1898 101),(R u37 Z2716 37),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4053,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z894 84),Z1957,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,Z2217,Z3211⟩,⟨Z520,(R u31 Z1358 31),Z2380,Z3665⟩,⟨(R u31 (R u7 Z725 7) 31),Z1754,Z2586,Z3962⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z948 84),Z2050,(R u120 Z2839 120)⟩,⟨(R u71 Z363 71),(R (R Z1205 u20 20) u56 56),(R Z2270 u124 124),Z3323⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u31 Z1554 31),Z2420,Z3757⟩,⟨Z773,Z1818,(R (R Z2620 u59 59) u179 179),Z3999⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4093,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1023,(R u121 Z2093 121),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u1 Z402 1),(R u57 Z1242 57),(R u101 Z2317 101),Z3388⟩,⟨Z628,(R u31 Z1579 31),Z2465,Z3908⟩,⟨Z800,Z1868,(R u120 Z2679 120),Z4017⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1089,(R Z2164 u122 122),(R u121 Z3037 121)⟩,⟨Z458,Z1282,Z2361,Z3506⟩,⟨(R (R Z676 u30 30) u142 142),(R u101 (R u65 Z1703 65) 101),(R u57 Z2506 57),Z3942⟩,⟨(R u65 Z843 65),Z1905,(R u101 Z2736 101),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z904 84),(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u7 Z336 7),Z4146,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u31 (R u7 Z1143 7) 31),Z2221,(R u31 Z3231 31)⟩,⟨Z526,(R (R Z1388 u92 92) u95 95),Z2386,Z3689⟩,⟨(R u71 Z742 71),Z1759,(R Z2592 u122 122),Z3966⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4077 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,Z2055,Z2850⟩,⟨(R u71 Z367 71),(R u120 Z1217 120),(R Z2275 u124 124),Z3328⟩,⟨Z579,(R u31 Z1558 31),Z2432,Z3823⟩,⟨Z777,Z1828,Z2643,Z4003⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4101,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1051,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨Z443,(R u57 Z1250 57),Z2330,Z3424⟩,⟨Z637,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2476,Z3916⟩,⟨Z804,(R u37 Z1883 37),(R u120 (R u84 Z2686 84) 120),Z4021⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,(R (R Z1098 u30 30) u150 150),(R (R Z2169 u74 74) u122 122),(R u121 Z3041 121)⟩,⟨Z462,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2367,Z3547⟩,⟨(R (R Z699 u74 74) u94 94),Z1724,(R u121 Z2525 121),Z3946⟩,⟨Z859,(R u37 Z1909 37),Z2753,Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4063 u62 62),Z35,Z35⟩,Z917,(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨(R u7 Z340 7),Z4152,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),Z2253,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨Z538,(R (R Z1392 u92 92) u95 95),Z2401,Z3704⟩,⟨Z759,Z1765,Z2604,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4085,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1000 84),Z2064,(R u120 Z2889 120)⟩,⟨Z386,(R u120 Z1223 120),(R u37 Z2284 37),Z3359⟩,⟨(R Z594 u74 74),(R u31 Z1563 31),Z2439,Z3866⟩,⟨Z788,(R (R Z1842 u44 44) u164 164),Z2647,Z4007⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,Z1064,Z2126,(R u121 Z2936 121)⟩,⟨Z450,(R u121 Z1268 121),Z2342,Z3445⟩,⟨(R Z647 u69 69),(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2486 u128 128),Z3924⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),(R u37 Z2703 37),Z4025⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4130,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1103,Z2185,(R u57 Z3123 57)⟩,⟨Z499,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2371,Z3610⟩,⟨(R (R Z704 u74 74) u94 94),Z1732,Z2541,Z3951⟩,⟨Z873,(R u37 Z1915 37),(R u120 Z2780 120),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4050,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z887 u20 20),(R u101 Z1937 101),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z321 71),Z4135,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1126 u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R Z514 u3 3),Z1341,Z2376,Z3645⟩,⟨(R u31 (R u7 Z719 7) 31),Z1751,(R (R Z2565 u58 58) u178 178),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z944 84),(R Z2035 u56 56),(R u120 Z2834 120)⟩,⟨⟨(R Z360 u136 136),Z4161,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1182,Z2262,Z3319⟩,⟨Z548,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2414,Z3753⟩,⟨Z770,Z1813,(R (R Z2616 u59 59) u179 179),Z3975⟩⟩,⟨⟨⟨Z156,Z4090,Z156,Z156⟩,(R (R u84 Z1020 84) u92 92),(R u57 Z2080 57),(R u120 Z2908 120)⟩,⟨(R u1 Z396 1),(R u120 Z1228 120),(R u101 Z2304 101),Z3384⟩,⟨Z599,(R u31 Z1572 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3902⟩,⟨Z796,Z1865,(R u120 Z2674 120),Z4012⟩⟩,⟨⟨⟨Z267,Z4113,Z267,Z267⟩,Z1076,(R (R Z2142 u58 58) u170 170),(R u121 Z2944 121)⟩,⟨Z455,(R u121 Z1277 121),Z2356,Z3501⟩,⟨(R (R Z673 u30 30) u142 142),(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3938⟩,⟨(R u1 Z828 1),(R u101 Z1899 101),(R Z2722 u181 181),(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z901 84),(R u37 (R u7 Z1962 7) 37),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z332 71),Z4141,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2218,Z3225⟩,⟨Z522,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3666⟩,⟨(R u71 Z733 71),Z1755,(R Z2588 u122 122),Z3963⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z950 84),(R u120 Z2051 120),(R u120 Z2841 120)⟩,⟨(R u71 Z364 71),(R u84 Z1209 84),(R Z2272 u124 124),Z3324⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u31 Z1555 31),Z2424,Z3816⟩,⟨Z774,Z1819,Z2639,Z4000⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,Z1030,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨(R u1 Z405 1),(R u57 Z1244 57),(R u101 Z2320 101),Z3390⟩,⟨Z629,Z1606,Z2468,Z3910⟩,⟨Z801,Z1869,(R u120 (R u84 Z2680 84) 120),Z4018⟩⟩,⟨⟨⟨Z285,Z4118,Z285,Z285⟩,Z1092,(R (R Z2166 u74 74) u122 122),(R u121 Z3038 121)⟩,⟨Z459,Z1288,Z2362,Z3519⟩,⟨(R (R Z678 u30 30) u142 142),(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3943⟩,⟨(R u65 Z849 65),(R u37 Z1906 37),(R u101 Z2742 101),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z905 84),(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨(R u7 Z337 7),Z4147,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u31 (R u7 Z1146 7) 31),Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z529,(R (R Z1389 u92 92) u95 95),Z2388,Z3690⟩,⟨(R u71 Z746 71),Z1760,(R Z2593 u122 122),Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,(R u120 Z2056 120),Z2858⟩,⟨(R u71 Z368 71),(R u84 Z1219 84),Z2276,Z3351⟩,⟨Z581,(R u31 Z1559 31),Z2433,Z3824⟩,⟨Z778,Z1831,Z2644,Z4004⟩⟩,⟨⟨⟨Z182,Z4102,Z182,Z182⟩,Z1054,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨Z444,(R u57 Z1251 57),Z2333,Z3425⟩,⟨Z638,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2482 u128 128),Z3919⟩,⟨Z808,(R u37 Z1885 37),(R u84 Z2689 84),Z4022⟩⟩,⟨⟨⟨Z290,Z4123,Z290,Z290⟩,(R (R Z1100 u30 30) u150 150),Z2170,(R u57 Z3116 57)⟩,⟨Z493,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2368,Z3550⟩,⟨(R (R Z701 u74 74) u94 94),Z1726,(R u121 Z2529 121),Z3947⟩,⟨Z864,(R u37 Z1910 37),Z2760,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,Z932,Z2011,Z2824⟩,⟨⟨(R u7 Z341 7),Z4153,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),Z2254,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨Z541,(R Z1393 u95 95),Z2406,Z3743⟩,⟨Z761,Z1773,Z2606,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1006 84),(R u57 Z2067 57),(R u120 Z2891 120)⟩,⟨Z387,(R u120 Z1224 120),(R u37 Z2285 37),Z3372⟩,⟨(R (R Z595 u74 74) u92 92),(R u31 Z1566 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3867⟩,⟨Z790,(R (R Z1843 u44 44) u164 164),(R u60 Z2649 60),Z4008⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4107,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1067,Z2135,(R u121 Z2937 121)⟩,⟨Z451,(R u121 Z1270 121),Z2344,Z3446⟩,⟨(R Z649 u69 69),Z1659,(R Z2487 u128 128),Z3926⟩,⟨(R u1 Z821 1),(R u101 Z1892 101),(R u37 Z2710 37),Z4026⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4131,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1109,Z2188,(R u57 Z3124 57)⟩,⟨Z500,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),Z2372,Z3613⟩,⟨Z705,Z1734,Z2557,Z3952⟩,⟨Z881,(R Z1931 u166 166),(R u120 Z2781 120),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z891 84),(R u101 Z1938 101),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z327 71),(R Z4138 u62 62),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1127 u94 94),Z2203,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R Z515 u3 3),(R u31 Z1353 31),Z2377,Z3651⟩,⟨(R u31 (R u7 Z722 7) 31),Z1752,(R (R Z2566 u58 58) u178 178),Z3959⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4069,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z945 84),Z2048,(R u120 Z2836 120)⟩,⟨⟨(R u71 Z361 71),(R Z4167 u62 62),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1184,Z2264,Z3321⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1498 u94 94) u125 125),Z2415,Z3754⟩,⟨Z771,Z1814,(R (R Z2618 u59 59) u179 179),(R Z3978 u62 62)⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,(R (R u84 Z1021 84) u92 92),(R u57 Z2083 57),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u1 Z398 1),Z1235,(R u101 Z2307 101),Z3385⟩,⟨(R Z625 u5 5),(R u31 Z1574 31),Z2462,Z3904⟩,⟨Z797,Z1866,Z2676,(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4114,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1077,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z456,(R u121 Z1279 121),Z2358,Z3503⟩,⟨(R Z674 u142 142),(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3939⟩,⟨(R Z833 u145 145),(R u101 Z1901 101),(R u101 Z2729 101),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z902 84),(R u37 (R u7 Z1971 7) 37),(R u120 Z2795 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4142,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u31 (R u7 Z1137 7) 31),Z2219,(R u31 Z3226 31)⟩,⟨Z523,Z1381,Z2383,Z3668⟩,⟨(R u71 Z736 71),Z1756,(R Z2589 u122 122),Z3964⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z952 84),(R u120 Z2053 120),Z2843⟩,⟨(R u71 Z365 71),(R u84 Z1213 84),(R Z2273 u124 124),Z3325⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u31 Z1556 31),Z2427,Z3820⟩,⟨Z775,Z1822,Z2641,Z4001⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4099 u62 62),(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1044 u5 5),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),(R Z2325 u125 125),Z3412⟩,⟨Z631,(R u31 Z1614 31),Z2472,Z3913⟩,⟨Z802,Z1870,(R u84 Z2683 84),Z4019⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,Z1095,(R (R Z2167 u74 74) u122 122),(R u121 Z3039 121)⟩,⟨Z460,Z1296,Z2365,Z3521⟩,⟨Z682,Z1712,(R u121 Z2519 121),Z3944⟩,⟨(R u65 Z851 65),(R u37 Z1907 37),(R u101 Z2745 101),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z906 84),(R u101 (R u71 Z1997 71) 101),Z2804⟩,⟨⟨(R u7 Z338 7),Z4148,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1148 7),Z2250,Z3254⟩,⟨Z531,(R (R Z1390 u92 92) u95 95),Z2389,Z3696⟩,⟨(R u71 Z749 71),Z1761,Z2594,Z3968⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z997 84),(R u120 Z2057 120),(R u120 Z2886 120)⟩,⟨(R u71 Z369 71),(R u84 Z1220 84),(R u37 Z2278 37),Z3352⟩,⟨Z590,(R u31 Z1560 31),Z2435,Z3825⟩,⟨Z779,Z1837,Z2645,Z4005⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4104,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1058,Z2117,(R u57 Z2928 57)⟩,⟨Z446,Z1256,Z2336,Z3427⟩,⟨Z644,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2484 u128 128),Z3920⟩,⟨Z809,(R u37 (R Z1888 u5 5) 37),(R u120 (R u84 Z2692 84) 120),Z4023⟩⟩,⟨⟨⟨Z291,(R Z4128 u62 62),Z291,Z291⟩,(R (R Z1101 u30 30) u150 150),Z2181,(R u57 Z3117 57)⟩,⟨Z496,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2369,Z3560⟩,⟨(R Z702 u94 94),Z1728,(R u121 Z2532 121),Z3948⟩,⟨Z869,(R u37 Z1911 37),Z2772,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4065,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z938 u3 3) u20 20),Z2022,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z342 7),(R Z4156 u62 62),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),Z2256,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨Z545,Z1447,Z2408,Z3745⟩,⟨Z764,(R Z1787 u3 3),Z2610,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1017 84) u92 92),(R u57 Z2070 57),(R u120 Z2892 120)⟩,⟨(R u1 Z389 1),(R u84 Z1225 84),(R u37 Z2287 37),Z3373⟩,⟨(R (R Z596 u74 74) u92 92),(R u31 Z1568 31),(R (R Z2457 u44 44) u176 176),Z3868⟩,⟨Z791,(R (R Z1844 u44 44) u164 164),Z2650,Z4009⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4108,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1070 u69 69),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z452,(R u121 Z1271 121),Z2347,Z3469⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1666 1) 37),Z2488,Z3928⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),(R u37 Z2712 37),Z4027⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4132,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1123 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3129 u62 62)⟩,⟨Z503,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2373,Z3632⟩,⟨(R u7 Z710 7),Z1735,Z2560,Z3953⟩,⟨Z882,(R u101 Z1932 101),(R u120 Z2783 120),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z892 84),(R u101 Z1939 101),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z328 71),Z4139,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1128 u94 94),Z2214,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R Z519 u3 3),Z1355,Z2379,Z3663⟩,⟨(R u7 Z723 7),Z1753,(R (R Z2567 u58 58) u178 178),Z3961⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z947 84),(R u120 Z2049 120),(R u120 Z2837 120)⟩,⟨(R u71 Z362 71),Z1196,Z2267,Z3322⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1499 u95 95) u125 125),Z2418,Z3756⟩,⟨Z772,Z1817,(R (R Z2619 u59 59) u179 179),Z3979⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4092,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R (R u84 Z1022 84) u92 92),Z2086,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u1 Z401 1),(R u57 Z1239 57),(R u101 Z2311 101),Z3386⟩,⟨Z626,(R u31 Z1577 31),Z2463,Z3906⟩,⟨Z799,Z1867,(R u84 Z2677 84),Z4016⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4115,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1088,Z2145,(R u121 Z3036 121)⟩,⟨Z457,(R u121 Z1280 121),Z2359,Z3505⟩,⟨(R (R Z675 u30 30) u142 142),(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3941⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),(R u101 Z2732 101),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z903 84),(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨Z334,(R Z4145 u62 62),Z334,Z334⟩,(R u7 Z1139 7),Z2220,(R u31 Z3227 31)⟩,⟨Z525,Z1387,Z2385,Z3670⟩,⟨(R u71 Z740 71),Z1758,(R Z2591 u122 122),Z3965⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,(R u120 Z2054 120),Z2847⟩,⟨(R u71 Z366 71),(R u120 (R u84 Z1215 84) 120),(R Z2274 u124 124),Z3327⟩,⟨Z577,(R u31 Z1557 31),Z2430,Z3821⟩,⟨Z776,Z1825,Z2642,Z4002⟩⟩,⟨⟨⟨Z180,(R Z4100 u62 62),Z180,Z180⟩,(R Z1049 u5 5),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨(R Z436 u74 74),(R u57 Z1248 57),Z2329,Z3413⟩,⟨Z635,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2474,Z3914⟩,⟨Z803,(R u37 Z1876 37),(R u120 Z2685 120),Z4020⟩⟩,⟨⟨⟨Z288,Z4121,Z288,Z288⟩,(R (R Z1097 u30 30) u150 150),(R (R Z2168 u74 74) u122 122),(R u121 Z3040 121)⟩,⟨Z461,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2366,Z3545⟩,⟨Z687,Z1723,(R u121 Z2523 121),Z3945⟩,⟨(R u65 Z856 65),(R u37 Z1908 37),(R Z2748 u125 125),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4060,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z915,(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨(R u7 Z339 7),(R Z4151 u62 62),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u31 (R u7 Z1149 7) 31),Z2251,(R (R Z3258 u125 125) u128 128)⟩,⟨Z535,(R Z1391 u92 92),Z2392,Z3701⟩,⟨Z758,Z1763,Z2600,Z3969⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4083,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z999 84),Z2059,(R u120 Z2888 120)⟩,⟨(R u71 Z370 71),(R u120 (R u84 Z1221 84) 120),(R u37 Z2281 37),Z3353⟩,⟨(R (R Z593 u74 74) u92 92),(R u31 Z1562 31),Z2437,Z3854⟩,⟨Z785,(R (R Z1839 u44 44) u164 164),Z2646,Z4006⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4105,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1060,Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z447,(R u121 Z1265 121),Z2340,Z3443⟩,⟨(R Z646 u69 69),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2485 u128 128),Z3922⟩,⟨Z811,(R u101 Z1890 101),Z2700,Z4024⟩⟩,⟨⟨⟨Z293,(R Z4129 u62 62),Z293,Z293⟩,(R (R Z1102 u30 30) u150 150),Z2183,(R u57 Z3118 57)⟩,⟨Z497,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2370,Z3609⟩,⟨(R (R Z703 u74 74) u94 94),Z1729,Z2537,Z3949⟩,⟨Z871,(R u37 Z1913 37),(R (R Z2777 u56 56) u62 62),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z940 u3 3) u20 20),Z2029,(R Z2830 u56 56)⟩,⟨⟨(R u7 Z343 7),Z4157,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),Z2258,(R (R Z3263 u95 95) u125 125)⟩,⟨Z546,Z1490,Z2409,Z3746⟩,⟨Z765,(R Z1788 u3 3),Z2613,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4088,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u84 Z1018 84) u92 92),(R u57 Z2074 57),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u1 Z392 1),(R u120 (R u84 Z1226 84) 120),(R u37 Z2290 37),Z3375⟩,⟨(R Z597 u92 92),(R u31 Z1569 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3896⟩,⟨Z794,Z1855,(R u60 Z2655 60),Z4010⟩⟩,⟨⟨⟨Z189,Z4109,Z189,Z189⟩,(R Z1072 u69 69),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨Z453,(R u121 Z1274 121),(R Z2353 u62 62),Z3488⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3930⟩,⟨(R u1 Z825 1),(R u101 Z1896 101),(R u37 Z2714 37),Z4028⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4133,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1124 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z509,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2374,Z3635⟩,⟨(R u31 (R u7 Z713 7) 31),Z1749,(R (R Z2562 u58 58) u178 178),Z3954⟩,⟨Z883,(R u101 Z1933 101),Z2784,(R Z4048 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
