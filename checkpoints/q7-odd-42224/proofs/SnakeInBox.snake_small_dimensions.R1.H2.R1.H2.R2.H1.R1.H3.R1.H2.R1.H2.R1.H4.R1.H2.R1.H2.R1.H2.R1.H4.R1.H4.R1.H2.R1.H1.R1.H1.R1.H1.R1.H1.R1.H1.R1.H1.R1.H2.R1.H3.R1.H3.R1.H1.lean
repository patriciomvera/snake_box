import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1724043 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16913031292) (lf 286725) (lf 286725)) (lf 468400752277356552) (lf 1827023) (lf 679987)) (node (lf 1695889) (lf 12953460909) (lf 14832853147) (lf 140204511576254)) (node (lf 396334361072549896) (lf 35738356244527) (lf 1013431976446263456) (lf 11543085063)) (node (lf 53330676293661) (lf 11953868503918561476612) (lf 16040960235) (lf 15301640232))) (node (node (node (lf 4630585349) (lf 15436734566) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 5704933395) (lf 1900760)) (node (lf 14027071633) (lf 12550824099) (lf 68725718556749) (lf 3326221)) (node (lf 32437673615379) (lf 96114251522628260181950494) (lf 1876069) (lf 15301927012)) (node (lf 123708011454621) (lf 12027736546106338197510) (lf 16980484331) (lf 138550008840236))) (node (node (node (lf 1122439) (lf 139653278580836) (lf 1122439) (lf 1122439)) (lf 8707709976289488437388) (lf 121510599237829) (lf 16980599019)) (node (lf 1677893637) (lf 855785096552431766) (lf 121510330736797) (lf 3227973)) (node (lf 88521223397525) (lf 140200551833759) (lf 4353927054535982596166) (lf 10201194520)) (node (lf 3020234789) (lf 1794253) (lf 69826438324327) (lf 13087752250))) (node (node (lf 24740957921293) (lf 12819226791) (lf 6510288921) (lf 139105000063196)) (node (lf 1237015) (lf 9224218816401005428890) (lf 1008928926708908190) (lf 3228009)) (node (lf 3468267126628559306774) (lf 869299194305118384) (lf 128108608659657) (lf 116558702215196)) (node (lf 56628003282983) (lf 14832771277) (lf 16040730801) (lf 123158187999296)))) (node (node (node (node (lf 1106053) (lf 1695944) (lf 1106053) (lf 1106053)) (lf 58827831877675) (lf 1513254010252525584) (lf 2056371)) (node (lf 1695919) (lf 1466419) (lf 9224371956933029675162) (lf 3195139)) (node (lf 101715094446217) (lf 35738356211743) (lf 7181475939) (lf 12482723847)) (node (lf 53330676293649) (lf 125908377215173) (lf 9224444023324234498218) (lf 100067101294636))) (node (node (node (lf 13221568645) (lf 17047347326) (lf 13221568645) (lf 13221568645)) (lf 486415151055323148) (lf 14698569875) (lf 15571026104)) (node (lf 3025491222364862709779) (lf 34638307680279) (lf 105181121531399715726917660) (lf 3260687)) (node (lf 102815008792731) (lf 140200686117051) (lf 468429893160960036) (lf 16912539772)) (node (lf 6644129827) (lf 119310502125765) (lf 16980484325) (lf 12214362166))) (node (node (lf 1122313) (lf 7449485359) (lf 990909030104334484) (lf 17114816731)) (node (lf 5704425477) (lf 12416639129) (lf 8265136760400524181660) (lf 3342663)) (node (lf 6936696433977169445004) (lf 1581121) (lf 131407143526567) (lf 125354526933016)) (node (lf 55528088969221) (lf 1794243) (lf 17114718443) (lf 116560715481146))) (node (node (lf 9887797121270329483268) (lf 1450033) (lf 14564368585) (lf 139104060407996)) (node (lf 30238650343447) (lf 139101174472891) (lf 53332690051105) (lf 3211631)) (node (lf 10671579287) (lf 869298094524989600) (lf 1908965) (lf 138548935098396)) (node (lf 127005875298467) (lf 15906480325) (lf 130857723297968) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 15436677222) (lf 1204359) (lf 1204359)) (lf 10994736881380318601250) (lf 15101206729) (lf 137454121795762)) (node (lf 2214731785) (lf 417811) (lf 68725718605909) (lf 3326211)) (node (lf 7969822190145161576596) (lf 34638576148527) (lf 7181459491) (lf 1597575)) (node (lf 123705863954589) (lf 117111747289221) (lf 68726792478765) (lf 13087637548))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 103915460059301) (lf 51133264076869) (lf 8389615707)) (node (lf 14161240211) (lf 531454995955236886) (lf 121510733455517) (lf 3326235)) (node (lf 102815008776339) (lf 140200686117039) (lf 1062977070778040516) (lf 10200875032)) (node (lf 15235063971) (lf 128107668971721) (lf 16980484269) (lf 13893025846))) (node (node (lf 9740061023700435124228) (lf 7449468967) (lf 531476438982475846) (lf 2072701)) (node (lf 86321931657349) (lf 549473243359494186) (lf 8523620447) (lf 3260747)) (node (lf 8117414157133615890572) (lf 4362584096) (lf 1044962122311188646) (lf 10469310492)) (node (lf 94569074278532) (lf 1679437) (lf 17114718383) (lf 138550948364346))) (node (node (lf 95118293049477) (lf 35737416605737) (lf 15101272217) (lf 572024230805094462)) (node (lf 3691241495) (lf 106115557073053) (lf 436899747296051232) (lf 3252619)) (node (lf 14966579351) (lf 811075) (lf 1925227) (lf 12482723880)) (node (lf 26940786663433) (lf 15906480269) (lf 1007735) (lf 14228676692)))) (node (node (node (node (lf 1597603) (lf 14228774996) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 8265082710607389065360) (lf 974951)) (node (lf 14026940557) (lf 3959840803) (lf 68725987057749) (lf 3227913)) (node (lf 1269787) (lf 69823216705567) (lf 15772475619) (lf 14227767303)) (node (lf 106113677893785) (lf 8412634141899923931268) (lf 68726792233005) (lf 116559775957036))) (node (node (node (lf 73735) (lf 138553498501216) (lf 73735) (lf 73735)) (lf 6936768500368374268044) (lf 414377900465750036) (lf 8523833403)) (node (lf 5704425491) (lf 105015777091735) (lf 123709890928797) (lf 3277119)) (node (lf 1286173) (lf 140200551866551) (lf 1062977070777794724) (lf 105563317338136)) (node (lf 15235113123) (lf 8560262142083443769480) (lf 130307497500845) (lf 126456051843126))) (node (node (lf 900799099506311300) (lf 16040468655) (lf 531476438982377494) (lf 68727664902236)) (node (lf 702645114753925252) (lf 7010609527555859234970) (lf 105785658228184424664121374) (lf 3277149)) (node (lf 4228112411) (lf 106115691389105) (lf 57731273498665) (lf 105563585773596)) (node (lf 1368103) (lf 5167947789) (lf 16040960209) (lf 13423345728))) (node (node (lf 9961593105864873607174) (lf 106114751783085) (lf 6241869907) (lf 140204578693311)) (node (lf 18143619768329) (lf 864795044787617948) (lf 123709622460577) (lf 10201653272)) (node (lf 53328528793625) (lf 1859779) (lf 7449960491) (lf 647208)) (node (lf 57727649128457) (lf 778319) (lf 1007715) (lf 15302418532))))) (node (node (node (node (node (lf 548869) (lf 17046683715) (lf 548869) (lf 548869)) (lf 1400875) (lf 1958095) (lf 549504032302579762)) (node (lf 1302663) (lf 11879686289) (lf 14967070931) (lf 140203706269886)) (node (lf 396334361072533512) (lf 35738356244511) (lf 1013430876934635680) (lf 11543830572)) (node (lf 35736342700049) (lf 11953940561512599404548) (lf 15906726115) (lf 15435874344))) (node (node (node (lf 4630618117) (lf 16912449615) (lf 4630618117) (lf 4630618117)) (lf 59926672416811) (lf 679955) (lf 1900728)) (node (lf 14027202705) (lf 12550824083) (lf 51132995575837) (lf 3162383)) (node (lf 10404368998033204142098) (lf 106115691405495) (lf 57731139264581) (lf 15435874311)) (node (lf 106113677861009) (lf 927851487757353094) (lf 15906726061) (lf 139649520484396))) (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 990910679573217476) (lf 16980599003)) (node (lf 46730922074117) (lf 855784546461073558) (lf 139103053717661) (lf 3342661)) (node (lf 88521223397517) (lf 7084410014100092207262) (lf 4353927054535982596134) (lf 13892780056)) (node (lf 55528357437477) (lf 1925325) (lf 13503516619794991923246) (lf 13423296570))) (node (node (lf 24740957888517) (lf 16040452263) (lf 53332287332377) (lf 139105000063164)) (node (lf 17044108140563) (lf 9224227823600260169882) (lf 1144037465621381278) (lf 3309933)) (node (lf 10805829783) (lf 869299194305118368) (lf 1908967) (lf 123155772080156)) (node (lf 56628540153895) (lf 15906513101) (lf 15906709681) (lf 125357211287616)))) (node (node (node (node (lf 1204357) (lf 14228717652) (lf 1204357) (lf 1204357)) (lf 58827831861283) (lf 14027432137) (lf 1859795)) (node (lf 927837191354318982) (lf 450611) (lf 1810525) (lf 3227907)) (node (lf 119309428007061) (lf 69823350956087) (lf 6778806307) (lf 12483354682)) (node (lf 87045020344130017658339344) (lf 117111478853765) (lf 1941613) (lf 102266124582956))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (lf 486415151055273996) (lf 981901281160872082) (lf 2056315)) (node (lf 10134659219) (lf 279253416822489110) (lf 123709890978005) (lf 3293455)) (node (lf 120407194837147) (lf 106115691372719) (lf 486444291670442020) (lf 17046683655)) (node (lf 3615787041520735256611) (lf 119311039013063) (lf 15906676941) (lf 13087719478))) (node (node (lf 22541666164741) (lf 4228243499) (lf 990910679573102740) (lf 17114816699)) (node (lf 86321931657363) (lf 12953526425) (lf 9298154428528259072156) (lf 3162443)) (node (lf 8117288054694580748428) (lf 35738356162593) (lf 127008828350631) (lf 126454038577176)) (node (lf 6778363941) (lf 1925315) (lf 16040943791) (lf 123157785346106))) (node (node (lf 95117487743109) (lf 26941189365801) (lf 14564368537) (lf 2089087)) (node (lf 2080579607) (lf 103916399599773) (lf 436900847076180048) (lf 3285391)) (node (lf 12819095707) (lf 565315) (lf 15638241481) (lf 139648446742556)) (node (lf 819750800901554310) (lf 13758931085) (lf 130857723101360) (lf 1638467)))) (node (node (node (node (lf 1335431) (lf 16913072252) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 123709085524113) (lf 8523800679)) (node (lf 3288473609) (lf 3959873587) (lf 51133398294557) (lf 3350935)) (node (lf 7969822186296669536392) (lf 34638576148511) (lf 15504023779) (lf 1638407)) (node (lf 106113677910169) (lf 125907840311429) (lf 68726792429645) (lf 13423181868))) (node (node (node (lf 13221666949) (lf 139652204838996) (lf 13221666949) (lf 13221666949)) (lf 130303739125925) (lf 414379549934633028) (lf 8389615675)) (node (lf 7748434236364146507923) (lf 531458844581478422) (lf 139103053766813) (lf 3178785)) (node (lf 120409073868947) (lf 140200686117023) (lf 1062977070778040484) (lf 94568200896536)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 15906480301) (lf 116560447045686))) (node (node (lf 110511187370117) (lf 7449600047) (lf 423386748987949078) (lf 68727664902236)) (node (lf 117108525703317) (lf 549473243359494170) (lf 69825498701855) (lf 3293515)) (node (lf 1302559) (lf 35738289045536) (lf 1071984270166769830) (lf 94568469331996)) (node (lf 125355869642914) (lf 6241787981) (lf 140203773452463) (lf 139650460008506))) (node (node (lf 112710479093893) (lf 26941055115281) (lf 14564270233) (lf 572024230804963390)) (node (lf 711652314142883974) (lf 139101174472877) (lf 123710025179297) (lf 3187075)) (node (lf 14966841503) (lf 1614019) (lf 7449976939) (lf 12885426216)) (node (lf 57727649128487) (lf 8707854109071898083468) (lf 974947) (lf 15033172035)))) (node (node (node (node (lf 873787397950718084) (lf 15033172047) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 1728595) (lf 7986798647)) (node (lf 10805715081) (lf 12550856883) (lf 53332555767837) (lf 3178765)) (node (lf 32437673631771) (lf 69823216672815) (lf 15504007331) (lf 14228185172)) (node (lf 123705863938201) (lf 8412670170696942895236) (lf 13429720636300764741676) (lf 123156845821996))) (node (node (node (lf 188423) (lf 139653010145376) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 414379549934518292) (lf 8255266875)) (node (lf 15944596496389) (lf 855785096552530086) (lf 139103322218701) (lf 3350935)) (node (lf 51129505521677) (lf 140200551866543) (lf 1892455) (lf 10201096216)) (node (lf 8338730055520019054755) (lf 630851) (lf 139104127393965) (lf 138550679928886))) (node (node (lf 900803497552822404) (lf 11745452199) (lf 1777753) (lf 8389492828)) (node (lf 954848893111279762) (lf 9224227824150620029098) (lf 140202833862875) (lf 3342685)) (node (lf 4228112407) (lf 106115691389089) (lf 197919140266084) (lf 13087506460)) (node (lf 30239321546787) (lf 7315628109) (lf 16040960177) (lf 12885549120))) (node (node (lf 1187975) (lf 11879702701) (lf 6241869851) (lf 140203773386943)) (node (lf 48930482233353) (lf 1135012671898615964) (lf 1013431976714764496) (lf 10470088732)) (node (lf 53330676293663) (lf 1613893) (lf 7181459499) (lf 1695784)) (node (lf 216195324652584968) (lf 909391) (lf 1007699) (lf 15435874371))))) (node (node (node (node (node (lf 548899) (lf 17047249022) (lf 548899) (lf 548899)) (lf 32438747504683) (lf 1712209) (lf 2056419)) (node (lf 1433735) (lf 12953460881) (lf 14967070875) (lf 3162371)) (node (lf 119309428007063) (lf 69823350956091) (lf 1859683) (lf 12214255623)) (node (lf 53328528744465) (lf 117111747322053) (lf 15906726059) (lf 16912449576))) (node (node (node (lf 10000343173) (lf 16913129596) (lf 10000343173) (lf 10000343173)) (lf 216197523944275980) (lf 14698586323) (lf 1769656)) (node (lf 7674638256168252833928) (lf 837769598262853778) (lf 68725718556701) (lf 3211535)) (node (lf 10404369013426501148690) (lf 106115691405487) (lf 59930162520133) (lf 15436144742)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 130307900350637) (lf 102266795671606))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 990910679573217428) (lf 16980598971)) (node (lf 5704458261) (lf 106115288719513) (lf 139103053652125) (lf 3211591)) (node (lf 121506840682651) (lf 9371810785588483047582) (lf 4353900032388126785574) (lf 116558433779736)) (node (lf 2751766533) (lf 1794255) (lf 13503584176538449985582) (lf 12482895930))) (node (node (lf 42334217805837) (lf 16040583343) (lf 123709622493385) (lf 139104999932092)) (node (lf 30238247673875) (lf 106115557187757) (lf 1144036915530023070) (lf 3342701)) (node (lf 12819112095) (lf 869299194305052832) (lf 15638257865) (lf 125354795368476)) (node (lf 56628540137507) (lf 14027432077) (lf 15638077617) (lf 126456722931776)))) (node (node (node (node (lf 1335429) (lf 15034024032) (lf 1335429) (lf 1335429)) (lf 10994736874783114616866) (lf 15101206733) (lf 1859763)) (node (lf 1187857) (lf 483379) (lf 53332555817045) (lf 3252619)) (node (lf 101715631349897) (lf 69823350956079) (lf 7181492323) (lf 12885426183)) (node (lf 87046201075363972919820304) (lf 125907571875973) (lf 68726792478821) (lf 105564659515436))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 97318390292645) (lf 1744981) (lf 8523849851)) (node (lf 10403094675) (lf 531458844581576742) (lf 139103322218715) (lf 3326223)) (node (lf 102814874558611) (lf 106115691372703) (lf 486445941139210276) (lf 17046757502)) (node (lf 11208532131) (lf 128107668906183) (lf 15906676909) (lf 13423263798))) (node (node (lf 22541666230281) (lf 7449468971) (lf 6376022039) (lf 16846250171)) (node (lf 117108257235091) (lf 105565532897432) (lf 1826911) (lf 3195211)) (node (lf 8117414157133615939732) (lf 35738289045536) (lf 1071984270166999238) (lf 138548666662936)) (node (lf 125905692565667) (lf 1925339) (lf 17114718439) (lf 125356808634426))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 15101272265) (lf 69827243663423)) (node (lf 3691192343) (lf 139100906021037) (lf 436900847076180000) (lf 3309935)) (node (lf 14966579355) (lf 581699) (lf 15638241481) (lf 11543085096)) (node (lf 1035923583015338118) (lf 15906611405) (lf 130857454665904) (lf 1638595)))) (node (node (node (node (lf 1335443) (lf 17047289982) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 14027399313) (lf 1040503)) (node (lf 5436088337) (lf 3691405347) (lf 68725718605853) (lf 3178761)) (node (lf 7969822190145161576584) (lf 69823216705591) (lf 15772459235) (lf 1638535)) (node (lf 123708011454623) (lf 125908377182341) (lf 68726792429613) (lf 11543371820))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 103915728511141) (lf 414379549934632980) (lf 8523833451)) (node (lf 1220629) (lf 105015777091763) (lf 123709890928845) (lf 3195179)) (node (lf 981871590655615122) (lf 105015911309487) (lf 1044961022799544484) (lf 100065759117336)) (node (lf 12013854883) (lf 8560226109437932765320) (lf 139104127590605) (lf 123157516910646))) (node (node (lf 110511187435657) (lf 4058562945784431853606) (lf 531476438982475798) (lf 8389607532)) (node (lf 117108257235077) (lf 549471593488007194) (lf 8523604059) (lf 3342667)) (node (lf 4228128799) (lf 4362469408) (lf 1071983720075411622) (lf 100066027552796)) (node (lf 125355399856260) (lf 6241755205) (lf 9372022478413690945710) (lf 12885450816))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 1008925627771322520) (lf 572024230268092478)) (node (lf 819742003734659206) (lf 139101174472861) (lf 123709890961617) (lf 3219847)) (node (lf 1318945) (lf 1630403) (lf 7315742819) (lf 1597480)) (node (lf 57727112241161) (lf 663631) (lf 974931) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 15302516836) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 696403) (lf 974903)) (node (lf 11879456905) (lf 12282388643) (lf 68725987057741) (lf 3195149)) (node (lf 32437539397651) (lf 69823216672799) (lf 15772442787) (lf 15033171975)) (node (lf 106113677893777) (lf 8412670172895966150788) (lf 13429788191944845393964) (lf 125355869110316))) (node (node (node (lf 319495) (lf 126459138850916) (lf 319495) (lf 319495)) (lf 8707709976289488486540) (lf 121510599237843) (lf 8255135803)) (node (lf 1946361877) (lf 855785096552530070) (lf 139103322218653) (lf 3178821)) (node (lf 414348759850500116) (lf 140200551866527) (lf 57731273252903) (lf 13087473688)) (node (lf 1351717) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 139650191573046))) (node (node (lf 900803498022609030) (lf 12819226795) (lf 6510288981) (lf 139105067180221)) (node (lf 954846693886673028) (lf 9224227824150620029082) (lf 140202833862815) (lf 3318163)) (node (lf 6375596055) (lf 106115557171377) (lf 15638257893) (lf 13423050780)) (node (lf 56627600613411) (lf 7315496973) (lf 16040927441) (lf 13893107776))) (node (node (lf 1302673) (lf 12953460911) (lf 14967087323) (lf 140204511707358)) (node (lf 396334361072549908) (lf 1564735) (lf 1013431976714764448) (lf 327687)) (node (lf 35736342732825) (lf 55531042086981) (lf 8255266859) (lf 14227767336)) (node (lf 468400752277372964) (lf 1712335) (lf 1007667) (lf 15436636262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1638479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 53331750395921) (lf 2056403)) (node (lf 1433759) (lf 864788446912544912) (lf 14698569883) (lf 3187075)) (node (lf 101715631349909) (lf 35738356211759) (lf 6913040483) (lf 12214919222)) (node (lf 53330676293657) (lf 125907840344261) (lf 16040943787) (lf 17046683688))) (node (node (node (lf 11074084997) (lf 17046683727) (lf 11074084997) (lf 11074084997)) (lf 486415151055323172) (lf 14295916691) (lf 15571026104)) (node (lf 1812127763) (lf 1499191) (lf 105180088500219139439820828) (lf 3244303)) (node (lf 87421711769747) (lf 106115691405471) (lf 486445941139456036) (lf 16912449543)) (node (lf 123708011454609) (lf 1035941177349128326) (lf 139104127639725) (lf 105565330604086))) (node (node (node (lf 1630343) (lf 139654889193596) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 972894631594852500) (lf 17114816747)) (node (lf 5704491029) (lf 12953526455) (lf 9298167940976811344076) (lf 3227975)) (node (lf 86322065875085) (lf 9371806279240076607646) (lf 4353927053985891008550) (lf 123155503644696)) (node (lf 6778331173) (lf 1925327) (lf 16040943847) (lf 13893058618))) (node (node (lf 9887797112474236461060) (lf 8781505959783715651750) (lf 15101272277) (lf 1139548160517701820)) (node (lf 1677910035) (lf 106115557187741) (lf 1843297) (lf 3162479)) (node (lf 14966595743) (lf 869299194036617376) (lf 15638257865) (lf 126454307012636)) (node (lf 127005338427555) (lf 14832738501) (lf 130857723298000) (lf 138551351017536)))) (node (node (node (node (lf 1597573) (lf 15302459492) (lf 1597573) (lf 1597573)) (lf 10994736881380318609451) (lf 14027432081) (lf 1728691)) (node (lf 1140957193) (lf 417827) (lf 68725987057755) (lf 3285391)) (node (lf 7969714099905612644488) (lf 69823350956063) (lf 6913024035) (lf 12886007872)) (node (lf 106113677910173) (lf 125908377247941) (lf 59930565189677) (lf 11543273516))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 103915728511147) (lf 51132995625029) (lf 8389615723)) (node (lf 10403111059) (lf 531458844581576726) (lf 139103053766869) (lf 3277083)) (node (lf 120409073885339) (lf 140200686117047) (lf 130307497681093) (lf 85772107743256)) (node (lf 11476967587) (lf 119311039013061) (lf 16980484301) (lf 12214460470))) (node (node (lf 9739988966106397196292) (lf 4228243495) (lf 5570617367) (lf 16846119099)) (node (lf 117108525670547) (lf 1531963) (lf 69825498701915) (lf 3244363)) (node (lf 8117414157133615939724) (lf 4362584112) (lf 1071984270166999206) (lf 139648178307096)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 16040911023) (lf 126456320278586))) (node (node (lf 112710479126669) (lf 35737416622121) (lf 123709622395033) (lf 572024230805094494)) (node (lf 3691175955) (lf 139100906021021) (lf 436900846807679008) (lf 3342703)) (node (lf 12819095703) (lf 680003) (lf 1908937) (lf 12214255656)) (node (lf 1035927981061849222) (lf 14832738445) (lf 129757943038128) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 14227767375) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 15101206673) (lf 8523800631)) (node (lf 11879456909) (lf 3691405331) (lf 53332555767885) (lf 3211529)) (node (lf 7969822190145161560200) (lf 69823216705583) (lf 15369789603) (lf 1695879)) (node (lf 88521223381137) (lf 7822338331541218279556) (lf 59930162339885) (lf 13892943916))) (node (node (node (lf 7231862348606289805445) (lf 126458870415456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739076749) (lf 396363501956268052) (lf 8523833435)) (node (lf 1677893651) (lf 105015777091751) (lf 139103322218709) (lf 3211583)) (node (lf 981886983952621714) (lf 105015911309471) (lf 1062975421309026468) (lf 102264782405656)) (node (lf 15235080355) (lf 8560262138234951729288) (lf 139104127590573) (lf 125356540198966))) (node (node (lf 684626317392527492) (lf 12819243183) (lf 531473140044840982) (lf 8389607516)) (node (lf 117108525670533) (lf 105015911211163) (lf 6376087583) (lf 3342673)) (node (lf 2080595991) (lf 106115691421881) (lf 1908841) (lf 102265050841116)) (node (lf 125355869642884) (lf 7315497029) (lf 16040960233) (lf 13087801408))) (node (node (lf 918828891648401540) (lf 35737416572945) (lf 1794139) (lf 572022031244836926)) (node (lf 1253401) (lf 139100905906333) (lf 123709890961569) (lf 10200743943)) (node (lf 35736342749209) (lf 1728707) (lf 7315742763) (lf 1638440)) (node (lf 26940786647049) (lf 647239) (lf 974899) (lf 15301640259)))) (node (node (node (node (lf 872488965) (lf 15435874383) (lf 872488965) (lf 872488965)) (lf 1053944579064422562) (lf 6107603027) (lf 15638143161)) (node (lf 11879587985) (lf 12282388627) (lf 68725987057693) (lf 3244301)) (node (lf 50031738724379) (lf 96114251527134608588390430) (lf 8634112179769926238370) (lf 15033491552)) (node (lf 123705863938193) (lf 1630279) (lf 15906726117) (lf 126455380754476))) (node (node (node (lf 581639) (lf 138553766936676) (lf 581639) (lf 581639)) (lf 8707709974640019669132) (lf 119311307530437) (lf 17114833147)) (node (lf 46731190542357) (lf 828762948696850582) (lf 139103053717709) (lf 3195205)) (node (lf 414348759850450956) (lf 140200551833775) (lf 61029808365607) (lf 13423018008)) (node (lf 2751766563) (lf 1679555) (lf 1957999) (lf 105565599039546))) (node (node (lf 1155085) (lf 16040452267) (lf 5973385241) (lf 139104127525053)) (node (lf 954848893111279748) (lf 9224227824150619963546) (lf 140202699612319) (lf 3342687)) (node (lf 6375858207) (lf 106115557171361) (lf 15638257893) (lf 13892812828)) (node (lf 30239724216359) (lf 14027432133) (lf 16040927409) (lf 116561118134336))) (node (node (lf 1433745) (lf 106114751766673) (lf 16846135515) (lf 140204511707326)) (node (lf 396330512580509704) (lf 35738356244535) (lf 1013431976714698912) (lf 1105960)) (node (lf 53328528777241) (lf 55531042021381) (lf 4501501009324950700074) (lf 15033172008)) (node (lf 468396903785332744) (lf 1695943) (lf 811091) (lf 16912449603))))))
set_option maxRecDepth 524288 in
private def p1724043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb4195808a92ff072c0e0878092fb0114023855292f70dcc1ba83b292f30cfc1a0808a90a70f0c429497788060ff42f64975883a115a2b5c56b0a611c2e385808a92e7144c28a85d48b0f161c10e49718c5a19ca4b7c06d032e0542342c6f30d0a001a360c6f10d8125b607680fe8d331bc434c496b8b9a15324b4c609056a19fa4b3c61d0f7925963198963893e195a4b0c0bd02051b5636a83bc92bf118c062810292bb0764161495b85160ac24acc4990869255e2b7846d0c5125562fd843492a703a4072869e92a309fc13c808a91c3119c31246a58d4a01e2431c63f027e20cc402882911c2218c1c2881490c718fc4028829027e20cc32088630c0e110c2348814929f0bfc4a6c0ed0c3a0aba4a5c3df0bdd21ce16588729293181c28183df0885251e2b38620928b11cc3124943881617ba367c6cf077925060be8350827f18fc402882911c216bc09f492f89d203f2495c0c51093118c0c380fc827f18fc09f87e90c822014414892b108224bc06380c50ed61d3c424866905ee1e8c0e5881508e6189431087870592159c13887bd122a2112497c63f027e1fa43208805105224bc3b588490cd20bdc3d18933076220ec40a84730e9e24fe0c3893d8f0e24ee1388354927317fc21b492f8c7e24bc41d8937876224ce4728814925f126c40a856f10f6188209fc63f0c82201441488e1125e1dac06389330e9e04fc24584bb127220ea09fc63f0c82201441488e1125e1dac06389330e9e19a409f835f126e20ec24d893988c6217249bc3b1126b1034281413f8c4a188c09f883b076311b440a413f88b6126c0bf843b027e0dec02f83f307622052499c2cb0c4a24c62398814925f2124496c2f50cd124ae31f88051052238430285690a620e1c40a492988da249e2b68620924b15a42994923859211c43124921818a10da48fc5bb0cd11b4636c868f877a1a3c368424180ea090248ec1df06220ab242cc6050a2a2164330491b8cb217e42934919807600f415849178a4e17e432a49158ab2244e0f181fc91bf237c33183e711c11ae62b4862283af0a6c19182dc83a7074c00681d6864301e419086a90dd61ae2488c5c9121f16842f3490d8b8e14642a6490b89b619f2484c59f120f1454298490581aa111a481c6050cfd240631f88c891ff0a1413e808a8d97105404546878d0e1b2c1de48fd8c5a195246fc6690cca16842d788de8cef107422a46758cee17c433a48fb8c720b422fec5f70bfa19ca0cdc19903361f8247cc617062a0aba47bc335011623d6094833705b90cd6109833491e70b2c31248f1871214c2477c41f092210e2476c6cd07790cd619a82da86770cec19e808a91d716a43f148e9842a0b8245cc3251171234e268867282cb0b74170816511a5239e1778664842308941158577042123962b7862091c718fc33248e18c82237e32183ce91bb130c46dc2f50cc911be208846f0a05236619883330115044e235811291af141c29448d588b622c2089c0d30225234e12e808a91a3144c29848cf86820af2466c3e907ce1982465c46d0c4123262e6867e918f18fc33048c585fe0d32461c64b05c5230631688bf8b2a195245ec6330cad189e234862691770cbc33f43b786e60dd41db48b9864e022a45bc25702ca022a45ac5b10cc522ce1dc83b707be0e72458c41d086d22be2e6874e915b129432c48ab8b6e198a35ac6f50d691fc63f8801a91531c6c40c808a914f104428147c18f821c2c00d48a58c7e19f229fc53f0ce1228e2af8620914305b409a489f80f20ef435286f50d992276305843f0a69226e25c8444913315a431048978986199244ac55f0c45224e235862691231914308488f89a213b2446c4250c21222e2ec84fe9113162c32a48878f5a221614588808d2b0b2c311405180f2014435186f30d291ab603682408d2701e434986ac80d301a43d6867d0b9a204444286809103186c440487f8ad221fa442c2fd1107186c3bb828b1103078c156487f8b5a14ca43ec50703c6150a43bc28b055901a603488130cfa1c5440485d10d020bf4197833906821f643e1808b0c6621dc32b487b88b6217210fc241047a06bc10f4879830e0d4243bc351091605d4438880d030e126439f880b10eb0b24439c46b0c4921c620b84fe885310a4308486f8a0e21b60e1852690cb09c41a6469f800e01e434486f50d4901a634088650cfa173440885c90ba216fc40487ed10da175c2b486630cc2203c3bb848b10922164431880d00d2202a346c28d05161f0c19c87ac80d31d7406381c70a0e149c29483d706fe01a42a185f50c3610d43d6845b08c61894164873e80d31d7438a88090fd61c4c0f181dd0f5a0cbc19c834110b61f643e1808b04420604046813f027a01a408e869f0d17001c346868a90db219433e85cd102220243f685c90c42116c436866109162124431875d10be202a436c58b0b6216a43c9880f039621ae283852690cb19f42e688110b9221942d4880f10d315643bb4867851603b415748658aae188433087ed1012218c40588490eba122c4304863895e12fc1e7486188b6217e063885d883a10d242dc32f06720be242cc4ad09760f3a42bc007077a1a2c37886ce90ab12dc3304853879a132a428c6330ca9213e17582d7047921360cf819101150f2e1e5801a90971874076846108ad212625984c5079d) (ReplayFast.packedGroup 6 0x17a2072c94f04e61efc3e4873713a21e2c14580c50382276417e89d713a21e2c3e287090f8e185c18e831b0bc60bd43ab80e50f96049433086410c8604ec20689d309fd04ee00787c0824b162c09d40e588c61be40bf849b0d5203f4276813d0d5e039426781248bc70bf4334866506ca181407682b103b2078c3e785e30bb6153a2b3c5670a9d2766145894c93a30bcc4dd49c985e627224e3c4cf09a6227a37cc04d030a040a139c94f0df2274417e831510c619842c582730fbe20cc4e387990cfe16a42e6882d10de20ba139c31510c619842c5866505fa0a4c062827305e627740e089d90277187422f80ed02760ac407f81f10455277e103850f0355276617a858b10c616a43b2886f13b104ee22f841d01da10d409d80fc93bb27543d14273854e0b343f4867f0bae188a030c27300c208aa4edc9a1106d27663b589d90ecd271e40c82f3136b271c4da49d1852625324e5c7970b5e270e00789c2937f005c37349b3884210d2457c019002e003c37d475b8cca190c33485bb0b4e1f744e380190eb51be639c89bf0e661d1437c82fd062a1d3c09f86610cfe162c2e685a90e9621bc3a446f98e8a0a4c440874b13961be44e887471342158c23683a30c3a107443b81d9136622bc2a949d1852622043a589d10e9e04fc4ecc5630b9a188c1ab867e93a3185c31c88d293971994302862b10c6185c33888770b7e07642b1854e937f1d0c17989be929f0a2c4e5874d129e1f424e5c9cb0f921cdc4e8878b04e20d3c17e830b13af1f4c09f89d58d02274e266871a93a326ec17b875702fa0d4418589cf827e16c433049bb8f8e26ea4e6c9c10e65272e1538349059a0a2c4a782ff05162204376c9c50e9501e603c86ed0b8526ee4e389ba937f271c4df49c98b6219a24e3c6650cd2190432185bb001d27162b186229387005c00c86ba938309c41a749bf8cca19a432086430b7626f600c80170e2126ee33286690c82190c2dd87c18032005c3e049b98032005c37849b7859a18924dac6650cd2190432185bb0f5700643d549b38c7219c42df85551363141430148f783be23da4d7c94d135b1c6c17e84cd0d0123de0ed88f69357070c48a49a98b16149a4d3c55f0a2614d429983e9072d26862b18620931f185c156497b82d202bc07a49778c0e11124b9c4170bdd1ab617586ac8dbf1a4c36f4903842a1ba400c48ed85461204260812d002e193416e48df8c9e1222461c5150c21201614d833911850a4615182a107910a3e14782910d150cde1f683e9089109fe094833705b109e6172827904fe1fe2400c5090c051ff628586028ff322e4045812905b11fd615082e08fe3183c22447ed85160aba099c13307911f5e40c8215042e003c3d5c0170de91e461b984488eeb08f411c85a30b5a006400781d48eb7005c37d473d85d6237a38dc61d12e5006e38f801a8e2f1ca43c847118df21cf2381c7070ee91bee387875a8deb1c6c3f846f38e4a1bd2378c6fb0de51b9e39086f08dc31cb437346dd8dfe1b8235dc7030db90f3e38a86ba874b1c5c1e7437587fe0dd21d1c3ff07450e861ff83a486db0fdc1b683a0879f1c441e7401980320f3a007c00f079d005e00b83ce80371fd400d47919002006a39ec73d00351dd63d5801a8eb71f5c00d46f58ffa006a379c75b00351bc63fc801a8dcf201400d46e18eea006a36ec79100351aee3f6801a87930f2400d437786ee006a1dfc3bf00350dce1b9801a86f30de400d40078d76001a358c6bb0d611a8635d86a0877b1b741de40798dba01e2369c6f10dc11b1e37886c68d7f1bd447646898dea1a22355c6f50d7d1a7637a869c8d471bcc35146a78de61b9a1dec6d3077901e635580788d471a8c03c46918d4e01e2003c691000d23e647c890292a725dc4bd48f78076254a46fc29b11ed1b361fd86cc91670dcc46f43b7876e22ca437c55910dd014601c805092e7117c4d04949896a252242cc37910b123e6140898e866b0a6c19a45c5852623e2204c3fb0b890fd61fa840887070dac1c145c387f6170a26cc3f909b10e061b58380809f00e402743a1807e0e8228fc40312e50e5e1b9839680b3010402c40578082015a02ec04100b910661fe841881e7010c07940f5808603d20f6c04503d907ae02281ea88570ddc215439986e60e621cdc373073513961bc851e89c7100427244e1880213821d3c40109c50dd61ba83a687470dd41d145d5880617520f7c04503dd0e961ba83a480b7010402d458784be161a4d2c32f06cd268e4aa86569343107407684548d531aa403c499f894a195a344c689000d22de04f88b684f70a0c13d808a933b085416d46e98c9a0b6a366c3bd0b861b3437a86e885af0b5c11c447f88fe11f4340499b87da0fbc11e499980860114161470b8f8e1c2a4cac29b05d626524cbc29b132b193410b82da9327172433f498d8e62071c3a443e187c20fb42f5490385ce2634325832905ce09f447f812905b20b7415085870cfd1ace3598078831701e40c586b38d461bcc35946eb8b7e17a21a3c07f00fa0d1a354c6eb0d510b7e2e6890312d50b6616f860905b126460e3879c890311fc24082dc930b1f2c26887d292f725ec4c2439d86e60e724c7c2e5131b0ca41b2498b8aca17342f6498988060ffc2a949878c5a195a4c2c5ed0bde0fb42c083ce93070f9c1f083b29303)) (q (ReplayFast.packedGroup 6 0x129e36884a6940b0cbc15e4a0382ae0b4a48cc9190e0928064f68867113d23de15688f7055d27fe02581c9040127f62fd863b0c7a0f5436a49b580e200da2cec37d0b390c4e18982ae904b209400c800f002e1c5a111c81904451d0e32186410e86003c4da49bf8b5226fa4fdc5af0eb526fe40e85af0032003c4df49f58b521e723b2c5a90ec9257617e895c937b01340c18102936b1d0c32086431379252e0c0835092870f543474267860a2702080c03b007204020f7c1ef04cd1ff61bb83790c211a1e36a8687000e1af414c87fd07050f5621a83d5086d1a3e34786d90951219e1b7836b086d1ace35186a50d7a1a242108435086e0f541c1418d8d6606323d5c3fb07f219ba3bcc36f06e2180a054c0a90ef21e1236ec77b0db91de63b8877d0ef21dbc14987310f561e1c09f89ae8f570c5430b88670e611de63b8877d0e621eac3b987790eed232627384748dbb003c00c80170db91de606287790ade188422d846d0efe10740c38849086e0d544af835101d60084049830100a11eae3ee80e58ade1dda054c0e501521eec418874d0fa21c043f388130ade1884062828d10461ffc393845b08da20e420e81870ac2212437c8437086a0d5408180eb01ce125c137804b03e207dc35286ab0d121afc1c1850b0f1f082c0d54701902615ae2b787dc8ac3107c24684348a5b0e1c2b54179870e158429840a981ca02a43d981790fbe1f74291c56f101505e63e48745103205e43cc827113820d5417e8305030e218c419882b0cc21a042d085af09b6088e00787aa82f320644da85b105ee19843b0886301f70c144a040a981ca232407d870102f227a40548569132102a64d4856f0ad202a4134828d0aae1e4c40787ad0ac60b1c4088367134a141c17e88150a4e088c47d40a9851a155c10081fd0072012c02681d90f26203c3d688070fd6158c16388110a0e14a4293837d0b1619a433082f50c1218ac431875d0576184c17e860305a2107c05441798e0203144e781c1129605e43ee87a90e0a1ebc3d287b713c60bd445787550a461e3c2c5806100ca250c293852d0bf21424285837d0d9e0dfc146868b0152047416a49438ab207e43dc89a108b611b4081817f0f691e3e3ee89e30cc21904311878f06ba250a032c1c100c208ac113806500c602a2291c41f0926273421a87b508b6229a0bcc1c1018a1c343ea87db0f7e1f8c1468621115e116c23687e10df210744e68921086a0dfc1be848d13ea27ac13585230a4e142428586cf0daa1a2c34980e702f203f2291c26b0df20a340e081f903e6148c08180ff02f2039c348868b040e06aa4fac58b0a4a198431588630c2a180a4f5c22b044e019c10486870d35252e4f587dd13c616a433086050c82188c298878f06ba252a4f5c5a90cd2198417c86050c82190c29985310f1e00d41f583df03a2179c2f7801504b20a1c06e807d026e052a380c701139227a62b787d8865b0b1c1b48363065a2542071c9f7106d02a6062828d040e081410486cf0daa1a2c3498421023a038c05449cf8f1a1f743c448af8fb21eb43eec2c70c451e3e321862313a20b1c3adc7dd115d1c0638082f705e61d6431087d908da27dc3f047018cd21d6c33285a70b76190c31182c713a103ee380878f01f609c44e1c56f0f2503ee2b489910aae0d5410081fd069e05dc0c1817d01f6093c4e183051351270e09f86610b1615bc4f5478f8f1e16c433088630f2a26a62b787c28f2b0c141a8478f82fa16c433482f70ade1d72380c0c5138627a4134827704e209bc4e7878b13221e743c787950e0218843c9846d0f36061c4af884913ba012c0fc80eb01ce04fc35286890cc2142c4d449cf93ea273c3e385b10cc217bc3208643027627e620587c2939f0d4418289ce93ef10744e649f582fa16c4334866105ee190432189d30ebe17bc20689b9801e26e24f4c9c306aa061c0bb818302fa27a43e589f38c4227c623687c293d30d3c1828301027e19842c585b11322188422d89f108da1c7440d879b0d4a08ac20e89e893e3162c310845b13d526460e08990938727c41348271138616dc33086050c82190c29889f30f8e252c09d49c38f2e16a42f786610c0a1904321853107be270a4f9c5b70cd2198417b86050c82190c4318533060a073c0e6835112821bc44e9875f002e10342f749f186aa061c4f887c70f9616a4310885908b614c41bd841d124127c61a78305027e27be2d4866093db00ec01c80fe93d71c4c40387930d4a10740e0822b13d31a741ecc92100460f6403349e7861a0c3c34849e58a0e156429349e38cd2278633285a10b5e190c4e849dd8c720c1422b49d781c203fa4e9c18702fa1d8a4e8c7b10032003c00b8702939b118c05f849b0869234e31c845691931cdc39a88d30e922634464894f8e7224be16387c10c45232620e828d11921d2c30c85590a0e149c301858b0c561982464c563119227341a785b104d219842f4862b10c616fc30a867091930bf4182874f027e2322469c41d0ad216a431086230cd2198422d82c70c0a218c39c8531060a0dec4e682f70e5e031c21b47c18ade1cfa3abc48d092e1b5222bc61511a5039607288310e4e208c3a687d1018a117c20e831181da1874149894d0562115c07f83130622078c02685e38d221b1c1b6427381da1074231871b125e10d2092c5ad0ad2) (ReplayFast.packedGroup 6 0x12644c3468786d61a1a359c8670d651c2617887088d3f00f434f47718c3a1dc214bc03b052d0086064802089af0fe426b4a258c2e28924e3c3f9138d29361b58a9e94370034526499d85d626723fcc2e70ff1240e1508902813715bc04d43a1808e0e824efc63114350a6614c89de824b0a0409241798a2605e2296c5ab0a59272e2d889ca93eb16a454b47c78b6227d209dc7c702752a9e3268aa686eb011c1ba406b9052003c0354add836607b256dc4a508692b6623e84e28467085c17042318b4e198a116c0ed08c228f2035c8290032005c370402780d6002c01a8027046208b411982dd014a0fcc0a2813487470b9406f41d7864619140eb42bd808e0e8a0ebc2e90536075c05782bc95af0bd426286688dd7162c3754ad58bd217b41f180a108312ae62f78ab90bd92b4e32583390cfd2b461b4836106622a42567c043008a0b02566c75505e21e22565c5f10ca92b260b984e08aff082c2bf416980920ed2057c0af02d12b1e1f485ee958b060424d84ec958718cc06f4ac1891619921cec3e907392afe1988abd8ba219fa55dc403080219f255cc5810ba92ade55b845f08c220aa55bc74508ba1d1a2aac6a90d5e227c091863b05a505a60b480f2875b153c1d68554956b136c559c6490d012ac602c8114822304440128114955f00a41ce4aad894a284a0eac00b002a07524dcc0c7017a1d124b1c62d12c51d7e3af89b8955729b44f74aa9851a18cc1694aa78c8a193c4124aa584ba09840dd48a78032229a551c017001e0362550c78903821dba453c017001e0e9415287fc88cb11944534a738c5e163432a4495892a29ca54fc6850d7a0e0254ec5d3066219fa54dc44306f614a254cc5b105f12a5e2ae88d0952b13142d78666952306745484a938b8e14642a74a91831e022a547c14d02920fbc03b46cb93161b2c546c5cd0cfa05cc33f45f98bf21962545c62f0b221952544c45f01da031407f4a87891e127435f469f83be076c34f4a5f818a117c52f4a85850216b429885330bde073c1ef839695070dec2214a818ac629f2425c41d1095026e236841107660ee4014805701360274358850108fa254a53fc2cd0c4529f62e682df12d6154c28d826103d529ee248889e852b0a541584a7983c629de185861710ed29d630b855103b221da539c6310cad13a630b862d0cae13a44b84a37869e0d5451b83070312227a538c27703120d523e1c5bf143d037e06f87c90f86296623488e493e3061c1aa48cf865e23fc2ef860991761a0c3048171119d26a6341864909c11c260ce818f1302296206fc9a90e12037c39b47099352116c38487d1134612644f887ca94df0dec45849a3818a268a4d4c9a90c4129b6245843494d70c34187889e94d315cc50f4a5f883a2562518c41d146107fe0e381fe919715bc4654a5d8a0e21b252cc95106c1293628b85350a6616d41cb49f394b214c234dc18709dd18de351869b00cd18d631a8636930b107422846378c6e227a482c4510bfe15023e6c5190c211f1625784448f170e2c482477181da11844a6860108a91c2638489a90c451c2652687bf13e61f2c52e8737030e1c243e2877114be0a9c4c288630f8615bc310845b08d21f2406289f913de19843e6858b0b62071c3c58271109226f4113834d14c303ac523c24b064127e60628a46930b1dc44fc87cf1342116c2b18a4d0f7e27cc3e5866b14ba1cdc0c3835504d209c43c589850b6217bc20284ee93f31f1c53086430c8204ec4d485af0a7619ac4fc8a6494cf15a429883df14cb17bc2f382590ba9298653087708a3f17bc2f382590a3d298652687bf13e61f2c3358a5d0e6e061c4c2846114c20d52531c58b13cb071c4f24a61949a1efc4f987cb14ba1cdc0c382710f1616c4330848b09d9297e52682cd14bb1f0c528c56f14a1296e2a881ad1439296601a839694af0e0c00386c294ab06041aa4a5388d2251a528c4730c4126ee4dd878a949b26a452640df88e61f0a06dc0db0016037a527c6410cc5293631182cb0e6e18843ee87a5149a1f2423487c2949b27cc06282730f95292e07682b0949303141394a478916284a522c4670c4126ae13889aa93e726a44f94939818a24e20b3c4fb02ce138a21cc4390bfe14a2521c4710c4129060ba80a8947f18fc3084a3d82fe03f2459c5a90cc622cc30285309477218c4f74a398f4a18cc3dd4a37861228d60bd83509467118c518c0c512b128be0c3895e84c70984131867e9453096c5144a2d8182040c010c021086d2676515871705422672515c2a3025a0b72514c1b304390e8631085630ade0e82513c2c70c492896145830b055d24e649c81c70a5124d60198398923b12d449a41b5836a07aa05dc04b0176040a2c7c58f1239135e36784d70d210a5e07580e70d3d0a5614a82970d11288e30d81e30a89288614082f106c9287e30a84d10cdd21b62ca886c943b15442a6826303d51ac6208846d0a05029e16980a705a20b4c2bb81230d621b5250dc4910cad286624c8652942f031421a4a158f360bc43b148b188be22c2509c45f10b9284618a88d2941f118c4ac4a079036281a48ec50910d90946128824903f90c4e149891c81d30a4c0748312941b1724323867c9417145429b4a0984de0c341a746e38d6a1a922cdc29311010ef62cd83bd0dc5281e38e87f3113d1b4613b818306a9))) (q (q (ReplayFast.packedGroup 6 0x1882017c0250e0e1ec4548818f11fe00ac40c812f005e19a43dd803700ba17a42b4856300b501762e5825f0b9e27443dc81d50f6e299c302860d05b500de3258abe805f00940a1812d025e050438387b11522063c47f802b03421ed40cc819d02ea206401789d10b5616bc1f487bb0f6e1cd40e9805f00ba00dc381821905b618140dd81e703aa1ee202ec735009201744af87b308d2112a02fc2a10fe21c0c3d980370092257a017c58b0c9a16843dd8abf11fa1ef2015c21305b204bc0a1802f047900960128a210056009414088190e0e1ec445c806d029e213c097802f8b66168c4e8402b8f62009440c89c90f761e9451c828d005601b4383828106ca23643de82fd08ae1ed4016c6b10f5900ae140814f02320b5410188890479009640c87070f6200ac1428025029a046401687bd11f20d943d282fd005e282a02dc7b903aa1eda017c81910c61992016c02b103200940a8806f029a0a14335802d0f762c2c1b289d1025e0d1a016c66b00562064012814d00fa00b4438848509c500b601582850f6a0d9417e8b00804b00ac1428369005a1eec01787bd00560a1440c836505fa017c0a780ad004a105c58087b4804b0a140528109004a037452c805a80bf00bc01582850f7a00b43dd8789013223043db81270b1623f2017c02d0f761e24015828510321c1c3d888f906ca1e9451c82fd051a0b4c08c814f00de026402f87b7039600ba02fc07713a2017c2c581278ad217ba02fc05f0cb101de2cf85c90bd5017e324805f0cf615a42f6405f891213fc21287b509321eca017c7bb0f1214842ca802f0b7a16042f685570a4e141c3dc898b0f5900be2f585ef0b9a155c43587b8805b20644f1402b8a3e1e943d8870700be23643de8639024e0d6417e802d10320a341698119029e00ac03b83c307e20f942f585ef005e158c2ea405f805a049c40c836500be0054006812b02a611943d6412b8f1200b428f87a506ca017c40c87b10e0e23fc0068aa10f7628e456887b70a2e04ac0a7807707d60fc457a415385960372095c7b5016a0a343d8870711fe04640a3812b02da2aa416a8209040a054c3de898710a212642b4858b0f6623c43d641538f621c1c47f815306921ebc3d4866b0d062c1418f85db0bc2274435b83d107e61afc1bd838f11de1eca568c59510a12a863348b0b0b5e274403b812b029d017e3d8870711fe09a43c4802d0a3e1e9440c8aa115a21edc02f870301ae00ac3d9814f02561eb435887b5161e1eec3348b0b0b5e2742587c49915e5017e01687891032002c056814f00be01dc11583f10b2a2b5c3dd4ad18ad22b4438181d1015a053c03b83eb07e214e2568c031006600ac29c814f0b3e16ac09589d08a3f00b43c488190e0e1ec445c88410f76147c3db8ad106c92c3624c843a95a323fc13e81290ff2053c015807707860fac1f8821d0a2e06bc29b451f8f621c1c47c88c10f79049e1b487b10e0e2b440168789103209a447f876f06c605ac0a7805f005601dc1f583f107ca2b5c3dd851f024e1eda28fc595038608aa093c5690a3e14c2016c02d103205441f88ad70f7620640a8802d07ca0fc403983eb00be05343c48b0d024e05ac381836504d22a8411585950f6e15a428b8530961b1c1c3d888ff01160d94017c2650bd500b640c814d0232054438387b100ee00b447f836505fa236445c87bd0f4a18e40174a0b95521eea017c28d05a500b640c8151005e00b40a6805f025605ac4e8878906ca09a458587bb154208ac2c5859514161eda585c5a10cd12c162e4868295a32b44582818f11fd2c2633982530cdd2c1e192821b05b52c161b48363050a2362581c6050d012bee0628a1295e3165432c49938c8e264a40ccafb1032122c5784b018c5a115a578c7070f6222f44c38af10f492bee40c87070f622a440a2819d09162bec57f88bd0f492bfe45c821b05b12bf62b787ac95f720644cc87b303321cd40d087b508c6122c4d14af98bd617a42b7841895ef122c4c3481990321eea57ac5690a612bce2ca89948feb19343fa4af191f21ef2527c59f0a65206625984c51032293c4e84999898212c44e8481987da20624cac6330cb121b6327812f05b91ba62c286e89083191433186450b5e16844e884b30cc9206625985a113a11f5e2d086628613210418587b683ab141c3b7878902b3156443640278fde205c38c80270fae0c3418786d115dd009e290818701ee1fbc40b87190c5618cc31786310f9227c4368826904de09c43cc8027113e164c09ec49d0cb5009e17e8153061205643d9829b027a1d84175899505b60b740978223004e16cc1204027842a075401386f4827b127c4dc813c804f084c4548217004e088a3ebc83305fa1fbc40c88170e3227c4368826904de09c43cc8a730caa195c2c58593093e123c3b0889f02a60c0c18487c90f660a6c32582eb13320b7439e8a2b05b604bc35682150fae1bd4013c40f004d2bbe3168a7311fa195c2c9848f113d189e2b786268d17119c51341bf838a06fc3454a9d8aa61534302851b11762a740f54aed8b56167c4124aeb85fa0bfc340864b01bd17f62fe888095d30a2c30d81e305612b9e17582dc944715642838a2295cb16cc2d1882495c7085c2d185c70b112b8624d80c7083a117421a48df825e237a56fc60b0a612a7e43184af0cc1299e2d58a66952f) (ReplayFast.packedGroup 6 0x173413483ab0bd9233e2e6854e917318842b1856f104122de30c882e915717cc3fa81c70a4e162c463877a909f0bdc4554829905222dc234884e916f20a44d088a6916712fc3ad48a7914e0b1c3d848a78c321f92435c4b7068921663f082c70f69213e3ec82c7103920a641484690c3e04ac410834901ee0b34426c2bd05bd20a64d08a5910431864408481d8c3a1eb240cc7770a73156440841b1888214e429881b10c1a145400b83a5001e1ff2404c6190f051fe630c88368feb186441e47c7884a1b723e1c2710efd0b7e16f85cd056e154a3d8c61d0c321ee23cbc61d0f691dee30c88428eeb25fc4c8876c87630a8c00d412b8c2a1dd430a812b0f4618543bd83b10fd11dee30a893e87630b1c4b3412b8c2a04ac1d8861510c6211c41d8a5f10660f8e52c8814825718541f1812b108d1dd61d8883a8257185409583b187ca18541d889a0825718541f286151076297c4198a5310290206040812a824b0204092405f8102017a0a9c08102a505ae040816a837702040dd475f81022a8a39ec081114d1c2604087088d97020436546b78102233a34cc08115210cb6040832c8b730204459400f8102003a00bc081002d169604088ec8a3f02044a84279810209e228cc0810ee9122604087f88033020400c44658102260220cc08112f10cee040833a8807020446c4401810223e213dc08104f50ffe04088fe87fb020442c43f181021cf21f6c0811171022e040808a87d7020442643e38c2a0f8c1f2c61910890f8e30a88b505ee1dac4d086150bea2054529846d1066273441d43938b720e4a1e9c61d0ea90f1e30e87ba878b16e41e2439181ae0e4422543c5839e0e4e1c9853883cf0bbc0f3438b888600cc2224345888611144668934804b1e9c0128754864b14643268ae2863f15bc31442d58bea03144098a0f10190ae63e385ad0f410ace32688430f42146457142ab89da0f4c277427f90621da426084b1104909d645a879884c3130c25784bf0ebd097617486628183001c36440b7816e030400341eb836607aa11fc1c7040108ee0bf89608103100c1fe80810bce15bc40440578052015a10ac04f0d321a42104c27113e1070e0c486928113078c1044077852601da040c58b078a0f1c0e1881d137e16b45768569042a022404083fd0802100c34186230bda0d6414341c38ef6162c11d823f0f2e070c044808107fa100c2f68269050e1f743d8825d122a208212ec3ff0112100c2a689890a3607aa11dc77b0b160f142d88ae511fa08ec4148abb0c0a0ffc20185630a99090613a889e847f158c11dc9e5104108de13881c1044d085647e882883a711b415e412b824a004c006808b02522a3a092c1d300bd01d60ad80fc80bf0bac10a805f002601d4092827f046d017e09282eb0026085403a805f04f204aa02fc23b05d601d4092805f047e09a417e834f0ee508fe10a812a847704941758013042a01d416c8129046f09ec095405f842a0bac009823700be0b64094827a846f0494175821500ea04ae2d9823c80bf0494175821500ea017c2d9823e80bf004c13482fd05d6003402f821500ea04ac0de834f0fc61f9448a87a6824b0bac009800d00be085403a80190fea04a40928013001a017c2d1801884130acc2fb82aa83a701d410a8013001a017c17581d302a6193400c85b3047e06b4104421985960da2104c215002609e40d882eb0ac609ec2a8827f0c46188405282cc82cb13040a840758026003402f82eb00ea059448141e78c8a225a095c1cd025608fa0b5c16b116e095c045809d021e045c15c897a83a70a8410a82eb05b60b840b581650026003402f81d283770854009800d00be0bac0dd890305b201d409481d384f6054a0ddc01302ca06ec45b81d302d609ea0eac61d0fd9074e10a8013001a017c175814f0fea130400c412b8b4a04aa0ddc165042a004c006805f05d6054a0b2c2150026003402f82eb054201d4036801911720cec28e87f50c9a05ac39e8345154a099411b858882a708f42d98774825716e400c41278f6e20f453c87e2824b09ec11e41198716035c223410982fa0d52052c4730579026633183ed0cc901de18a898e80bf0bac097864f052223a202dc32505b100ae25e813f0cc900963d88025033a1c1c01588b90f4a23643de863915220994130825d0342063c47f881900b61ee402f858b13c219543dd405f8cd217ac2f487bb0ad215bc3db841903aa01d411e402b903200940d087070f622a440c788ff0056017c3c489c914721eec3da86550b1601dc3de87c315fa17a203bc5d113522afa02fc819004a068438387b11522063c47f802b00be08843da87b103a615a403b88b30bd228e42df85d1143e1ef202fc025005606843d88707031e23fc0ce881900be1e2403b86690f7628e445f87b70ad214e42f7862107be0ebc20c40778b1627843dd8a390ca9017e0158819139228e440c89c90f7600940d087b50f621c1c0c788ff033a2a443b7805f0f6e01dc2c589e50cb21ee424c85630b9e1ecc52c8ad480ef08ec120825f15f1017e09285ad04be08ea017c499117900ae38387b1004a2a4401b87bd004a1c1c3d88a91031e00bc0ce8aff03422064335802b13a2193c0b2860f074e237a015c0250f621c1c0c788ff152200ac01782d90432161c57e805d8bda0f8c2f4405b8ac6154c2f68ad50756)) (q (ReplayFast.packedGroup 6 0x24c4455847308d6202a455c47303172a5c409405f9262017c239877680bf017c0c588b908d622ac3cc85b1116e219e3228866917311ac3b0418b88b611cc46c405f9172017c45b864505de0b240c582bf11e30bf44e0405f917211cc02f88b793ba037a02fc2c905de191415f82fd1382017a15fc29b05b60aec13ac25b15b9017e177805e831711ac322827480bf1914164879309a20a6c22d805f066a07b445b82be812b02540c548ef8a5a20d20d9c1b311d9027e020809e83670b0c0d982da91db0b0c16d825b03d9217e1a7835104e206043a946e38936217a106c6e3041923ae1878a3491d313444c245e387ee178a01dc03b007e25d246dc9dd0fa123663ae84d11589235658486cd0cdd22e616489c4916f038433b48ab830224ea410c42511bd1f362ca8916814f280c05346138c821f320f4c51b03d10ea625f833f801e006441041a3882a262a04bc1a30326022a011c0970046184c1d4833e914f0b2c35c433f91e6008e011833f0c27158c34a856300461f7430948978c2a211a444c0d11369208600b87108c27187439a4097812e208430946e7801e005c00c86e690cf0bb4331485b8f36169c3cb48218f62216c4108867128e1ec2433c7b1014a2a0242dc2bd150120860118735059a186c37646cb8c7e19fa051c5e7014617a20f4c1e90aa1025e04b80230d96248c19f46cb8c26025c2b188cb057a17c616f8622812f025c2f845f5859218922f8c023067e0b2431283a988e6208219fc6190e95025e2b18613012e008c2f886230c420b2416f874d057a0eac4448564813f01540454097804617d431f86230c420b2422d87410e761d1c2e6890105be2a344be867d06720cfc15e83ab0752022c27080df0d9611a42b289f5011a027c04b847708fa121413482830e8a162c3a4898d0cca0be43998ae1029602d446a83d506fe27aa309c6130c2a259a414c34f12ba07ea309c8290c4a184c239884d8c2a2052309c8290c46008c2b186129053008c16486150e9d184e3a786130e95207625984c513a1202625f87968ff30ce414d82c284ff10b4130827e8feb0bbc16e4797802e003c00c801a872b003c0e8438f872a0e3c3c7c3a5002e00641b9477b802e006400786f28e1312fc2da88c68d87145c308439189820e422b2c5cd0aca179a2f9c64b0be517de00c83ce8be70a6c30845278b4227ea249c5d101150b56384832c8257218c44b40238046189416a812b0ef5114e41584bd0ec10f9633285a70966088a1e9c813078f22d43c942d585aa04ac41042d582560b541e380230c4a116c31185570bea11a445b8809018a297c21a848b11550f1e30a83e485ab008c35c412b8046271207cc2f711690196259873c804722e422d85f500ca0314011895901f1008e01188b905aa207207cc065018a22e422d85f5086a122c07b8023059a04ac4e683c701f20f4a16ac46d0f2d03e631f88da80cb008c414861d0f65008e07c880901f2229c07c88b90046124c52f877a804703e401188b900ca11b4410406585aa019440642d58bea124c22d892106f6031421a848b0c3e04ac0c38a2f08a6204416a880f13ca162c463445380920dd41da87f5115615640fc8843069a18fc46382fd0bb219fa07cc2c71172187c414812b01f21dcc3be877708da1dfc0c38a5f0f0a0b7c2e6890107560bf42f68269069903e601182c71172187c22d812b0bea1b0c06284350916219c49083d501f21f6c3f181c706fe1f6423687e115c225642b086f90eb21f9c31f88c70cca162c17b82ef0f1a037c46c89ea81f31b0c45c845b0bea03141ea892110ce10d4011861f025617cc3fc86510932124416f85cd073e011c0e98969106a071c1bf82d50756179c2f6858b04d2149c2fb878f099a114c07080f903f6076454982c30682138413d83c10b791e3e33e86830c0a0adc2a745f7903626f42f985f7020603f41a681f501d60bf433f864b01be0c04503878f052d1fe645c861f02561fe40e982de8ff317d436180c51172116c21a848b137a24841ea88670046187c09587f9106a20e440d81c706fe18fc4638665120216c42e68a8d0cfa162c19c879b10b6138406f8271027211dc4f547f9818a116c4de85f507aa219c0c389cd0ac228b416f87f907560af23fcc5cd0bce17b42c58269069a0bf4480867f104620fc3258649038e037c57289eb0f411b0e01182c71172187c414812b0fbe20b436182df03a620ac0c3802706a11b0e41482c70fbe22e430f812b01ee20c431f82df1202011c0e982fd067e20ac0c38475069a09a43654023804622e422d85f50926031421a86c309321dee03288208d87124c2fa80c508b610d4245861514761dea249c829116d019623687f8804722e430f845b105204ac2fa80230efa0314490837b05be27d40e9878512b21dfa011c5131172187c22d85f5109a24841bd85310046162c56540238a26187c2fa845b12420dec2988521058e0a9c01188eb0fcd008e289861f0bea116c490837b0a6214d40de80c50256008c2fa88130c7e2aaa011c0c508b626f42c585f507aa248421a852108da0ae4138822b00460e0c36186a100ca0f6424d881a80cb03144de85f507aa248443389ed086a1854113822b00460e0c36186a107b205f4249834d01fa0194530484d9172187c414812b109a0b1c3ef861f08da20ac4f888d985be) (q (ReplayFast.packedGroup 6 0xc6e0c081870f2a037c32284631582223a159c48109910606014831b060a037c15982ed05de060439942b3860a037c32288b50e660acc0c0c72f030224ec39842b3860a0acc06f436f898a12cc19f431b8052252c397831b05de234c39b431b80520c6c4ee8736863700a415980530e5d0ace32281bb952a199433184b30b420cfa0c4c4c50b76199a0b5c36f06d61fbc490873a8233118c0c3888e805300a44988932821f18b4185810f0fda11344b8410f85160c2c301853f14ed035632282ef0cca12cc26287d70f2d033621287c480bf03241bf843a80a7134422e8ac4805300a43f0877f00be1ed41e38a7913b500a61e38053005203343f380d50232043c57b8444821f017c3d387e7051614ec31687d50836134445187e30c061424087849d091e2352087c9870fcd03560148773019a014c1e3810f01aa04663f380d3130e127c3ac40d58fce18b406a8444821f1f9c02f87a70fca18b458083910fc6043c0698759093e2022087c7e70c5a043c1c487d8821f112c06ac48b101103360b5802900be1e9c02983c702320c543df80d5080e043c0668902821f111430984af097e043c3ad40d58052017c3d383c700a605ac08c83150f7e0a2c3b987e503c6062406680d50df60acc51181bb089e0ac2159c7e30a2e0c6a0c4c0290ee61f941e3805302d6111c1bd88990fc6071c2ac88d682331e9c1598772821f043c15181190df505ae014805f078e06243d3877311321f8c0b583918516106c0ddc5590a0e180c336887c8313017c01484d10ee61e9c1e385fd02d726843f241198f161f62087c51d063500a602f80290ede0c2c2148b010f0900a6214805f0052043c185805f085200a4087894b02d61da2087c7bb12c61d52014c42900a60f1c02f811905fa0c2c187830d12a21eec0c4870701a60bac0dd82e1088a111c4cc85a5042e0dcc16c802912f6051408742e183760bac3078607084a109c1bb82db0722085c00741898f5e1ea43828789127606245778a8b04c104660298429078e017c293816b0232236a0b5c4e906a1046628d81bb05d6034c394816b088a111c26084b1154e08cc1b98119102505ae39481bb05d6034c3078607084a109c1bb839100e2003c10b82db05c205ac28c452796021eea28dc9c106a213a43d0442980be10a4029876f0616146c4a587508a37079c45b442980a610a445b81e702f20c2c42f442980a60f1c02f842912a221043aa89510302191449d88ab0f1110a64e08789129622cc3aa44078a360c6e1508890812b170c36686ef080e1a4a029c0530fbe149c3f384990c5a017c3d3842906360c7438687db01ee267c268845d0129202632b87e68a4f014c02f87a708520c543df87df0ee60f1c32289a10fca149c1f2866314c61f8a293c2ef15c21d62275c6630966149a214c05f00a61dcc3d383c70567268444287e481cb26843c1405380a60f1c07240b9817226ca072c0e50c41014e0298429056510de442897888530c2c4a542b380a6017c15989630f750ace0c087951276037c0bc878880a70f1c275805314f226843b341798c8a22aa029c4eb061625744af84d112ba13ac185805f138225f43ff88230f42202406f845d083a29e442182b300a620fc1a9828b06162894078817886a703241bf843682f30ab413b818906a5014e09285ad12ce144c02981790e2e2a9c41282a3085125f6185897092f32684417496985de191433280990cc612cc2d0822292bb1344275830b12ba202406f495d92ba13aa4b3c2bd12c1257618589c10c8a0bbc3328663096616844e54233854604b41198016911304bc00744eb80be1ecc3aa84d100be259c27589710f7513ae4e0878905ee202427580de901318e4339467583c601da0e4c1c912b9014e0298888878f11ac1e344ed895e20221e3c3c711b10f962b485b8878f0f1c22d83e50eb21b8c3ef43e5878e017c22d83e512960c2c0c087b30936223a1f2c4730eb9070e0bd81c2878f11ac02f83e5078e13b43f045538ac619d2276c7b50efe29e44e28836878f11cc3bb847300be1f6405284ed078e25e4268830b152e221442185630aa525862af8960878f13b4239896906160f1c3158456878f0c2c4e083c689db11cc3d644eb8c8a22d204ac4ed012a13aa060c0c106d90f961f288d88ceb0a2c185862d136229d21f2c05f08e6029430f87d90eee19d43d9830b13821e6445b897905d60f924bcc30b12bf2c0441843e590ce19142dd83e48ceb257c33a830b12cf254454b87bb10830bbc42046758cea259a4b4c9dd05de037a33ac4d10aa721dc2a9867492cf2a5c4ee87bb01be0bbc32286650cc6270440e85a70f1125862898a1d0aa200340d689a692bf257c18587ac92bf13443d685fd10211a7e2db8866855b0ab415780ef0d3d154e2df81d90aa525761bf852892b315e44e3495186160c143d2493f950e1a9249ac63311e522261c681cf1111240e06a86fa91ff003c1cb48f3851a180a459c5b101a623ca02fc2c900be1892309c613088a12bc45948f982b61152243c48708550566283815891e7130c17b89770ccd09864758a090c5a261c32a849d091e0ef444f8189127506ce130876081a30a6c0d940cb81a2032c00d479186ee1e4202fc05f08e61f6202fc05f11b311cc40648b985ee22d42d886410c8619a4262879691570bb445a405f80be) (ReplayFast.packedGroup 6 0x19820fcc2eb0c0e07e41704371819e035c388434b8b5e1d0a105c4c10962082a01fc03f007a1512058c0b1090d0c3e00780190ff9060613681808573008c49a408f8072023a12cc61b04b1093622e824c855b1874156409587f6025212ec1cb0f99090601188f2811f023c120410f8c2a043a12dc1e712d109662ac887c849b185447442458046256a0c4c2f7031108d601f85e284670a6c47a420b85d608ca0f5c6450fe907a6011887683a712dc27641c58a420ae20dfc64504b906a60e983a0823f096c0f541198bf60912086c58309c902ee0bb81a880ab0934335842d0692046405d80550696057202ac5690b520ff429983e508e20e840ae841100a902ee05d824d021a03dc1a58776821b02ec126873108e210b41d0810d0eed047632282ed10ce0c3c2d38665095a1b7208dc0f7069502ee12680bb1252046a02ac3b90bce17bc02a823504b20a1a08dc24d017611b421681bf069502ee12681190cd610b40ae824d023207a41c480df01761d7408d879305ee0dc208dc24d101e18e4182828d05a20b4c3898807018a19442738865040a05dc0c186930d521b6c357812311e6141c2f181c4817704640f4880f0712037c31c8305051a0b4416987130fd6201c062865102fa047408f811b12760d3413782770d261a9437283911342116c43d80bb09461a241058a008723071c40888190a0e279429485770b390e26126811903d21944322830d0eba05f449d83d305da1e4a1b8c65107a61e4c3208643061e0c6600b800f0bed0c3e25d891e83d3093439f8471124626843d68a79102105761f285690b520ff415e85330a6200d41cb83c3081a299c2f78967046a07a40e8407994ee077c185834f0ce619c413b815d00f10c3625e805282330934186834b02310c3612681190ade290a08cc813049a0464465877685670f0c53341198232232c12641bf87420436208846d0ade255c1d983b9021a2abc4c186b082330dc406281bf0ac6201c3f5871302320c64407411982320c3418789870da229cc2508a7a837f201c3f58713102206fc0e388190a0e0e244c384310a5106fe3f58713100e0acc0df87ac8713268c24884a1018a071c40c8119122e0c34187858d137a280218bc3f9062d0dc612682bd0e7e248c20e87ad14f2154c408434b88da0e8404d41c5883a117c22883d509aa071218cc8fd0b1629bc468431792fa1eba0e2c4a9142506fe08c830501be0a6c4c384a1037e09dc1a589e70d82031422f88b101860e0a0dfc9870922128431683550306279c535850d062e07140df828f0842180a18bc0c50c5a107422f8603051e012c4eb882885670c2c0768088846708cc3268016855712ec330424d8cd610b41a480268353060c35240c3818606a2124c5ad0bdd087e4cd83ef07c2097c10f424592862552120c01f0c6d083e3328645137503561b8836b0a561fda013c029004e1ce43f087df08c6035451887e68407093c2a140d5804e1dcc01380d50ca200a43f087df0e72118c062870d0fb627dc3ac82030f7e0c5c18c86f90d261b5c57d848b092e1ce43ef84630df202a40ba83f509a213ba101c645004e0bbc275805281ab009c01487390fc21f7c3b98463018a1c343ea86f915f6122c24d84970eb2014c3df8639051a23ec3398671049a2562029c64511cd009e01480d500a6009a0fcc04301a1009e3a2882b10f2009c3be418195160902013c8310c5a205c3f78719004e23f4534826080a703540c08053107207e410186d10efd080e4c384a50ec6124447e83db0b160c1406f830d061e0bf4316871d0fe6206c06289e7140e2a2c53985750f3620d409282eb0ad21074458860306f60a3c298801d0c0a28ac00d41f98c5a19c41a8834f11fa261c124818302ee0f6c2b98491140d06f61f882830d590466316867106a2282436888fd130e05dc35283db0ae6124435f405381aa060452f88790f0a297c08c80530ed1046652f80c5030e24ec3d0830d061e1e5406f88230e4e1ffc23182eb037a09dc4f386930d82080c517804b03f2083c49c811906fa10bc3ab86351001083e23184d111620aac1c141bd85fa061c3ca80df14be0c2c3dd89970536083c0de81c7107e0ae42b485330c0a267416e83931111083e23180c50df2297c18587bb061a0c3c17e81870f2a037c09288230e4e118c4f386d3041e080e39387ff0405083e14d81870f2a118c062892b0206038402582c303b207f410785590bc623a2107c29b01c20b0c0ec86a50d6a1acc2ad850f0a7606ac47684d1041e15e4315866e8407031414781a98096040a0c0c0290e8e2a5c3a640d5805203543a2882b116e20ac0c381a905da06020d4c645030e22d40c0c79912761df206ac02903021d1c10180d511720bb43b189d30f9618e4182828d11f60d343bf82450e8e03143f9881b04ee2adc07e80bb083a0a5c0d488f281ab1d1c3cd80d513a624ec3bf4123883e10840914203805206043a382b30f3622e445a85b113a6191432186410cd21f2c3cb8305051a23ec1a6820304d2266a159c74701aa274c1c482fd06160c143da80df05361914332809905650e263e1834c81ab04e406a87cb060a0a3431c874705a623ec102877f156e031438e881b0ca209c44de834d02ee1a4c36d841d14260c6e1ea847b095106060c081870f2a037c18d82ed05de014c3a9893b0ea1))))) (q (q (q (ReplayFast.packedGroup 6 0xf64112423780c224ec11b81770306291a083c40f0506041a0c0c56f101900ce019864b01be0c04181815f8c56192c06f86550cae128414680230ef2031420e845f026e22c447985750a4a052c0aac3f90465052e4ef80c514020ef40c1818106a904de22f803a8137057c47c4075900a02c42f9406f82aa01d2019c2fd01ee2ad433f85cd0b920dd422f89a3094a026c18c875d05fa00b422f89a3091619fc2e6837501ee026c2e8868109ba2ad4216840d0eee1c5410683eb00de0c14019880f07e614e40e3858b122d00ce1cd800b001a00cc07981ed02961fe409b4305818a16ac53783f284ef158c4b5402d805a0bfc15688cb0f5900b60168277055b297c3da427781be192c133c28b135d00b606f864b005a17ec17e89ad0cfe17341ba85c9156a274422f840d12421eb41bd846d0ade0eca130c0c508be023607680fc805b037c32582fd011a0c1c383820d0cae267c2458755033e00b2046c45f01be192c17e86810cfe13342e687b1011a056c33b408d81be192c17e806113aa1ebc382870706420234106423387ee2612106c6810cfe137424941f9890a22820f5c64b10da28ac33f82db0856161c0dc861083a7161c33f41c593be29cc44f84a10b26196a0b3c9f30a6505761a5866882af00440048710823b024c432826d00a1046e268877080f30e2c22183850f1d018603c806108d218842b78078821311a449340fb8572037a030c0610cd60d24087406180c2046c03c40e5929a1ed203cc10900f2018407280fb01be0af4335834900460474106815d13ba055a0aec569134227d44868441071e190c4f741578b5215a444c81570cc2074c220890682af1814320864305661e5a08ec66b023a057207dc64501f6185402a877d13b21dbc14d89ef113212fc257843d11861b7207dc1eb0466191418688550a4219443b281f903890396084807900c2039406f866b0046015407d877d02ae27743bf415789ce119c25b81570c82190c0b386dc81f703ec3ca818713a622e4133879a841b19ac0134167881a059c4a440fb89ce008c02a863901ca03ec23384b706a205d427e84cd0ce503ee32880f701f6114c520879481cb03941068233885a096c4e98350841b191407b8467096e0c3442a886b084e10942d785a1074a1d7c00780190f2107e60be886483d7008c0f5410980c201e4182810901bd07ae02a866b06921df4013830d0d3e1d843cc817d1275055e3bf8467096e21541a285af0b421f1a084c645021222ac3c9410986161eb4110802300aa0bf407b8777101609c40ab81090eb9055e14d864509860bbc0f5866705b602bc3748a290585049e24781018b32164436a407980f2204a069c5ab0a6101e6093807900c204040ab88a301a5055e230880c8203049c072807900c2040406f830502ad07ce2af85130a9a296c50e85330a6a227415085810c22193c1c7415796022032080c45b02ae034c15e855f0a2615342e385bf0c5a287c011862d0ec623f44c3866f0b16122c26688d1087e237c1c740d38eee008c069862d0a4220340c381010fd6204450f85c104c1055e4b1880c824f039403c811d88ce2262087c023004d01e603c8812820f16cc2f740d38c5a1eaa03cc77700c219ac06980790f6e0c244ec407980460c5c38980790f59034e069880e81e3155c31040d380c2034c40387eb0e2620343688a0911d62bba069c1c700c20394216866b09ce119c38a88070fd603c429c881104ba141c4f287930b26043c4a0875d01a612e415c8a9b01be181c21282eb020d043e40889e50b1a164c29c825d0f261c4c3f58807038e018417e830501be04743ae81f9021d04760848277092a29aa087c4b911362a6c1c580cf0a0e1bcc092879e820f08cc19a83f109c60fac43840f188ce268203cca7900f1039601180551015034e48b89870b1a11e425340cd8a2a293a01ac03506e5018e31c824080c30e44030866b06920e5c44c406180c21e0403083910cd60d241cb83d307220e84093806187220e84087866b06920e5c066887501ca0d243358397004619ac1a4802900c2037c4a88639051a246416982d11342210c3dc84b703d207540ab80630a7207cc23781751189018e0ed81c700460c4c4d0881f07b6142403188c502ea1ac4408406384e209dc1064061838e008c3358349005210b44d08843103e1fec3dc864504b60c2c14588550ece162c2d8879f03aa018413880f10456018c15640cd821e0e441d080230cd60d2401483970a0e21d41e38785096e047408388550cca16bc2d885a10dba0be406980cc820f12dc320864312ee238436e810712390f6e120841b1535047625b811d0c8a1dd442a858b0b5e168436e8425150614aa1e3c3490a0e008c3358029072e071c2ac83db0ab2071c28388850f760f1c25b80df153618e420d824087b70c2c4a883c78f76191425b8855153616bc2d0842513a1043e1c883a10cd60d241cb810f078e0f4e4d0883c878f1e04093c3490a7621d4093410f87220e843358349072e043c4d088750f061ee4391881f00f1043e1c883a110ea0f1c087876e878f29e41c883a110ea0f0e52c87ac87430e440118055069219ac1cb83a10f661df4185802300aa10da03cc62d0616008c539807903a90e86011866b0692248c014439788e20e4e01180288723008c02a83898e8a296439f42e194c6) (ReplayFast.packedGroup 6 0x34086402b806600ac01d876313a6007423180c500c204fc3a888650ea616c4106408f8966216a01dc03300c204fc04780990056194406f80f901ee10b422f816b0046055401d828d018a007406a8187125628bc2b0834d0126107407380eb07aa1554136826f0ed9035607b842d02d6031400e879b0efe26f4432817701a9026617783390536026203ac33900e900ae01588cb0eb9035614680e505a20b4c10286a90d5e1b64091831b086900ae0198061003a0c3406f828d097a231c2c5802b05ee139c06280230ca228ec3ba841d08be284c06a83d502aa039430182d105a615ec23d868e81cb18ec31e8118811f007404789d90ea9023e0308033027e00741a4818301ca1314259808f035503961a4801d0066018409f81830046199402982f70352117c0aa80e5030e28bc495834d083a27640758021023a1e220d5c9d913a1060e25e88c7061a0c1c2d081830e7a064426d8ab50686174445241a985160a343d24183897a231c18683070b421cf426d888b1149060600e835082bf081412a40c38cfe0adc2b3408f8b922834564867e806700cc047883908c6061c06280230ffe208c393801d0f0a10744958103137a030c2b083d5069a03ac0fb81f104de1a4414b8a01051e14440d5857d0c05023e46588128067023c0198a5f0efe0604310845b14be1c7c38e881b0fe600744d186d106a20d3c24884a102ee09a4137889f0ae218bc32a81c50b1620d42f785e90ba220341d78415081614c420c808b0f2e1814070c4df0d0100ce04781a90136232c22f89a3094212440118137083a00741a8834f02ee060c13487150fd6201c408877704de227c3178a730a1a180c32a880f0d1a162c2b4815f0065026e2b185f0811f00741a480f7011e026c4ec82ac813711b44db408f803a27643d640518ade188a016c3390575007604d813900c200b400e88470692023c02880e1059e2a62070c05100c2007404d802d108e1f4c17687a302fa24f2028c01d00c2117c20e802d108e04fc028866481370074030876b011e117c20e802d108e031404d82ef05ee197c3d1801d005a10b407b8a4100c224f204dc13f14da1992047c45f083a0184016801d108e04fc33080518916285a00ec2fd00c210b407b8023018a007409f86cb0d0216fc266841d08be04dc47c816b011e061c42480e7013601d406f8301086a28b4081848b092e1234228823311621994463858b00a2038402685b10ed9038622f8693052e227c11a89fd0a1e15fa04dc06105fa007409f8681099a008c062808f1092039c076818701ee10b422f841d02d623e409b86cb0f5e026c07080df060210d4516810315c2122c24b87551162231c17b858b00a21e2204dc66508fe026a070c06105fa007409f8681099a0314047884901da117c36582070b0203840db420780c204fc34084cd018a2124076845f0cc60bbc0dbcac50ea9038640e8052811f117c20e806105fa007409f80c5005a10b407b808f02ea090c03a8289086901d634086cb053601d404c80af02e20bb440280f3002a161a047c0f7085a117c03082fd003a04fc34084cd083a05ac062802311f204dc22a80e101ce090c03a80df060210d45168103091608cc45883d50cca231c2c58051011e16c43cd408f8d96160455a89ca80a30d2411082f90272023c02882290456081c0e58a5680a3024c138805080eb1a04365829b0ff202640db82ed060a161c2a4807484871074011845f00c20bf400e813f0d02133422a80ed0d961ed455a8242841b1984245885c806725cc106401d818a008c016842d01ee0074315864b0c92191c019882506020c0c14683d1083a284c45886030916290422f841d005a1ffc4118727018a28b407e8785137a1a9414b86ab0a160e0a00ec30b018a00b421680f704ce1eec14d801d02ea284c144c48b0151007620e830b05120bf4016845f018a03f413387bb053a0a7c38b801d05361f44180806f0ffe208c39380230cfe1e142e689bd10861a4c14b89fd0a1e180a185c2fd005a117c20e82670f7610b401186810cfe13342e6845501c20c12184c7cb05fe1ed2183c5af098a231a182c681060a0b0a04cc67f0cca11fc04c86630b02052a121c5c9048627420a5c3a50295026e04c809a860b098c0f681b7802a06dc30884830855090e2d784bb118d08de2eb86608297005c187409b8cc616044e840338c7e192c3e8402d80c200b439588271006008c062809b0c660c04181841d08be23cc1ea8633006619542ba814a8137018401680c514be20ec11b87870046107422f809b0e5a209c39589a3137a122c25283210ed6090c1f586b1102908de030802d0046031420e845f0136297c413872b060e03b421a84910e3603f426c81830dbd00ce06281c503060d540498102805b10b407b8033005a1814315864b0c92191c0118a5f018a206c3f9871d0f961e5c180830307a22adc3bf841d142606044de88f30922188444f84750a1223ba016c03305fa107422f802314be031440d871d013600b4319830111e610d424884a111621a0433f84cd0b9a19dc41b80e70a1a1a1c5038183145900b60198a5f05fa00b420e845f0f961dfc340829b0046031404d871d0fe61c7c40d82a700c2268c4de84a506421d8c123824b046e1e6c1f882eb00fa21b427042379346129424880c5137a070411b81010d42)) (q (ReplayFast.packedGroup 6 0x8a62e7800c843b171c00641ed8a7607b210dc54f001908662a8800c841b1734006420b8a9600320fec53b09c9055e289800c82a314ec1ba41138aba0032022c5630019010e44a800c8077031c21a402b8e0e004c0048011005607f43838043008a00ac0a882c705820bf431c80230ce613440d8871e8057004c00480110df60184089801300120044370863f0df61c1c042808300f600ec16481570dfe0074454802b0036061c1a8893b05fa1aec33f85b10b92198454f84bf074900ae03d808501060074454801300120044370863f0056291201dc707010a020c03d820b0e3e00ec47088a88417002400980110df61c1c021804505820bf4089863f0012004c008804701361ae437f800d0e4227942c589c10cc61aec17b894b0de107f6370832f058e2b3a0d8c8cb0e2900ee02280130086248c0ab801d0e1e0b1c19782c0805712dc4638467007600ac2d083a482271ca4089870f0e0e01140098009008600440d882c1065e1cb40fe86f5152e1c7c513846d0e2907f6387870700860114160832f0e5a0bf40a8863300260024008868b08ae006a0d8c2c70e0d044e089801302ae01ec0428083003a22a452c871482271ca40a887070026002400882c91246006c042808300f601040098009008600444b2802f0de2044c45441518e0e0214041807b008a004c004804300221c2c14d87f90e5a0b0c19180610df5053e325867f0d02053c2c382db05b20a8c0fc414f802a0a840fc82dc805712ac0d884db005500360068837119620420a3c2650ba900c60a88031029d04a618a89d881bb18fc197868081b70bcc11840ad86060c0449f88bc8063036c0a080ad0252051c06e851f00620b5c1b241418282016a0f7c2c705a905fe0bf808c81c719141748664801b038c12a87e5001a210c17a8081041a082c332400d848620bc006802f0f9d06660cc8218801b0034408405385ce014c0ce869907da07f2029c36304520da2006c2550fca038c1738725051e0fb4006827d00a6193458385cb04360a6c15081ee80a709543f2872501c60a3c1f682e7001a09f41b2856f00a608742f785e90816097c3bd812f05b1087642180e304da148412a87e50e4a08742de877b025e016a10ec2550fca09f4136805d0b6617443cf88c1108902062d78ad6801b09543f2872501c60a2414783ed05ce1a642448a21052a087400a800d0102296406e429584aa1f940718725051e0fb434c8a210f3e1004422848904da16140df8a59108620bc316859514310a3e392807f050a067420a84010ade2ae2144c255030a1f92114c28507d90616165894481c7204452c876709ce20bc2b780e30c41014e322818500a5082e33184b304510536105814c84eb15a43ee423d8d32016c1098143047909b641e82550fca09b43b38275105e0a24421828f14be1d2a147c255114e1f92144c5a915ae0bd4106866284eb20f4084881084df130c2d4892c84db20f44088ae1021220ba133c2cb1125095612a8243105e00743a5862108e6204212ac56f1021090e52c8810847f1074219423589ce13820c2c4b3098a08a433140958b861bbc26784d3012a1b3424e84f1030a1a4a117c36d046a1b140ef8294845316843bd420d8c8619043bd41fd84fa0d82071c47301c61d2a0a7c2eb00b6053a093c657024e19520eec873032d04460888ab08357158c2e68a9c832f0b2c4a2880a82c30d841b4809704ca2b52090c2f3116902ee1d28019001e005c1b98377088500fe138801d0396008c283855913ca14a401f823f0b1e27fc0fe83d706d601340f081dd149a0e0435e86ab0d821a9c204854107ee1a8c05d829709ae0c0c0908160821f181c321864108920cdc00783988133065c08782c90e7208343ef80990fb2232c3f0416d8b9a2b4a087c197059a27a43108397032e187c052816d021d065e3ec89c50fca15bc0b6410d8ad2043444c410f94fa1f9204cc7d90ade139c0b687e5013208a40b687e501321e9c540839f1095026621684e7021e026431f8a5f0fcd0266216810f0b9a031401180f70c42116c3878a8d0cfa02642668475083a114445881a3082a0e7c1bd809d076905b629d87d90c4211a4239846d0fbe1ce406287e1021e297c50987e70916009c4f781aa82930b7411782e2820f0bac0b6819712de041c03684c7025e05220b6c33b01aa1a040b682dc8457027403f8415157108a61c98a7e841b29643ec410f821e1fa2103c2cd0c4d081628b887e83ef18bc2c6865283e310542f641d3824a1cca0e2c4d108b106e60e08912836f12bc1d441b18c92242a02dc2eb0d32084c02d41ab8fca1f8c463858b13ca1dca0aac29b100a0ce42f982dd03720bac0aa41a9900a09d43fc40278046218c31f802683070184419801d0e9d06061e083cd0b7905f617f859a82ef29cc545879c82c7058c079416b802a06e40fc82e282ab192c0e98804827f10fc56f40d3871e034a086c7090c7e19ac2d4810d153e06c2091c0ed08b603f208ec0bd0459046600e877d14b21dda086c63f13dd03e63cc8a590f2500ae2ee84fa803b00ac030801d01f220ec0c384630f0e10740628a5f10ca211c3d1813f0b6229b433040f98056018449b40e781ce1b1c1b6897481cb2b1c55740d581160cec55e402b805605f40c040bf817e2ab204cc08b0832174c33f403b8b5e0aaa019c52f073a) (q (ReplayFast.packedGroup 6 0x11c4010416188ce0082042c1a1004100de04280370455041e10e890e8207201c083874102060fe41fb8023051e205c22f8984824711b40104107820e040c169410785961f6c030882705920a44081c8070206116c47241038206205c1fc80230465040e1fc83fb07ee008c48285570c4211a440340cb851e0af204dc0490205024e0978ae680d7071c2ac891680cf226451d8569097e12bc220890900d500a616182968043203452c8020804f0b940918238804305d404987630042008c0b0802901361f2c175864b004e00341648339057d009e0138835012605d4415802302c200a407b877f10361c743da829100ab071c283855900ce14a2013c0930ec605d4010809b0f960494065802302c200a432580270ca215a4083860d00aa073c43f409b82c21f843bf82cf01360c0416481c882c31d8c0108221050228540cc409b80420884022809b05022854165818502c1026e011802913b60a44052809a82eb024c3b1882b004208843a3801d0fc228540f381ef02ea09843da41e780420884049882b0e8e00743f08a150502079c1b287b505fa09fa063c2fd1109024e4158027012602fc3a34093804e0c0c3da80c7094a21ec078877f10f6226441a81c708721dfc0e380f710361c741bf880d01260a92070c64901c10536096814c833700dc0cd814e837307b415d40218372008418187b4837300843cd87470372203452c882b003a216431141b9804e15a441a804502b21dfa0cdc22b010900863cd821b004e1dfc010819b0ad201140ac883480431dfc01082fd054e008c3f080290612192c12389ab04be20d20cdc0270efe008417e828b00460d2416582670c5220ac22d80a5083a01bc3b1819b00a60d9c3e582690c660c540dc8603107620d4046c5050a0e09da037c0c715b5008604685210e8e206c38e877f03fe20ac0628ab701da1074544806f048a0084026824f03b61aca046c027106a1dfc0ac808d051e2032046c8350e8e009c3bf81591056095406280230fe61c7422d806f01da10744ba808d15120d4c048822e83731f8416586230086155c0dc42df8226055c176421b85160a9c10d806110761dfc440804504da1884052827e8437086c3f0427f93b21d1a10dc79b043620d4013877f02b201144ec86950e8d086e14581e903b21dfc440811302ae086c13f820d107509fe1458881022607a40ec8157043616fc01180270c5a19c2123c20d0cfd06260c4819300f50856106867c81c3022c070802a814719fc33e85e9014605cc05a825701760d0a0c4c15b06c20cac04b415b858a0d8c1b4828501b1019e1bf8092809f013c033869d0d2d023e045868080ab0a841d8402782b620ac41c8023042a0d2402a801d004e20ec3a3827f0f36023c3b180c70efe062441a85b70d3e091c463848b03920b2443d862483931ed41848884831300743a38189054a20320c4c1c70e8e1c7440d85070ab20724406809308e617d43da408f8f360bdc0c488e3011e198a13fc15b1056085413f88350efe00743a3802300aa20ec16f830385920c0646c862485bf00743a387b513560a42152c47305c50a4612a80a504d909fe415801d0e8e097e46c8898848f055c11880430226029423982c905be286c12f42159072056c41587e1042a1d1c406871d10362adc2b587b50efe107406283111426037c24580e2842b061440641ff821220320adca591019024e0f1828b00460ac4442815b122a07fc1238093042909ee0f1803181da0912004c00900610506004814083df00240f740538012014a11ec0090479016e004805a820f00240834035801200d20b0c00902c1035600480d4837b00240de40978012025a13cc0090d6d08ae004869883cf00241964133801204ca0d8c009052104ee00483788247002413c40d98012119205dc009083102d6004833a81170024201408580121002041c00904f501ee00483fe808f00241f8404180120fb2015c0090115006e05e8a3c8027002400e86f500361c5c07b837706f20dcc03086e100261c0c2f9802b0986036402084468027002400d801d0dea1c5c00980610dc218fc07b8349077e0f241e582a70e7a0b340f388e10c4a274c091401b803a1bd40208009008e0184370801d0dea03dc1bb8379077e0dcc1e483cb088e02ec05a80d9091612e400d8187117a04ec2f980fd01da1c0a023c009003a1bd407b8377077e0dcc1e483cb08b6111c05d80d90972118400d402b80120ddc1bc83bf07920f2c51f82a500561bec00e86f50176010623483ce8057231c31f87dd0bae22ea009c009079602d405e827f0f2100462e883310d0500260088009002600ac52c83ce8057011c0208013001200440158711079e11cc493856f076d00ae0098011001201ec0428083115206c400d8a490055051e29d814682db14ec115400d82da00320d4c53b035106ae0d5800c85db233c00640338a7600ca061c0c30019026e04d800c84ef09dc00641f383e60032171c94700190afe29d82be81a314ec06842df94b6003216bc96700190b564b0800c85a7271400641a383460032168c56500190b0e16f800c856f159c00642b3864a0032156c3ad00190aae29d8a64852f29f4006429595260032147ca5300190a26480800c84fb2a34006426d95020032132c53b0565097e50e800c84ab2684006424393160032118c8a30019) (ReplayFast.packedGroup 6 0x7ac0604095851618b418a8095117904060e680f8811f199417a804f95c21cba01cc649039e023a002c2a703b2078c2ab8005003f0bb4136820d00a2239430282a50cfe0eac2f683590599001615e826c800700743a44001800209c44f88a71069e295412581c1009d00061388a71038201841a7835502f600e418786b50002070c52a8a8b00060c1400281270c6204041904005861e1ad400283bb06460842001c0230c660a3413140018072000c000801f04222a2c056404f844a089c00f83dd009d098e3bc80ac811301843f38057902611a402b8a270f75015e40984690cd6225c07b8785051e05442b78057011207fa130c80b0932204a081c1190e61010e02182c90205095e197808702e207be0f78a04843b1a0c10e867e84a70a0407c40a1839e098405080bb0d01064e03e819302e204420c7c5a3031d054e0418152836317442f682570cfd0226268846101da078c15881b10111023e162808e845b292457082a50e5d080e0b086248323094c10141738b9205cc506418d84fa08342f4807b0145033e0c8818c80f309d4261809905ea237411686690c0e1904321858b019e043c2348078821f1ddc4f2880e819f0bd4147810f01ae033c13183ce84eb00243ef410f898608b4334810f11b9098e26188dd0cd2190432185af003107de08f829104ee079c0fb41738cfe05cc11a425f810a0da2116c0a90cc9053e14e86c28257004408f829681a30ce406840f982561e840a7825f14be03e2095c25f01ee04ac131420f85a601140658028825704ac1a489c3139d04ae116875305ea097c0a78a490f32130c0958a11041d08b612f80bd045a053e3b682ad0f12270c13a825f0f26048c0ff82b3051e053c3cc89f904ed0ace13d825e855b270c3ee827485530b1c150c9a504f2188a13ac25f01ee098e16780f884bf1ccc12f84730f25097e4e1862084b70cbc45d821d0d05092608f8366847b097c1b341ad84c606b2111c47d0469086e11082f883ef086c01541eb884603bc22a41d38e6e1cbc0e9837083631804154845481fb06941b3409181fa024407f41af86fa0c920d3c12305c505160a2805a833307fc0918276832f07fc4a941958ade07aa0c7c5c9141a079c097418d833200aa09ec18902460b52080c101027905fe02082da82db063c1938364825f020c2f5411f832a069c015400980460b5c16582c70e8a1ecc3be828b0012078c52540cd83fe015e1d983b902da015a04ac49d0b8a029c428400985ae0b1c3d981971066002418a82cb13b21d12004c2d7058e1ecc16587450f9206bc12a845b001220c412d8761137205fa004c2d704aa06bc3e48045058e1ecc1658745032e20cc004882d019a055c4b1876105ce202c2968223025e046c17e886d05b20a840d8811f071a0ab429885ad0b0d00260d7819710661f2446089630f321d8414082f10012288411e805b025e0632004c7c905ae0b1c3d981af032e20cc460879905961d143be89630ec20bc4316825508b6008c38c87ef05fa0d6c004848b03d225c433881f703be02520d7c045035d07be160829d03d9074617881ee832f148c3be82750652022c19787c9050a1ecc0cb85bf041a096441686b906ae16e440582b3082a09243cc419784ea022c14285230bda10540cb81d11192188213ac1970efa148c0e882750c961924323863f0c421f2411182df00ba0a043cc82b311910b7e13a86470c92088c30282d7058e1ecc3be85bf041a0964416852d101509d616b82c70f660a2c3be8023048e19fc2df880b04b209d441642d78a46188a159c28d106218cc0118275117e20b213ac1850e8a09d43d980ed056207640f182de84cb09e44d2421d8c9208d20e8c523035f1884091880a831b16cc2d182228313048c15e40cd82ae087406689090b3e19342c482b303a206bc01a414f834e06540a7415b81ee0f8c4198183018a1fa440a856f0fba18843de82730245044e0b08620812302440c64103854a0b5a054c86300c2026405482f307c902a618186410c86056c08185a90312191431f86050ca209940218113059614c41f3866906be02a2081c86300c2026202ac10300a9049e0818126812b040c04a40ad820602b2080c10302010c9608188568387040c0e14323820618da190c103146d029e08180a6831b040c0c6431b820623da18bc103113d0c4608186d4861f040c352430d82060c42185c1030d9d0c260818690860b040c19041ad835a07b20e8c00b002a0742181c6430c8214844df81890606190c32086050a6e14cc334856d07ce23fa181c6050cba2492180c35f04ed06263208643071e15a432186410c0a14c429a85b50b6e056e00c839480db06240ad4009801228840368040859f1ccc00e878c858b086c0d38020845307240d0827e81430a44050827e83d707fc2f7414f805601ec11485ec821b07ac0a740d38782034a033c10d00cd066e194819a83130b140c441c58c2a071215fc4b110410aee27383a680431404010429789fe0082148c4fd004109fe27d802084ef140c01041a7834e00820c8c191004106560ca802084cf12b401042618956008212fc4f7004106960d28020849f13cc010423989ea0082119c4f9004108be20b80208437104c01041ff882200820f3c4dd0041073e26d80208393103401041a1896a00820cfc4bb004106660cf802082eb)))) (q (q (ReplayFast.packedGroup 6 0x8c32486470c56181420e8a490e9a0cfc24c852d0e92180c21985250cb1004609580110bbe00c431140398cd600643dd4031806229640048185025600442ef8285011601ec34087dd03ce2afc07085e104a609a410685c90b7e0d740cd80b9002a054412c81c103c6058c39e81fb070e05a2018c12b0022177c3ee820d0eee1eb40f1803102560174008c0110eee15bc3118a5900122afc01c818500220b1c3b7801594921cc2008c015157e00e4095820d0172031c00840b994b200242b5856f069219ac00c87bb01722b8401240398ade048c0fb8039032d02e631082f5024600de57087548023005452c80090ade0614095820d0b7e2afc0f1811f04b2004444c845b0246292439d86f7083a068c1af8ae10e5e00dc06e817f01be1d340e08633093202e421a829901921a1421986590d7a0f5c1c141a38b720d943a6822b00de1cba08fc20d0b7e1ae40d14015825608342df811f03561ae4008801504b21eb200ac32f010e00520d5c12b041a0b1c3d681e30061047e095820d157e047c15487ad03c606ac01886b8835704ac1068abf023e0aa43d685bf034709640084031859600c439f412b8cfe022c199807b03561ddc33f808b066601ec0d5812b034506ae2b781f0825722ec33f82fd110d041e17e818505960b4c44187ac811f04ac33c824f06cd01762ef862280231e040d581070e92004441f828900ba09ec3db405d8c7e2afc14482c70fba023c12440118022017451387b680bb041c3c08011037200243a480230356264c0f086e703d6078c407856f0816254c02e85ef0b7e17441f481f7076628cc1cf85ff0a8d004600881b994b2203a008c1ab1326041c3a48009002207840ed86e680230d2433580190f6e0b1c15481b9049e00420edc1eb020e076c3a441eb841a011402e41e19566297c0e741db84f61e020dcc107001206ac1a4866b0492058c00c41ab8f02022c0d1832f0f6e0ca406f829305fa2202083c2cb05a6021c17e832f0f0222143db40878596041c07e80870ba20872083c2cb020d068e0d581a3057905ce39f827b0eed058e5248748812f0f340b940198132076c16381e1003200542e887dd012e099200ac56b065e0b1c15e80190356174400a81b902c60a820dcc32f03dd005600a829f037107861638815128a189c3a78a5f0011076e04c81db14be1cd40c287ac83b70f0c00441738c8e05ca00cc32f0c12096a009c0190025005e3d387b3003a1cd2001c0031059004e00b800f00250746324888c8027004c388400380061f8a07cc123063d036e32080da81e303c407c4027804e03e202fc05f01f105ee0bd80f882a7054c07c412f825e03e20c7c18f01f107360e880f8833708840cd4149829203e2049c09301f105360a680f881b7036c07c4181844206020e2c20501f105de11081768243048407c417982f203e2086c221021906fe34f80f8837b06f407c41bb90fe03e20dbc8b501f1067e42780f8824b049407c419d878a03e20c8ca8501f105fe51080f882cb272407c4083810603e2023c04701f1057e10b80f880e301c407c415d85ee03e20abc221050d05162d180f8828716cc07c41418b6203e209ec2f101f104b617580f8822f088417d40d784a209ac0f0819102bd01ce06b807302c90456076872e815704540558116820f025c1b3408187121cfc3a185af0102013c39a86410c7e03042b7840b055608b2040c0810e8503c62dd82f30502087c4e4404f809e03c416386ec81e3013c39c80610e9e218c10782d304aa011416182150e8a116c1cf84cd00462612027c04f129d037617a81ba811f18fc06e88bb04ae088c11b404f811e1d2403088630e9e1cc40278ad30b9203c40db82e081e3018443180750e9d013e04787490e620184431874f069203044f2858b0cc6198402782f9096605cc1b7404f80c21d3c09686cb0b9206dc0278744811f0184431874f069215a42d480671476028c2e4836f011d013e06082f7009d0306060874f00c21ce407881070e7e07fc0918301063d041e07886690b5e1d0c33240f1828203c42d080c10e9e018439c81bf0e6e041c398892f0279041e0228106828303c42d080c10e9e018439c8239037e09543988a270e6e04f633a873481831f0406080f1122208e431040c1918e16bc2d0833f039e04f4060827e827b16bc2d0833f039e18fc2ec867c81e3099c078412d8b6202ec14187c10bde105439f40f1833e0cfa065c26904e217bc05bc5ad01f1023e3978745011e122c4308620811f02a44f7405b897e231a013c125028a0674115805b0282084c0968143004e00d43f884490c0e05fa02fc28105ca0d92002c005011e017c05b80c5001102de02f81f501e2116c4b6403d827a08c2002c0050aae032c08988150196017c2ab862108b603b43f5815703ea078c0ed803d01fe0db405b86c882af03b40e240cb83c60a3a047c05f01ee0014153809900c2060c103881480bf00142ab805f013201843a783970c41017e0ec81e30aae1a5402f874d04aa0304047828f0e7d023e2ab8695052a0024570872f05ea0dbc0ae808e8183048c39f405f8aae188400281d903c6155c34a874f0e76076c01e845b0196055c3a4873f14b2069c00484d10932017c06040cb8432032c0c481c3952e00220bdc2fd062a0e8c1b04095917a123c04a41278c5a2bc2060c617049a) (ReplayFast.packedGroup 6 0xec049875c8003078c13881c103f600044098ae10b720bbc3ae402b8ad202dc0dd80350a61007600187768027004c006846b003a226400fc003101d0076006801308d6095443a8003002202643d680390eed004e001880a801f029412a400d8006004404c803100061cfc00880990206006400688990ad2116c04b818713e20d4406582fd080a13bc2668681160619240698012801b003c00c80110132040c006820f0006037c40981870e261fac407810f0b1a1b440568350801b006400880990c96007419c800d0536264c340801f005600cc01f80c70be60744213823503f205c40d4403f8672192c09680c88067082408c402b8032004404c801f003a22642b4811904120ce4006864b08b61a042668ad30ba20a6c05b813f029e07b43fc80af029217bc202869a803b007400fc0030e7d007610780110132000c081801784f61eb2007c0030022026401880110132006404b8017041e19ac0338003001d005e3358a9f00b6004a007c58b021d000e008809914a20064001840b082a15bc04b80130c92003c05d8a7e801f264c33f86810026174426f802a8007294400880990032296400b80a1001e000c06f810304120272001c00f003e15bc52c80110132192c05a80d51326091c34084df003a004c01985ef0b1616ac001886f020500ce00f864b002215bc0d88157001d0076325801f016a091c0a8856f0362003c52c801108e6055c44c83b901ca0eca007c01f0ade29640088099003a051405b81430066192c05a80d5048e1a0426f8013001e0544239839d076500ce52880df0022005c00e858b14b2026442880a0803b01442b785ef0106296400b801f0032004452882690132028416680bb13e21d1401780df0c960a6c0a480470d0204c40fc4017803e15bc00c8011013218fc31189110c4206c422d8473005609f40a88017028206dc463815d059a02ec027847f030e007400981b3119a02f404d83b4802f007c2b7863f036200ac310847308b600444888a59002e055c2f740178c7e09f430c80110132162c2d485af0006004c283847709be1a0417e8341067a005c06f89ab0526046437e873b0e8a10740e58353048218ec15781e90a5603bc0f281ae803f15bc52c801100fa23942398049011e000c01f805d00ea162c00f824302a2141c1da837b039614aa00fc01101320064472809708e600fc03a85af002615bc03e805d0c4618fc52c808f0006012403f82690bb6040c10e867d05fa120c0198029013e082c00f804f030e0d3204fc63f147e0adc06181b48067188c239815113560ed400b8033056a28fa03ac56f00fa00fc02e862300920064472809708e62964008809905a217bc463815104d20ed41f3807480bb020c0a085ee807f296447284730022023c00180490132116c03e856f0032028401f8083048617bc0a8858b076a01ac1bd811900b900fe00880990032296447284730142023c03e809f046a004404c8003117e00fc315821481431d3400e8830813f239423980110132296404780030ade00643248181031a17bc2f3810304d216fc12c809f002d023e024801911ca025c239807d0ade296400880990d72023c16885ef02a209a404183b5070e01d600986490022026400c82cd013e198c03a88c70966086a04fc09f01be27c43a6809d805e1d12047c8e50022026400c809708e629642c585ab016e16a4009808f0e9a1d1424c865a811f296400880990d7211cc00e82cd1062027c561865480bb1d343a28499047d012647280110132006404b847308b615bc52c8049013a090c2f7858b011e16ac05b85a90026017406586490c3207040fd82010a7a028426688f10d01028622889850bf61954418409f8c920a6c19c810d0d02045c242848302a9023e2398a590022000c008809913ca017603e807f013e040a01fc00302b2040a00cc08701a22264407801900221ddc02e82cd019e02e419c80df013219ac4f2808f007e03042ca874c811f004404c877700ba033c05c8019059a0d0405d822f01a200c44f2858b031e04bc047867b014208a400940d18022026402e80d0819f00640228255031200a205cc0b900ba004404c80cf01a30584018c0310e7d033e44c880e8173264c02e877700220264047867f0d02073c0f380b881930a6c16e80af01a1031e0b581fc81731744015822f0eee15640e385070032004402e82cd01321cfc18c801d101605840d0862104ee2a6c2eb80cf0836109c02d813501e6204c0d480fa811f15640e385070c0e192439f8319003a202c0b081a1153501760ba8255113200641648777002202643d6880f007305f412c80df0b7e192c063867e80331894101801101320064018c01d101500660ba873e8023004431f83490cd600c402e80190e0200e202ec0110c92191c1a4808706321eb445781c9058e0cbc5138279047a023a018c03100ba021e09188e480bb0a9c3bb80870e7e017413d804480bb00443bb864b01be0a9c043873f0e261884089845b00121074062830c80630a9c008864b01be1924323863f0c0a00c43bb831910260f44043873f00ba002413d820e810f004431f881305960b4c08386b9021e021c407808b8b2a094a02ec4990fd61c4c0118463018a28cc4ca841f0b160c4c07486f9161a0c5c1bd858d15ea203a018c0110c7e061452c800911ca116c32580df051a)) (q (ReplayFast.packedGroup 6 0x6400d881304a602dc2f485ef000200240c885050a2a22640a3823300be037c20e82b8800b1ddc00080050016001c00782c70022002401180c5026e205420e845f0692203c3f587ad00260a2c07680ff10260d4c122804d00de077c18d831d012100463bb8007001e0b1c008801e801f000c000801c8017000c000801d0016005c2b78151001d005e3bb8007058e002c008c0170009002e00081a7102a069c15e801f0012001c00281a7018a0114163800b083a284c245881301c6037c03185050432076403b87ac801700440058001034e2054460880e803f058412a4011800e000c0008011058e007604c806107c6060a008c005003a15bc008401d800a05440078011802e1dda005c0070ad2002c04c82c70022006200dc5690016026400380a90b7216a44f7835d0bde08e444c4019822600f2008c00b013215a40a88011001e1dda005c0030002002c0c140118ad205440078005000e0b1c00b400f80060004008400b8ad2044a002c003000a1d140b0800b11321d22005c003000a1d140b0825500021d3c03080990e6203043a689e50116000c39880050e8a058412a801b13c90016001800b000a1d22006c33f02be054a005c00100061d3c0308099001e094c05b8018800b0004001874f00c20264007825301821d340038731058e1cd40e3800b003a1cbc042817f05fa22140f481d5008a07640028295003e003448d401f85fa001c00080030e9e018404c82c70e6a0a2c060874d0c5a1cec2c585ef045e0724020833f01be11dc053401d800603043a680010e9e018404c800f04a618b4456801b8b1600660ca873e801f10b400180c10e9a00043a78061013218b400c87490b2a003c45680850e5d0066001800700021d3c0308099058e15a401e81510e7e004609180cc801f000c060874d00021d3c093800d8916066439f4007801e003404c80030002001c18f80f908d200240088a5f0e9d0046003800d01320c7c234800901f22a5c00740078032000440a800f000e003404c89630eba014c06f88c1039a28443d6400780022054001873f001a0264008805301be001c4078569025222ba003c00d0132001c20e82030011001e00385070022003404c805301be0004426800f102a18b447940078022006c006809900a6037c000884d0fd61c4c007881500061cfc02286290226116c004841d018a2bcc250849100c6142428588b106220c2c1bf80e7000d006e006809904a604f412f40118eba000c39f800d013200440b08009017e003a008c00d01320b4c0078001102a18a451387770aae15a43d6880f14ba094c0bd8884801f003c07c80110f5a000c0b982d28023004400780f910260b4c2838001102a000c0068099040600240eb841d00c6037a008c6b9001e03e4407400f8022006c35c800d01320024007880f00061d2400680990ade1f743db84d10e35006e008801b0c520c7c2b4880e803711a400880198d72203a008c01100a21dda008c00300221d3439f8003001a026404080dd0e5e0c7c22d84690dc61d12008c051001a026416980230006204c00980110eba01e417a842d149200944648a26802705e409080db0c8603c418c401188c21c4c2ac8507038e08ec00b804b009a075c00d8ae113ca14a406f80eb0b2e0e0406b86c10611003e001800102b61d3a006c00100c2000c0c186271029000e52880028017164c1be84a10bf214aa001c01110e6004400482cb05a6002c001800105161ddc40a800d01be014c007400d862a2202005c01102ea000c1538001059606943148045003203f41b48873001608bc1a3802104ee014c174847d10a6132c0a383e080170b2c0ba8629003203f40d2801d00060a9c08880f5001601640554003800605d40068013059618a400c80fd003e000c0ba800d00260b2c0d28629003203f400e8001045e008456c8276803f03643d6401d80fa05bc0884019834a01ec2f281930041004e00680118002026403088148007000c00081dd013201843de88751065000e0068001102a1eb4030809900da000c17a800f95c21d72006c001030a251404c82c900c21ef2001c18b1029000600880030eee0034000801f0026006404b8ae113ca1d742c58307118e12cc18c400d801a003c00e401180060af400e80130032004406f864b0002007c00680f710d2204c389877700aa01ac3d6825d15c2162c164829b005a1d740d681bc803b0b4c02280288023000c009841d0002007c15e808d0572204a000c01d0002037c00686b90592004c00c8011005700bc3dd4011803a004404c80190026003421680430002037c17f88850055007600880990032000c0098569001a10b402186b90592000406f801d0c7e067c01b80190026003435c800101be004404c80030ad210b402182c9003a18fc0cf817d15c21d4200ec0970f5a05f4015863f003900ae0178784803b27bc2dc821b060e0192000c00d0d720b2400187ad001a004c21680430ad2000c00c8011013200740f18001006200ac0f482a3001600c400688990d72042c08280190022026417e8aeb0066182c0598131026608d2019c0b70c9615a4009842d00061844298816701620f7c0a485ee806304040e2402b802215a432580990032000c0068013113210b4021801d000202dc05181bf012e116c015860d027606740a5841d0c9610b403482610cf6) (q (ReplayFast.packedGroup 4 0x16000800907c6004c004800b000a130c0b24005800a003400380130012003c0008003058e005c0768011102500360098003002a1d32002c013001604f412980010006001c00282c70012003c00b813900321cec04a80df03a60494013816d029a0aec38882bf00e201cc00640198026002c09e80010006001c00282c70012003c00b811b14220bf406f802700bd002e0008003000e001416380090026003c00b800b0046006431688c10e921fdc4c380ed09a212742478ae902ee235200cc013001210b41a480790006015c3a6401782720d2439a87bd004a1edc56682f511820222007c007058e004c09c800906920014000856904de003c3de80250f760d74173862d01be287c3758850801f002400181090e7e00240848001102a03b4004800702120af400582c7000a284406f8ae9001d004e004801314b2001c16387ad000a000c08e873e8027000c00382c70eaa04543ae80118012002c574828e8013001c1638005000600240088013002e292439740178012001400b8007018a0b1c00882730025005e002800100061d3c00a81c30e990056001808101b9004e1a480250eaa0b9c17a802b01bd00460028ae10011003e0f9823080171ddc52c8007058e1dbc0018005002a0022002c087000a15a4089800b000e003c16380050ad2) (ReplayFast.packedGroup 0 0x80050132018440a8003000a000404c8a590305))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724043 : (runProg 6 (evenMask 217) (s1724043,get4 s1724043 0) p1724043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h30 h36 h43 h56 h58 h64 h84 h90 h107 h120 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s1724043 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨(R u71 Z322 71),(R u120 Z1223 120),(R u101 Z2311 101),(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R Z571 u28 28) u140 140),Z1555,(R Z2486 u128 128),Z3901⟩,⟨Z774,(R Z1734 u36 36),(R u101 Z2729 101),(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u57 Z2074 57),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z369 71),(R u121 Z1279 121),Z2346,Z3380⟩,⟨Z611,Z1579,Z2541,Z3928⟩,⟨Z800,(R Z1788 u36 36),(R u120 Z2781 120),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4157,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1128,Z2154,(R u121 Z3136 121)⟩,⟨(R u26 Z454 26),(R Z1392 u123 123),Z2373,Z3635⟩,⟨Z679,Z1598,(R Z2615 u179 179),Z3949⟩,⟨(R u26 Z875 26),(R u101 Z1891 101),Z2817,Z4052⟩⟩,⟨⟨Z261,(R u71 Z1172 71),(R u43 Z2230 43),(R (R Z3205 u122 122) u128 128)⟩,⟨Z493,Z1498,(R Z2430 u107 107),Z3795⟩,⟨(R Z728 u143 143),(R Z1654 u128 128),Z2676,Z3971⟩,⟨Z924,(R u101 Z1933 101),(R u120 Z2895 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4104 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1032,(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121)⟩,⟨(R u71 Z332 71),Z1235,Z2325,Z3319⟩,⟨Z586,Z1559,(R u57 Z2493 57),Z3907⟩,⟨Z778,Z1752,Z2748,Z4000⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1100 u30 30) u150 150),(R u121 Z2109 121),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R Z410 u137 137),Z1353,Z2353,Z3386⟩,⟨Z628,Z1583,(R (R Z2565 u58 58) u178 178),Z3936⟩,⟨(R u1 Z830 1),Z1846,(R u120 Z2790 120),Z4036⟩⟩,⟨⟨Z141,(R u7 Z1139 7),(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨(R u26 Z460 26),(R u124 Z1430 124),Z2377,Z3651⟩,⟨Z699,Z1606,Z2633,Z3954⟩,⟨Z880,(R u101 Z1898 101),(R u120 Z2834 120),Z4056⟩⟩,⟨⟨(R Z270 u5 5),Z1182,(R u124 Z2263 124),(R (R Z3210 u122 122) u128 128)⟩,⟨Z499,Z1530,Z2439,Z3820⟩,⟨(R u71 Z742 71),(R Z1658 u128 128),(R u124 (R u120 Z2684 120) 124),Z3978⟩,⟨Z958,(R u101 Z1937 101),(R (R u120 Z2907 120) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4109 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1049 u5 5),(R u120 Z2054 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u7 Z339 7),(R u57 (R u26 Z1245 26) 57),Z2335,Z3327⟩,⟨Z595,Z1564,(R u57 Z2506 57),Z3914⟩,⟨Z788,Z1756,Z2762,Z4004⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1107,Z2128,(R u57 Z3111 57)⟩,⟨(R u65 Z431 65),(R (R Z1365 u28 28) u155 155),Z2362,Z3449⟩,⟨Z637,Z1588,(R Z2588 u122 122),(R Z3940 u84 84)⟩,⟨(R u65 Z847 65),Z1861,(R u120 Z2794 120),Z4040⟩⟩,⟨⟨(R Z164 u36 36),(R u7 Z1148 7),(R (R u43 Z2191 43) u171 171),Z3158⟩,⟨Z477,(R (R Z1469 u30 30) u157 157),(R u43 Z2388 43),Z3666⟩,⟨Z704,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2644 u123 123),(R Z3960 u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),Z1905,(R u120 Z2841 120),Z4063⟩⟩,⟨⟨Z290,Z1193,(R u124 Z2268 124),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u43 Z512 43),Z1540,(R (R Z2461 u64 64) u176 176),Z3854⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),Z2700,(R Z3983 u84 84)⟩,⟨Z976,(R u101 Z1941 101),(R u57 Z2919 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1060,Z2059,(R u57 (R u43 Z3013 43) 57)⟩,⟨(R u71 Z364 71),(R u57 Z1253 57),Z2341,Z3353⟩,⟨Z599,Z1569,(R u121 Z2525 121),Z3921⟩,⟨Z796,Z1761,Z2773,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4151,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1123,(R (R Z2142 u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u26 Z450 26),Z1373,Z2368,Z3610⟩,⟨Z652,Z1592,(R Z2593 u122 122),Z3945⟩,⟨(R u65 Z856 65),Z1869,Z2798,Z4045⟩⟩,⟨⟨(R Z190 u84 84),(R u71 Z1165 71),(R (R u43 Z2195 43) u171 171),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z487 u90 90),Z1494,Z2406,Z3746⟩,⟨(R u7 Z719 7),Z1637,Z2651,Z3965⟩,⟨Z917,(R u37 Z1912 37),(R u120 Z2888 120),(R Z4067 u36 36)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1210,(R u37 Z2281 37),Z3253⟩,⟨Z551,(R Z1547 u90 90),Z2479,Z3896⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),(R u37 Z2716 37),(R Z3988 u84 84)⟩,⟨Z989,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4101,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1023,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z327 71),(R u120 Z1224 120),(R u101 Z2313 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z572 u28 28) u140 140),Z1556,(R Z2487 u128 128),Z3902⟩,⟨Z775,(R Z1735 u36 36),(R u101 Z2732 101),(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4128,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1080,(R u57 (R u43 Z2080 43) 57),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z370 71),(R u121 Z1280 121),Z2347,Z3382⟩,⟨(R Z621 u5 5),Z1580,Z2544,Z3929⟩,⟨Z801,(R Z1813 u107 107),(R u120 Z2783 120),Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4160,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1129,(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨Z455,(R Z1393 u123 123),Z2374,Z3641⟩,⟨Z680,Z1600,(R Z2616 u179 179),Z3950⟩,⟨Z877,(R u101 Z1892 101),(R Z2829 u56 56),(R Z4053 u36 36)⟩⟩,⟨⟨Z264,(R u71 Z1174 71),Z2236,(R (R Z3206 u122 122) u128 128)⟩,⟨Z494,Z1499,(R Z2433 u107 107),Z3816⟩,⟨(R u71 Z736 71),(R Z1655 u128 128),(R u124 (R u120 Z2678 120) 124),Z3973⟩,⟨Z926,(R u101 Z1934 101),(R u120 Z2898 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u120 Z2049 120),(R u121 Z2942 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 (R u26 Z1239 26) 57),Z2329,Z3321⟩,⟨Z588,Z1560,(R u57 Z2497 57),Z3908⟩,⟨Z779,Z1753,Z2753,Z4001⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4133,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1102 u30 30) u150 150),(R Z2112 u107 107),Z3105⟩,⟨(R u65 Z415 65),(R (R Z1362 u28 28) u155 155),Z2356,Z3388⟩,⟨Z629,Z1584,(R (R Z2566 u58 58) u178 178),Z3937⟩,⟨(R Z833 u145 145),Z1849,(R u120 Z2791 120),Z4037⟩⟩,⟨⟨Z155,(R u7 Z1143 7),(R Z2169 u122 122),(R u121 Z3144 121)⟩,⟨Z467,(R u124 Z1439 124),Z2380,Z3661⟩,⟨Z700,Z1614,Z2636,Z3955⟩,⟨(R u26 Z882 26),(R u101 Z1899 101),(R u120 Z2836 120),Z4058⟩⟩,⟨⟨Z285,Z1183,(R u124 Z2265 124),Z3211⟩,⟨(R u43 Z500 43),Z1534,(R (R Z2456 u64 64) u176 176),Z3823⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u120 Z2685 120),Z3979⟩,⟨(R Z964 u84 84),(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128),(R Z4079 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4112 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,Z2055,(R u57 Z3010 57)⟩,⟨(R u7 Z340 7),(R u57 Z1248 57),Z2336,Z3328⟩,⟨Z596,Z1565,(R u121 Z2516 121),(R Z3915 u36 36)⟩,⟨Z790,Z1757,Z2770,(R Z4005 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1109,(R (R Z2138 u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z436,(R (R Z1366 u28 28) u155 155),Z2365,Z3469⟩,⟨Z644,Z1589,(R Z2589 u122 122),Z3941⟩,⟨(R u65 Z849 65),Z1865,(R u120 Z2795 120),Z4041⟩⟩,⟨⟨Z182,(R u7 Z1149 7),(R (R u43 Z2192 43) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z479,(R (R Z1470 u30 30) u157 157),Z2392,Z3668⟩,⟨Z705,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2645 u123 123),Z3961⟩,⟨(R (R Z912 u84 84) u90 90),(R u37 Z1907 37),Z2850,Z4064⟩⟩,⟨⟨Z291,Z1194,(R u124 Z2269 124),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z541 u107 107),Z1541,Z2468,Z3866⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),(R Z3984 u84 84)⟩,⟨Z977,Z1957,(R u57 Z2920 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1064,Z2064,(R u57 Z3014 57)⟩,⟨(R u71 Z365 71),(R u121 Z1274 121),Z2342,Z3372⟩,⟨Z602,Z1571,(R u121 Z2529 121),Z3922⟩,⟨Z797,Z1762,(R Z2776 u56 56),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4152,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1124,(R (R Z2143 u58 58) u170 170),(R u57 Z3123 57)⟩,⟨Z451,(R Z1389 u123 123),Z2369,Z3613⟩,⟨Z667,Z1594,Z2594,Z3946⟩,⟨Z859,(R u37 Z1874 37),Z2799,Z4048⟩⟩,⟨⟨(R Z191 u84 84),(R u71 Z1167 71),Z2223,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z489 u90 90),Z1495,Z2411,Z3749⟩,⟨(R u7 Z722 7),Z1638,(R (R (R Z2668 u36 36) u56 56) u60 60),Z3967⟩,⟨Z919,(R u37 Z1913 37),(R u120 Z2889 120),Z4068⟩⟩,⟨⟨(R u71 Z319 71),(R u120 Z1212 120),(R u37 Z2285 37),Z3257⟩,⟨Z564,(R Z1552 u90 90),(R Z2482 u128 128),Z3898⟩,⟨Z768,Z1712,(R u37 Z2719 37),(R Z3989 u84 84)⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4102,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1025,Z2011,(R u121 Z2939 121)⟩,⟨(R u71 Z328 71),(R u120 Z1228 120),(R u101 Z2317 101),Z3317⟩,⟨Z582,Z1557,Z2488,Z3905⟩,⟨Z776,Z1749,(R u101 Z2736 101),(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1097 u30 30) u150 150),(R u121 Z2096 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z386,(R Z1282 u90 90),Z2348,Z3384⟩,⟨(R Z625 u5 5),Z1581,Z2547,Z3930⟩,⟨Z803,Z1814,Z2786,Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1132 7),(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨(R u26 Z456 26),Z1426,Z2375,Z3644⟩,⟨Z682,Z1604,(R Z2618 u179 179),Z3951⟩,⟨(R u26 Z878 26),(R u101 Z1895 101),(R Z2830 u56 56),Z4054⟩⟩,⟨⟨Z267,(R u71 Z1175 71),Z2260,(R (R Z3207 u122 122) u128 128)⟩,⟨Z496,Z1528,(R Z2434 u107 107),Z3817⟩,⟨(R u71 Z739 71),(R Z1656 u128 128),(R u120 Z2679 120),Z3974⟩,⟨Z932,(R u101 Z1935 101),(R u120 Z2904 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1046 u5 5),(R u120 Z2051 120),(R u121 Z2943 121)⟩,⟨Z334,(R u57 (R u26 Z1242 26) 57),Z2330,Z3322⟩,⟨Z589,Z1562,(R u57 Z2499 57),Z3909⟩,⟨Z782,Z1754,Z2758,Z4002⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1103,Z2117,(R u57 Z3106 57)⟩,⟨(R u65 Z418 65),(R (R Z1363 u28 28) u155 155),Z2358,Z3390⟩,⟨Z631,Z1585,(R (R Z2567 u58 58) u178 178),Z3938⟩,⟨(R u65 Z840 65),Z1852,(R u120 Z2792 120),(R Z4038 u36 36)⟩⟩,⟨⟨Z158,(R u7 Z1145 7),(R u43 Z2183 43),(R u121 Z3149 121)⟩,⟨Z470,(R (R Z1441 u84 84) u90 90),Z2382,Z3663⟩,⟨Z701,(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2641 u123 123),Z3958⟩,⟨Z897,(R u101 Z1901 101),(R u120 Z2837 120),Z4059⟩⟩,⟨⟨Z287,Z1184,(R u124 Z2266 124),Z3226⟩,⟨(R u43 Z503 43),Z1535,(R (R Z2458 u64 64) u176 176),Z3824⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u124 Z2687 124),(R Z3980 u84 84)⟩,⟨(R Z966 u84 84),(R u101 Z1939 101),(R (R u120 Z2910 120) u128 128),(R Z4080 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4113 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1054,(R u120 Z2056 120),(R u57 (R u43 Z3011 43) 57)⟩,⟨(R u7 Z343 7),(R u57 Z1250 57),Z2339,Z3351⟩,⟨Z597,Z1566,(R u121 Z2519 121),(R Z3916 u36 36)⟩,⟨Z794,Z1758,Z2771,Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1113,(R (R Z2140 u58 58) u170 170),(R u57 Z3116 57)⟩,⟨Z440,Z1368,Z2366,Z3519⟩,⟨(R Z647 u69 69),Z1590,(R Z2591 u122 122),Z3943⟩,⟨(R u65 Z851 65),Z1867,Z2796,Z4043⟩⟩,⟨⟨Z185,(R Z1151 u151 151),(R (R u43 Z2193 43) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z481,(R (R Z1472 u30 30) u157 157),(R u43 Z2394 43),Z3670⟩,⟨(R u7 Z713 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2646 u123 123),Z3963⟩,⟨(R (R Z914 u84 84) u90 90),(R u37 Z1910 37),Z2858,Z4065⟩⟩,⟨⟨Z293,Z1196,(R Z2271 u107 107),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z545 u107 107),Z1542,Z2472,Z3868⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),(R Z3986 u84 84)⟩,⟨Z980,(R u37 (R u7 Z1962 7) 37),(R u57 Z2921 57),Z4090⟩⟩⟩,⟨⟨⟨⟨Z35,Z4121,Z35,Z35⟩,(R Z1072 u69 69),(R u57 (R u43 Z2067 43) 57),(R u57 (R u43 Z3015 43) 57)⟩,⟨(R u71 Z366 71),(R u121 Z1276 121),Z2343,Z3373⟩,⟨Z605,Z1572,(R u121 Z2532 121),Z3925⟩,⟨Z798,Z1763,(R Z2777 u56 56),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4153,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1126,Z2144,(R u57 Z3124 57)⟩,⟨(R u26 Z452 26),(R Z1390 u123 123),Z2371,Z3632⟩,⟨(R (R Z675 u30 30) u142 142),Z1595,Z2604,Z3947⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z2804,Z4049⟩⟩,⟨⟨(R Z192 u84 84),(R u71 Z1169 71),(R u43 Z2224 43),Z3193⟩,⟨(R Z490 u90 90),Z1496,Z2418,Z3756⟩,⟨(R u7 Z723 7),Z1643,(R u120 Z2674 120),(R Z3968 u36 36)⟩,⟨Z921,(R u37 Z1915 37),(R u120 Z2891 120),Z4069⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1217 120),(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z569 u28 28) u140 140),Z1553,(R Z2484 u128 128),(R Z3899 u84 84)⟩,⟨Z770,Z1729,(R u37 Z2720 37),(R Z3990 u84 84)⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4103 u36 36),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,Z2026,(R u121 Z2940 121)⟩,⟨(R u71 Z330 71),(R Z1229 u84 84),(R u101 Z2320 101),Z3318⟩,⟨Z584,Z1558,(R u57 Z2490 57),Z3906⟩,⟨Z777,Z1750,(R u101 Z2742 101),(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1098 u30 30) u150 150),(R u121 Z2100 121),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u1 Z398 1),Z1341,Z2351,Z3385⟩,⟨Z626,Z1582,(R (R Z2563 u58 58) u178 178),Z3935⟩,⟨Z804,(R Z1817 u107 107),Z2788,Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4167,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1137 7),(R Z2167 u122 122),(R u121 Z3142 121)⟩,⟨(R u26 Z459 26),(R u124 Z1427 124),Z2376,Z3645⟩,⟨Z683,Z1605,(R Z2620 u179 179),Z3953⟩,⟨(R u26 Z879 26),(R u101 Z1896 101),(R u120 Z2833 120),Z4055⟩⟩,⟨⟨(R Z269 u5 5),Z1177,(R u124 Z2261 124),(R Z3209 u122 122)⟩,⟨(R u43 Z497 43),Z1529,Z2435,Z3818⟩,⟨(R u71 Z740 71),(R Z1657 u128 128),(R u124 Z2681 124),Z3975⟩,⟨Z956,(R u101 Z1936 101),(R (R u120 Z2906 120) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1047 u5 5),(R u120 Z2053 120),(R u121 Z2944 121)⟩,⟨(R u7 Z335 7),(R u57 (R u26 Z1244 26) 57),Z2332,Z3324⟩,⟨Z594,Z1563,(R u57 Z2503 57),Z3910⟩,⟨Z787,Z1755,Z2760,Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1104,Z2122,(R u57 Z3110 57)⟩,⟨(R u65 Z424 65),(R (R Z1364 u28 28) u155 155),Z2361,Z3446⟩,⟨Z635,Z1586,Z2573,Z3939⟩,⟨(R u65 Z843 65),Z1855,(R u120 Z2793 120),Z4039⟩⟩,⟨⟨(R Z163 u36 36),(R u7 Z1146 7),(R u43 Z2185 43),(R u121 Z3150 121)⟩,⟨Z473,Z1447,Z2385,Z3665⟩,⟨Z702,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2642 u123 123),Z3959⟩,⟨Z909,(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120),Z4060⟩⟩,⟨⟨Z288,Z1187,Z2267,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u43 Z509 43),Z1536,(R (R Z2460 u64 64) u176 176),Z3825⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u124 (R u120 Z2690 120) 124),(R Z3982 u84 84)⟩,⟨(R Z967 u84 84),(R u101 Z1940 101),(R (R u120 Z2911 120) u128 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1058,(R u120 Z2057 120),(R u57 Z3012 57)⟩,⟨(R u71 Z363 71),(R u57 Z1251 57),Z2340,Z3352⟩,⟨Z598,Z1568,(R u121 Z2523 121),Z3920⟩,⟨Z795,Z1760,Z2772,Z4007⟩⟩,⟨⟨⟨Z87,Z4148,Z87,Z87⟩,Z1121,(R (R Z2141 u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u26 Z443 26),Z1372,Z2367,Z3608⟩,⟨(R Z651 u69 69),Z1591,(R Z2592 u122 122),Z3944⟩,⟨(R u65 Z853 65),Z1868,Z2797,Z4044⟩⟩,⟨⟨(R Z188 u84 84),(R u71 Z1163 71),(R (R u43 Z2194 43) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z484,Z1487,(R u43 Z2395 43),Z3696⟩,⟨(R u7 Z716 7),Z1633,Z2647,Z3964⟩,⟨(R (R Z916 u84 84) u90 90),(R u37 Z1911 37),(R u120 Z2886 120),Z4066⟩⟩,⟨⟨(R Z296 u69 69),Z1199,Z2276,(R (R Z3236 u64 64) u191 191)⟩,⟨Z546,Z1546,Z2474,Z3895⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),(R (R Z3987 u36 36) u84 84)⟩,⟨Z982,(R u37 (R u7 Z1971 7) 37),(R u57 Z2922 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4122,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1075 u69 69),(R u57 Z2070 57),(R u124 Z3098 124)⟩,⟨(R u71 Z368 71),(R u121 Z1277 121),Z2345,Z3375⟩,⟨Z609,Z1578,Z2537,Z3926⟩,⟨Z799,Z1765,(R u120 Z2780 120),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4156,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1127,Z2145,(R u121 Z3132 121)⟩,⟨Z453,(R Z1391 u123 123),Z2372,Z3633⟩,⟨(R (R Z678 u30 30) u142 142),Z1597,Z2607,(R Z3948 u36 36)⟩,⟨(R u26 Z866 26),(R u101 Z1890 101),Z2806,Z4050⟩⟩,⟨⟨Z247,(R u71 Z1171 71),(R u43 Z2227 43),Z3204⟩,⟨(R Z492 u90 90),Z1497,Z2424,Z3757⟩,⟨(R u7 Z725 7),Z1644,(R u124 Z2675 124),Z3970⟩,⟨Z922,(R u101 Z1932 101),(R u120 Z2892 120),Z4070⟩⟩,⟨⟨(R u71 Z321 71),Z1222,(R u101 Z2310 101),(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R Z570 u28 28) u140 140),Z1554,(R Z2485 u128 128),(R Z3900 u84 84)⟩,⟨Z771,Z1732,(R Z2722 u181 181),(R Z3992 u84 84)⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57),Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724043 ok1724043)
