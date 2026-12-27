import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2475552 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 117661166649416) (lf 286725) (lf 286725)) (lf 12282355879) (lf 8265082710607389065360) (lf 1153052362329948336)) (node (lf 1695903) (lf 16040452263) (lf 14832853203) (lf 141304358772929)) (node (lf 18143619751945) (lf 69823350956079) (lf 53332488618016) (lf 3342673)) (node (lf 53330676293663) (lf 114912455614661) (lf 7047274569) (lf 116558702215196))) (node (node (node (lf 2483200005) (lf 17047347326) (lf 2483200005) (lf 2483200005)) (lf 127554490237064) (lf 46734814781461) (lf 2056371)) (node (lf 14026940553) (lf 1450157) (lf 6510321741) (lf 3162383)) (node (lf 10404369013426501148690) (lf 140750441808032) (lf 9445746397716005191840) (lf 3342701)) (node (lf 123705863954585) (lf 876635) (lf 7449960547) (lf 125355869110316))) (node (node (lf 1188989885118226436) (lf 1053937981860438178) (lf 51682885648454) (lf 8523833451)) (node (lf 46730922074131) (lf 12550824083) (lf 1008927827197329564) (lf 3277089)) (node (lf 144131132739452940) (lf 117111747322053) (lf 15772442787) (lf 13422878792)) (node (lf 1335331) (lf 6241755205) (lf 15906726117) (lf 13087752250))) (node (node (lf 95118293049477) (lf 1062944631225090188) (lf 123709622509769) (lf 2089087)) (node (lf 1252017190694215698) (lf 1531963) (lf 123710025195679) (lf 3244351)) (node (lf 6375596059) (lf 1468220762757857351) (lf 1892455) (lf 10201194520)) (node (lf 55528357404677) (lf 909391) (lf 16040911023) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 5704933395) (lf 1007699)) (node (lf 3288473613) (lf 35737416605713) (lf 14967070875) (lf 3187075)) (node (lf 17593863929864) (lf 11732417495893935505438) (lf 123710025212065) (lf 3178845)) (node (lf 35736342732817) (lf 119311039013061) (lf 15638257893) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 10994736874783114616866) (lf 46734747664404) (lf 1126035161941164210)) (node (lf 7674638256168252833928) (lf 12953460881) (lf 51132995575837) (lf 3293455)) (node (lf 102814874558611) (lf 1728707) (lf 1859683) (lf 3309935)) (node (lf 123705863938201) (lf 1794253) (lf 16040943787) (lf 12886392896))) (node (node (lf 110511187370117) (lf 59926403964965) (lf 122610110881991) (lf 8255135803)) (node (lf 1946361877) (lf 409620) (lf 53332690034775) (lf 3211559)) (node (lf 121506840682637) (lf 117111478853765) (lf 59930162274341) (lf 14362402902)) (node (lf 11208532131) (lf 14832771277) (lf 15906676909) (lf 116560715481146))) (node (node (lf 918828891648401540) (lf 3288719399) (lf 123709622493337) (lf 69827176546366)) (node (lf 118207768879251) (lf 549471593488007194) (lf 140202699612375) (lf 3178821)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 495453140528185382) (lf 123155503644696)) (node (lf 15369281699) (lf 1958095) (lf 9372022478413690945710) (lf 13423370312)))) (node (node (node (node (lf 1335431) (lf 14362992726) (lf 1335431) (lf 1335431)) (lf 15637733541) (lf 14430150867) (lf 679987)) (node (lf 3288604689) (lf 11879702701) (lf 6510321755) (lf 3285391)) (node (lf 87971199107208) (lf 4362584112) (lf 123709890961617) (lf 3211615)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 15638241481) (lf 105564659515436))) (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 990910679573217476) (lf 16577781975)) (node (lf 3422724115) (lf 1466419) (lf 123709890978005) (lf 3211543)) (node (lf 120407194820755) (lf 55530505183301) (lf 7181492323) (lf 3219847)) (node (lf 106113677861009) (lf 1794243) (lf 7315742821) (lf 1695926))) (node (node (lf 13490069641) (lf 97318390292645) (lf 8191327264458147414166) (lf 16846250171)) (node (lf 1946329093) (lf 100617327796375) (lf 69825498701855) (lf 3309867)) (node (lf 990879889489084556) (lf 125907840311429) (lf 486445941139210276) (lf 17046757502)) (node (lf 15235113123) (lf 13758931085) (lf 1957999) (lf 126456320278586))) (node (node (lf 647199) (lf 7449468971) (lf 977398781112287384) (lf 9445881521099734106334)) (node (lf 100615985488019) (lf 137451504287914) (lf 9371954918371161129118) (lf 3227975)) (node (lf 14966579355) (lf 44535120453701) (lf 9076870068535266394278) (lf 94568469331996)) (node (lf 15369281669) (lf 12396576851988690042896) (lf 16040927409) (lf 14362894422)))) (node (node (node (node (lf 873787397950718084) (lf 15302516836) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637815461) (lf 14430134419) (lf 2023635)) (node (lf 10805715085) (lf 1450159) (lf 6241869853) (lf 3211529)) (node (lf 972865490711134344) (lf 12953452704) (lf 123709622460577) (lf 3342687)) (node (lf 88521357631641) (lf 647245) (lf 1925227) (lf 13892943916))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 120960776315076) (lf 1040507)) (node (lf 5570224147) (lf 12550856883) (lf 123709890928797) (lf 3195163)) (node (lf 1286173) (lf 55531042086981) (lf 15772459235) (lf 1491079)) (node (lf 7084274890716363292816) (lf 1679437) (lf 7315693613) (lf 15302312036))) (node (node (lf 86321394720901) (lf 792728653582860428) (lf 9076798001593970114710) (lf 999532)) (node (lf 83418980732527781374738436) (lf 135252212596886) (lf 105785658228184424664121374) (lf 3260721)) (node (lf 2214846487) (lf 8412670170696942895236) (lf 1062977070778040484) (lf 102264782405656)) (node (lf 55528357404707) (lf 1695823) (lf 13503584176538449985582) (lf 12885549120))) (node (node (lf 1433745) (lf 11879702699) (lf 6376104027) (lf 1153061708850118878)) (node (lf 7896026205551489900678) (lf 1126002723126591642) (lf 53332622934096) (lf 3260747)) (node (lf 18144022470681) (lf 360328107062231048) (lf 9076870067985174806694) (lf 13087506460)) (node (lf 161631296610338) (lf 15101206729) (lf 15638077617) (lf 17047249022))))) (node (node (node (node (node (lf 286739) (lf 123158724870216) (lf 286739) (lf 286739)) (lf 15503581351) (lf 1728595) (lf 1153052362061512880)) (node (lf 927837191354318982) (lf 1071953480082866342) (lf 16846135515) (lf 17248821441)) (node (lf 17593863946260) (lf 69823350956063) (lf 123710025212121) (lf 3162451)) (node (lf 18143888220177) (lf 119310502125765) (lf 7047258185) (lf 117658213859356))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 127555161342088) (lf 51132995510293) (lf 1859795)) (node (lf 11879587985) (lf 106114751766673) (lf 53332555702301) (lf 3211535)) (node (lf 87421711769747) (lf 140750441808032) (lf 9445746397716005126304) (lf 3211631)) (node (lf 123708011454623) (lf 1486246157188972620) (lf 7449960491) (lf 126455380754476))) (node (node (lf 84122371432581) (lf 1053944579064422562) (lf 51682885648406) (lf 8523833435)) (node (lf 1946329107) (lf 837769598262853778) (lf 995415378645057692) (lf 3178789)) (node (lf 88521223397517) (lf 125907840344261) (lf 1876069) (lf 1105999)) (node (lf 2617548835) (lf 7315497029) (lf 15906726061) (lf 109963645616186))) (node (node (lf 112711552835717) (lf 1062946280693858444) (lf 123709622509721) (lf 69827243532351)) (node (lf 1252047977422446610) (lf 279255615845777434) (lf 140202833862871) (lf 3277119)) (node (lf 4228112407) (lf 1468229558850879559) (lf 495453140528414790) (lf 13892780056)) (node (lf 6778298373) (lf 1712335) (lf 17114718383) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 14227767375) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 6107619411) (lf 1007667)) (node (lf 2214731785) (lf 1369129474381430828) (lf 9224371956933029675162) (lf 3195139)) (node (lf 88520954929289) (lf 11732696719070832476190) (lf 141302345490649) (lf 3244381)) (node (lf 53328528777233) (lf 128107668906181) (lf 15638257865) (lf 139648446742556))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318601250) (lf 50583239688212) (lf 17114783975)) (node (lf 1204243) (lf 1581233) (lf 6241820701) (lf 3326223)) (node (lf 120407060603027) (lf 1859779) (lf 6913040483) (lf 3342703)) (node (lf 106113677893777) (lf 1925325) (lf 16846250155) (lf 1597622))) (node (node (lf 13490004101) (lf 59926672416805) (lf 122610110881943) (lf 17114816747)) (node (lf 46731190542357) (lf 3355738132) (lf 69825498701915) (lf 3227943)) (node (lf 87971467575436) (lf 125907571875973) (lf 486445941139456068) (lf 15033491552)) (node (lf 11476967587) (lf 15906513101) (lf 15906480301) (lf 117660227125306))) (node (node (lf 253969) (lf 4228259887) (lf 119311307448473) (lf 69827176415294)) (node (lf 100615985504407) (lf 102816351084699) (lf 140202699612319) (lf 3227973)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 495452590436827174) (lf 125354526933016)) (node (lf 125905692565667) (lf 1712209) (lf 17248936173) (lf 1597519)))) (node (node (node (node (lf 1335443) (lf 15033172047) (lf 1335443) (lf 1335443)) (lf 11879637129) (lf 14698586323) (lf 67076786634802)) (node (lf 5436088337) (lf 106114751783085) (lf 53332555816989) (lf 3293443)) (node (lf 972865490711134344) (lf 4362584096) (lf 141302345474257) (lf 3244383)) (node (lf 53330676293657) (lf 8560262138234951729288) (lf 1908965) (lf 13087637548))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 120960776315090) (lf 16577781943)) (node (lf 5570207763) (lf 483379) (lf 123709890977949) (lf 3227927)) (node (lf 120409073901723) (lf 55531042054213) (lf 6913024035) (lf 10201653272)) (node (lf 123705863905425) (lf 1925315) (lf 59930565189677) (lf 14228570196))) (node (node (lf 13490135177) (lf 95119232770189) (lf 9076798002144061571222) (lf 16846119099)) (node (lf 46731190509573) (lf 135801968320663) (lf 69825364451415) (lf 3326251)) (node (lf 120956816408716) (lf 125908377182341) (lf 130307497681093) (lf 85772107743256)) (node (lf 8338730055520019054755) (lf 15906611405) (lf 69826438324327) (lf 139650460008506))) (node (node (lf 647215) (lf 4228243495) (lf 1008925627905540248) (lf 1153061709118619886)) (node (lf 118209782145171) (lf 137451504287898) (lf 1843297) (lf 3162443)) (node (lf 14966579351) (lf 40136939708425) (lf 8781695141208057757862) (lf 12215091228)) (node (lf 125905692565637) (lf 14027432137) (lf 17248919761) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 15435874383) (lf 1089541) (lf 1089541)) (lf 96768164659336) (lf 14698569875) (lf 2023603)) (node (lf 14026940557) (lf 12953460911) (lf 53332555767885) (lf 3227913)) (node (lf 118757994471560) (lf 17181450416) (lf 141302345441441) (lf 3309923)) (node (lf 106113677910173) (lf 745549) (lf 7449976939) (lf 116559775957036))) (node (node (node (lf 40133852209157) (lf 126459138850916) (lf 40133852209157) (lf 40133852209157)) (lf 129205167055019) (lf 1761367) (lf 1007723)) (node (lf 10403111059) (lf 12282388643) (lf 123709890863261) (lf 3244315)) (node (lf 18143888236565) (lf 11953868503918762827780) (lf 15369789603) (lf 12483354682)) (node (lf 8264866511433774596240) (lf 5436448837) (lf 59930162339885) (lf 15436529766))) (node (node (lf 95117487743109) (lf 1062946280693907620) (lf 123709622509781) (lf 999516)) (node (lf 1237015) (lf 1107986125593821334) (lf 105785658223678075989245982) (lf 3309873)) (node (lf 4228128799) (lf 8412670172895966150788) (lf 1044961022799544484) (lf 105563317338136)) (node (lf 6778298403) (lf 663631) (lf 16040943847) (lf 13893107776))) (node (node (lf 1695889) (lf 11879702695) (lf 6241869907) (lf 1148555360443678942)) (node (lf 1253401) (lf 35738356244527) (lf 53332622934048) (lf 3293515)) (node (lf 35736342749213) (lf 468414498119122952) (lf 1908841) (lf 109961632350236)) (node (lf 11745419427) (lf 123709085524113) (lf 1153052362330144976) (lf 13422420040))))) (node (node (node (node (node (lf 141839281831940) (lf 125357748158536) (lf 141839281831940) (lf 141839281831940)) (lf 15503646887) (lf 5839167571) (lf 1153051262549885104)) (node (lf 1187857) (lf 1450033) (lf 14832853147) (lf 141304291655872)) (node (lf 13745371906056) (lf 69823216705583) (lf 123710025212113) (lf 3227987)) (node (lf 35736342732825) (lf 110514274869385) (lf 15638257893) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 127555161325704) (lf 50583239802948) (lf 1859763)) (node (lf 14027071633) (lf 12953460909) (lf 6510321693) (lf 3244303)) (node (lf 102815008792731) (lf 1614019) (lf 9445746397715736690848) (lf 3244399)) (node (lf 88521223381137) (lf 1695949) (lf 16040960235) (lf 139649520484396))) (node (node (lf 9731907717) (lf 1417261) (lf 47834259308566) (lf 8523833403)) (node (lf 46731190509587) (lf 3422855189) (lf 1008927826794610844) (lf 3227941)) (node (lf 121506840682651) (lf 112713432342661) (lf 59930162520101) (lf 1695879)) (node (lf 2885984291) (lf 7315628109) (lf 130307900350637) (lf 12482895930))) (node (node (lf 112711552966797) (lf 1433647) (lf 119311441666201) (lf 69826438225983)) (node (lf 87421443301523) (lf 549473243359494186) (lf 123710025162911) (lf 3326271)) (node (lf 6375596055) (lf 1468229559387799623) (lf 495453140528414758) (lf 116558433779736)) (node (lf 10773348923200854310916) (lf 1695943) (lf 140203773485287) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 14228774996) (lf 1597573) (lf 1597573)) (lf 11879637157) (lf 5839151123) (lf 811091)) (node (lf 3288473609) (lf 1369121227842879504) (lf 1810525) (lf 3227907)) (node (lf 119307817394327) (lf 1581121) (lf 123710025179297) (lf 3277149)) (node (lf 53330676293661) (lf 8560262142083443769540) (lf 1908967) (lf 12215222316))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 96218878664867) (lf 119311307530437) (lf 17114783959)) (node (lf 1543675923) (lf 1450129) (lf 6241755165) (lf 3178773)) (node (lf 120409073885339) (lf 1613893) (lf 7181475939) (lf 3252619)) (node (lf 123705863938193) (lf 1794255) (lf 9224444023324234498218) (lf 13423263816))) (node (node (lf 10268844169) (lf 216197523944275980) (lf 122609976533143) (lf 17114816731)) (node (lf 1677893637) (lf 3355738132) (lf 69825498701911) (lf 3309863)) (node (lf 990879889489084556) (lf 125908377247941) (lf 486445941139456036) (lf 15301927012)) (node (lf 11476983971) (lf 14832738501) (lf 130307497500845) (lf 123157785346106))) (node (node (lf 647185) (lf 7449485359) (lf 123709622395033) (lf 141304358985967)) (node (lf 118208171548823) (lf 138001260044443) (lf 140202699579551) (lf 3342661)) (node (lf 14966595743) (lf 8486466157489704943750) (lf 131407143297191) (lf 126454038577176)) (node (lf 11611185285) (lf 53331750395977) (lf 16040960209) (lf 1695939)))) (node (node (node (node (lf 1597587) (lf 15034081376) (lf 1597587) (lf 1597587)) (lf 15637733513) (lf 14295916691) (lf 2056439)) (node (lf 5436219409) (lf 11879702701) (lf 6241869909) (lf 3326211)) (node (lf 118757994471574) (lf 4362469408) (lf 123709890896033) (lf 3277151)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 15638241481) (lf 109962706092076))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 118761551708356) (lf 16577650871)) (node (lf 1812127763) (lf 417827) (lf 121510733455517) (lf 3277079)) (node (lf 120409073868947) (lf 46734143692805) (lf 13060772241828668530722) (lf 10470088732)) (node (lf 123708011454617) (lf 1925339) (lf 7315742765) (lf 14362787926))) (node (node (lf 7379382255801213173892) (lf 130303739125925) (lf 9076770979996205891734) (lf 8255283293)) (node (lf 5704491029) (lf 100617260679318) (lf 69825364418591) (lf 3178801)) (node (lf 120957017759884) (lf 7822338331541218279556) (lf 130307497435301) (lf 94568200896536)) (node (lf 1351717) (lf 14832738445) (lf 69826438291503) (lf 13087801408))) (node (node (lf 1216014783430770704) (lf 7449468967) (lf 1008925627771322520) (lf 1153061709118619870)) (node (lf 118209782210711) (lf 137451504222362) (lf 53332690051153) (lf 3195211)) (node (lf 999887088878043286) (lf 44535120437257) (lf 9076843046387410583718) (lf 102265050841116)) (node (lf 1026915284114751620) (lf 15101206733) (lf 17248886993) (lf 15302418532)))) (node (node (node (node (lf 1409359877) (lf 15436734566) (lf 1409359877) (lf 1409359877)) (lf 127555161342116) (lf 1744981) (lf 2056419)) (node (lf 10805715081) (lf 12953460909) (lf 6510321749) (lf 3326217)) (node (lf 1269787) (lf 17181450400) (lf 9445746397716005191888) (lf 3178861)) (node (lf 123705863954589) (lf 745551) (lf 7315742819) (lf 117659287601196))) (node (node (node (lf 40133852274697) (lf 139653278580836) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 52232641470487) (lf 1007707)) (node (lf 945853788618670227) (lf 12282388627) (lf 121510330736797) (lf 3326235)) (node (lf 51129237069845) (lf 11953940561512800755716) (lf 15772475619) (lf 12886007872)) (node (lf 8265006124671624773776) (lf 6241787981) (lf 7315497005) (lf 17047142526))) (node (node (lf 95118293082253) (lf 8707655931444491223180) (lf 119311441764553) (lf 8188166236)) (node (lf 47830433718291) (lf 135252212498582) (lf 123710025195735) (lf 3326257)) (node (lf 6375612447) (lf 1630279) (lf 1062975421309026468) (lf 13087473688)) (node (lf 3020201989) (lf 647239) (lf 17114718443) (lf 116561118134336))) (node (node (lf 1302663) (lf 11745452199) (lf 6241869851) (lf 17249067233)) (node (lf 18143619768341) (lf 35738356244511) (lf 436900847076114464) (lf 3342667)) (node (lf 53328528793629) (lf 468418346611163144) (lf 7047274597) (lf 10469629980)) (node (lf 12282290339) (lf 14027399313) (lf 1153052362330144944) (lf 13893173320))))) (node (node (node (node (node (lf 1106053) (lf 126457259802696) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 6107603027) (lf 1007715)) (node (lf 2214731789) (lf 35737416622125) (lf 14967070931) (lf 3162371)) (node (lf 17593863946248) (lf 69823216705567) (lf 141302345490653) (lf 3277139)) (node (lf 53328528777241) (lf 119311039013063) (lf 128108608659657) (lf 125354795368476))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 50583239802900) (lf 1728691)) (node (lf 14027202705) (lf 11879686289) (lf 6241820749) (lf 3260687)) (node (lf 120407194837147) (lf 1630403) (lf 9445746396616225063072) (lf 3285391)) (node (lf 106113677893785) (lf 1679555) (lf 15906726059) (lf 12483739706))) (node (node (lf 10268778629) (lf 59926672416811) (lf 51682885550102) (lf 8255266875)) (node (lf 5704425491) (lf 409636) (lf 1826911) (lf 3309861)) (node (lf 121506572230797) (lf 125908377215173) (lf 59930430971941) (lf 14228185172)) (node (lf 6644080675) (lf 14027432133) (lf 15906676941) (lf 13893058618))) (node (node (lf 918820095555379332) (lf 3288719403) (lf 123709622493385) (lf 69827176546398)) (node (lf 100615582834835) (lf 549473243359494170) (lf 140202833862815) (lf 3350935)) (node (lf 6375858207) (lf 127008023060679) (lf 468430992672604198) (lf 117657945423896)) (node (lf 11611185315) (lf 1827023) (lf 140203773452463) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 14362001487) (lf 1204359) (lf 1204359)) (lf 11208532105) (lf 12470404365078758055954) (lf 811059)) (node (lf 5435957257) (lf 11215908654132681342992) (lf 53332555817045) (lf 3252619)) (node (lf 119307280507017) (lf 35738356162593) (lf 123710025113761) (lf 3342685)) (node (lf 35736342700049) (lf 7969930299079227113608) (lf 15638257865) (lf 102266124582956))) (node (node (node (lf 882795696314450053) (lf 125358687682646) (lf 882795696314450053) (lf 882795696314450053)) (lf 102816082665643) (lf 121510599237829) (lf 17114783927)) (node (lf 1812111379) (lf 12953460881) (lf 105180088500219139439820828) (lf 3227925)) (node (lf 102815008776339) (lf 46734412161093) (lf 6778806307) (lf 3187075)) (node (lf 123708011454621) (lf 1925327) (lf 1941613) (lf 1491023))) (node (node (lf 110511187435657) (lf 486415151055273996) (lf 9076798002144061571270) (lf 17114816699)) (node (lf 5704458261) (lf 294932) (lf 53332690001951) (lf 3326247)) (node (lf 120957017759898) (lf 117111747289221) (lf 468429893160960036) (lf 15436144742)) (node (lf 12013854883) (lf 15906480325) (lf 1067481769849749676) (lf 125356808634426))) (node (node (lf 385055) (lf 4228243499) (lf 1008925627905638600) (lf 141304358887647)) (node (lf 118209782161559) (lf 102816283967642) (lf 8265145767599913156766) (lf 3211591)) (node (lf 10671579287) (lf 1646665) (lf 9076870068535266394310) (lf 139648178307096)) (node (lf 15369347237) (lf 53331750363153) (lf 17248936169) (lf 14228676692)))) (node (node (node (node (lf 1597603) (lf 15301640271) (lf 1597603) (lf 1597603)) (lf 11879620745) (lf 14698602707) (lf 2023651)) (node (lf 2951695242168969035784) (lf 12953460911) (lf 51133398294557) (lf 3350935)) (node (lf 118757524684936) (lf 141300197630113) (lf 141302345474209) (lf 3318163)) (node (lf 87046200935750735069642768) (lf 8560262142083443753096) (lf 1908937) (lf 11543371820))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 120960574963908) (lf 2056315)) (node (lf 3422740499) (lf 417811) (lf 123709890928845) (lf 3326231)) (node (lf 981871590655615122) (lf 55530236715013) (lf 15504023779) (lf 11543830572)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 7315693645) (lf 15033876576))) (node (node (lf 9887797121271134789636) (lf 130303739125901) (lf 9076798002144061472918) (lf 8188166236)) (node (lf 5704425477) (lf 135252212596902) (lf 105784551419033653416149022) (lf 3244337)) (node (lf 2214846491) (lf 8412634141899923931268) (lf 1062977070778040516) (lf 12215058456)) (node (lf 3020202019) (lf 8707854109071898083468) (lf 13503516619794991923246) (lf 109964048269376))) (node (node (lf 1302673) (lf 7449600047) (lf 1794139) (lf 1153061709118554334)) (node (lf 7895918115861830975622) (lf 1126002723126591642) (lf 53332690051105) (lf 3244363)) (node (lf 1318945) (lf 468418346611163204) (lf 9076870068535266164902) (lf 105563585773596)) (node (lf 1368103) (lf 14027432081) (lf 17248886961) (lf 15436636262)))) (node (node (node (node (lf 2483101701) (lf 17046683727) (lf 2483101701) (lf 2483101701)) (lf 1044931881714614408) (lf 51132995624981) (lf 2056403)) (node (lf 11879456905) (lf 11879686289) (lf 53332555767837) (lf 3244301)) (node (lf 10404368998033204142098) (lf 140750441808032) (lf 8302034753247350751392) (lf 3244397)) (node (lf 106113677910169) (lf 876623) (lf 7315742763) (lf 123156845821996))) (node (node (node (lf 1188963496839159812) (lf 139653412798566) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 837765199746654370) (lf 52232641372183) (lf 1007675)) (node (lf 1677893651) (lf 12550824099) (lf 1008927827197329612) (lf 3178785)) (node (lf 51129505521685) (lf 11953940565911115702276) (lf 15504007331) (lf 1597575)) (node (lf 8265006124671624741008) (lf 7315529805) (lf 13429720636300764741676) (lf 105565599039546))) (node (node (lf 112711552868493) (lf 1062946280693907596) (lf 119311441764505) (lf 884828)) (node (lf 47830836387863) (lf 1107986125593821334) (lf 140202833862875) (lf 3211583)) (node (lf 2080595991) (lf 56630687899719) (lf 1062977070777794724) (lf 109961363914776)) (node (lf 6778363941) (lf 778319) (lf 17114718439) (lf 117660629778496))) (node (node (lf 1433759) (lf 16040452267) (lf 14967087323) (lf 17249067201)) (node (lf 18143619768329) (lf 69823350956091) (lf 53332622835744) (lf 3178833)) (node (lf 35736342749209) (lf 468418346611146760) (lf 57731273498697) (lf 13892812828)) (node (lf 15503515811) (lf 15101206673) (lf 1071986469257216176) (lf 116561655005256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ea420c3470861 0x62421c4930992 0x72c12083b38766 0x16341028222908b) (w 0x6b40ce8082908f 0x192c32683b69093 0x213624684369097 0xa34350872f0da9)) (q (w 0x213e04886d580ea 0x1962428c2a10bf9 0x28410f48538c7e 0x1434b869490ab) (w 0x215e2d786588d2b 0x1bda42cc3b50985 0x141d1868d0e5a 0x217615982c690b7))) (q (q (w 0x14346c68f0d19 0x1a2c39886a28d1f 0xc4a42fc00500ea 0x2843024861831a) (w 0x218e2c982ad044a 0xab4432c05d04c5 0x21a61ff852290cf 0xb22435c1930625)) (q (w 0x18bc33a486d8566 0xab4026822290df 0x21ce2d7865c90e3 0x6dc0414875891a) (w 0xa8410e48778346 0x21ee152831e90f3 0xb1a43ec1cd0415 0x174054487f83be)))) (q (q (q (w 0x220e0ea82c69103 0x2012442c4a509f5 0x1a5c35548878b26 0x123432f46ab80ea) (w 0x67c19048898b5e 0x6cc041488b8556 0xb1c0ea8224911b 0x2246255865a911f)) (q (w 0x113a449c4150865 0x12cc1db48958822 0x26c30248978976 0x22662e482a704c6) (w 0x6244dc41108a5 0x16242b8489d857a 0x164c2ac489f8a6e 0x228e0c684fa9143))) (q (q (w 0x104422a48a5893e 0x22a625c8432914f 0x22ae311842d0ab5 0x1bd2456c32d0869) (w 0x1d41d186a30e62 0x22c60b88136915f 0x62459c2ab0c05 0x2f23e0c7c10e76)) (q (w 0x203404148b5882a 0x188c21848b78e8e 0x14ac2be854e9173 0x22f61fc83949177) (w 0x122a3f7c7ef0031 0x11ac08b48bf89c2 0x7bc2ca821e9183 0xa8415587909187))))) (q (q (q (q (w 0x1ac439886b8918b 0x231e31684528d73 0x23261fc86830c09 0x10a2465c5c9054a) (w 0x188c21a48cd880a 0x23462098432919f 0x89411181c903e9 0x235614b808291a7)) (q (w 0x235e14b82010445 0x23660fe82bb05a9 0x236e16a861b05b9 0x233441648dd8402) (w 0xc94193839291bf 0x18bc33948e18032 0x2396462822491c7 0x239e0fe82bb05b5))) (q (q (w 0x156a474c1fb043d 0x185417948eb868e 0x196a477c2d911db 0x18fc32d48f18c12) (w 0x23d60fe801891e7 0x23de31c85b90cb1 0x209247cc64f05f1 0x237e236846511be)) (q (w 0x88247dc01f059d 0x18bc16c48fd840a 0x24060f4822091ff 0x240e16082bf0031) (w 0x241623681a90231 0x241e15081ef0449 0x892484c2010105 0x10ca485c2230392)))) (q (q (q (w 0x167c115490d8c46 0xb52115c24d049e 0xa44041424d8402 0x243e266866a849f) (w 0x1adc1d186970df9 0x237e23588de8d2f 0x244615c812511dd 0xbda489c4110865)) (q (w 0x23418a49158466 0x246630f8452922f 0x227248dc1250105 0x18b433a489d8576) (w 0x74167491d89c6 0x247e12b8150803b 0x22d2490c6f50745 0x8bc04149238252))) (q (q (w 0x249e1a38556924b 0xbc248dc22f1235 0x4941794929845e 0x24b649480831257) (w 0x1f82497c60b0cb5 0x180a498c1a70352 0xb92499c5e30532 0x184421449358c8a)) (q (w 0x24e606789378592 0x24ee1bd808f06ed 0x13c249ec4050885 0x152a49fc1710912) (w 0x19622d0c59b0b42 0x122433d49418c72 0x163c1b4494385e6 0x1cc4345494586da)))))) (q (q (q (q (q (w 0x2526295854c928f 0x1a2634486f30745 0x19ca46ac2af11a9 0x8142b8494b8c3a) (w 0xd241c9494d8bbe 0x14e42ab494f8092 0xa6404149518b82 0x25560bb831292a7)) (q (w 0x255e26e8417089d 0x25662ed853d0add 0x256e0f883530ab5 0x14dc1a385870ab5) (w 0x257e1a6843092bb 0x25860f981eb0031 0x364343872f0d59 0x28c04146ad800a))) (q (q (w 0x7c411040a382da 0x1a9c39386e292c7 0x259603a830b0dc7 0x259e0d882a90641) (w 0xeda4b4c485026d 0xbca4b5c3d30b4e 0x33c167496d8572 0x194c0b7813692df)) (q (w 0x19624b8c2f105de 0x25d62a689738c0e 0x18c41b385870ae9 0x3bc16d49778a6e) (w 0x22360d0888c92f3 0x156c1e7802906a9 0x256c0f882210ab2 0x1974303854c92f7)))) (q (q (q (w 0x25fe06d810292fb 0x90a4c0c34b0ab5 0x98a4c1c27d039a 0x7dc2b3498580ca) (w 0xe8c34886f8930f 0xb5a37cc70d0d23 0x42c10d498983fa 0x26360bb83149317)) (q (w 0x21b24c7c0ef05b1 0x33c214499181aa 0x265603281549327 0x15624cbc5890ab1) (w 0x10aa4ccc61d0b2a 0xccc466499b8666 0x35424f899a933b 0x267e07784549337))) (q (q (w 0xc4a4d0c4050849 0x1bdc1d149a3830a 0x269607982da8def 0xc524d3c405084d) (w 0x1cbc35049a9831a 0x26ae1f880750dfe 0x9824d6c0ef022d 0x77c42e49af80ca)) (q (w 0x26ce29585629363 0x20a351c6a300e9 0x159a4dac2a30526 0x184421349b786be) (w 0x109a4ddc2cb1373 0x127421349bd8c12 0x14c4299885a937f 0x1976305865c9383))))) (q (q (q (q (w 0x23724e1c61505ad 0x33c084497f92fe 0x271e328896c938b 0x197a4e4c0c90591) (w 0x1bf41d149cb8b5e 0x2736252865a8dfb 0x104423949cf8c7e 0xb224e8c4370872)) (q (w 0x274e06a89b99372 0x13c24eac29d0635 0x275e22a8457082e 0x276631585df0add) (w 0x111234dc72d0d35 0x14c11149db81b6 0x1bae39686ea93bb 0x277e39786870009))) (q (q (w 0x278602e81a502a9 0x11024f1c6390cd5 0x53a4f2c40b0992 0x79c0f680190252) (w 0x27a611981d293cf 0x27ae0f3823304b1 0x17a22d4c5a90481 0x21ba4f6c5370a72)) (q (w 0x1efc3f387a90c9e 0x27be49782c890df 0x12344f8c0cf1371 0x18bc2ac87b893e7) (w 0xaac19049f58c2e 0x27e629b89d893ef 0x258a4fdc6390cb5 0xea426049638096)))) (q (q (q (w 0x16442ab44c1898a 0x27f649782c6898b 0x27fe1d383b1097d 0x27f2500c4050889) (w 0x18242124a03891a 0x27f2503c65b140b 0x282e3f18a0983be 0x1304506c1a713ed)) (q (w 0x1daa507c67f083a 0x27cc5058a0f1412 0xf8c3014a0b891a 0x272c2af4a0f87d2) (w 0x27f450381d5065a 0x27f62468a0b0b26 0x1704505c5390ab1 0x2162509c5931423))) (q (q (w 0x35416448598756 0x285e06a89a6942b 0x19f42f18877063d 0x185433b4a198556) (w 0x19f450c86778cf2 0x19e428483208cf3 0x1d8c39982ab0cfa 0x286602680a88cf3)) (q (w 0xaac33c81b50645 0x27f44f9867d0f52 0x286e1af84448cf3 0x23d250ec0ef0231) (w 0x227416c82d701ce 0xb6247ac62f008e 0x178c310808301d6 0x287e31786770cea))))))) (q (q (q (q (q (q (w 0x28641ea884b0ce9 0x14442818a1f055a 0x1cf447a862f0236 0x287a281c7d50fb6) (w 0x1f6c28185090366 0x6d44fb45038e7a 0xc82281c5030a23 0x212e28484e711aa)) (q (w 0xb5c10088770639 0x1d8c42586750c42 0x19f4281875b0e66 0x27f44f986790c5e) (w 0x235427386768a07 0xc94193838c8cf3 0x23d606d84429097 0x27f6240847f089d))) (q (q (w 0x28660d381b50981 0x18141e985a5076d 0x80416b45a58c06 0x28862c9855e943f) (w 0xb6416b80eb1211 0x288e15583189213 0x1dbc512c41d1432 0x28a624689fa944f)) (q (w 0x27ec3f34a27944e 0x12344f98503144e 0x27ce07484528a07 0x108630684210a9d) (w 0xbc2513c6090cad 0x240c17b4a2b846e 0xeda516c061028e 0x246433a4a2f8ca2)))) (q (q (q (w 0x246631684e308c2 0x21dc518c5e30ced 0x170c3004a338a12 0x165c2d24a358bba) (w 0xa942cb8a0e946f 0x28e60bb831e941f 0x19e43cc8793146d 0x1e4c25988970bba)) (q (w 0x19e61fc87990e6e 0x1eac44b89d30ee5 0xa9451a8a0f091a 0x180a51bc68307f2) (w 0x1dc251dc58b0bbe 0x123451b867913a6 0x28a43d246798d06 0xd6c1cb46798cf2))) (q (q (w 0x12344f7484b9096 0xd6e192835a946f 0x225c06a80cf0ea5 0xd6c1c88327146e) (w 0xf4c20e884b08da 0x212e1fc85970c0a 0x212c51ec1ed0449 0x165c30288cb0b86)) (q (w 0x1a0c1fc82a5141e 0x1d7444b87529097 0x14c51b80d5019e 0x165c30285c31096) (w 0x1a0c50782a507f2 0xf5402e84c29097 0x212c33c44c38152 0x212e1fe88808cf3))))) (q (q (q (q (w 0x1f343e984cd0f95 0xe941d684be9103 0x120c24282f29197 0x52c03089028907) (w 0x97a507c4850906 0x12fc1ea814b1236 0x232c4ff84c1141e 0x246c1e984be9237)) (q (w 0x246e4ff84c1141e 0x28de15281ab1095 0xbd617a862105dd 0x66c0418a3f845e) (w 0x1304465891b028a 0x123447987a71237 0x252c4ec4a41883a 0x7544dd494b8bbe))) (q (q (w 0xd4399821f019e 0xa9424685971482 0x276620e84c1146e 0x276251bc5af04c5) (w 0x29024ecc679144a 0x27640188051054a 0x159a33cc6790f1a 0x1c9c35349d9887e)) (q (w 0x1b8e37180748d4f 0x1146228861908ad 0x115e1f383e30a49 0x3b607684e508a1) (w 0x97a512c5e50ce5 0x19e43d4487390e6 0x249412f46798a06 0x5260a481a50332)))) (q (q (q (w 0x24962e481ef0abd 0x1afe350872f0d7d 0x290620e8a190631 0x7b400c4a438f52) (w 0x4a44f583d3130a 0x174507814b097e 0x246e4ff891b0356 0x13c2522c41d0982)) (q (w 0x114422a847f0c5a 0x26fc20184050e92 0x1f43a58733019e 0x11d45228033006e) (w 0x1ea420e88cb1486 0x11d63d4829d0cf2 0x2882278c6bf00e9 0x23cc3d346bf8b5e))) (q (q (w 0x11d623a848d1443 0x290e33f85df0bf9 0x186c15f85a90ce5 0x235409282f505e6) (w 0xa6e327829b0cfe 0x11d628184750f19 0x160c19984210849 0x52c09489610fc6)) (q (w 0x1cf43ea81d51376 0x25842e1826092c3 0x1efc11b8651145a 0x1ddc44b81a911e6) (w 0x1f6c39e87d713a6 0x11d433c848d0faa 0xa94341832284c3 0x291620e8a190647)))))) (q (q (q (q (q (w 0x8dc3288a2d04bd 0x134c4574a2d912e 0x291423a4a4789aa 0x27c43ad426184c2) (w 0xc8a522c261091a 0x164c40c4323835e 0x195c35f87869493 0x754304832d0666)) (q (w 0x33c4dd84270856 0xc8c4e987530ef6 0x98433c8475148a 0x164c3024261891a) (w 0x19e630d82f088eb 0xc820e7c1cf0c51 0x9843c646bf8536 0x9c26142618a06))) (q (q (w 0x12fc13180190792 0x8cc4b581450252 0xbcc24182a700ba 0xae4327892d05e2) (w 0x157a261c8cb13fe 0x23cc3df496b8b92 0x98424684c3148b 0x1d6a261c73d083a)) (q (w 0x25844dd8149019e 0x12fc1ea898503aa 0x1cf420e88cb0906 0x195c2d782610572) (w 0x123426187e70c72 0x17a20a4c503118a 0x180412f858b04fe 0xeac1e483d50b4a)))) (q (q (q (w 0x232c4ff8483097e 0x1f5c46282b9083a 0x123432b85af0292 0x1f9c31c86850a06) (w 0x123452282610986 0xa7420e891a8293 0x130e06789ba8907 0x120c019803505a9)) (q (w 0x33c08144838572 0x237406d88f30eb2 0x28640d5819b0106 0x123420e831902ee) (w 0x524241841d1196 0x23cc39d45a584c2 0x1cec14e85a48e77 0x524130848d0906))) (q (q (w 0x12345168a448293 0x170c39e87db0faa 0x5243ed87d5112e 0x16962ee86728907) (w 0xae439dc6511455 0x188c30f85ac912f 0x14c07789049197 0x246e029811a920b)) (q (w 0x120e24185031189 0x120a4b0c0ef08a1 0x23ca0a4c1490646 0x274c3bb4323891a) (w 0xc6a241c149091a 0x107426083190a2e 0xf4c1ea825e8983 0x18d407a82d887ab))))) (q (q (q (q (w 0x120c14e84c093ff 0x227416a41498292 0x3ac08880470426 0xb5615482970106) (w 0x120e20e8a190639 0x120c260c9f10ea9 0x25fc0414483891a 0xc640bb81ab0336)) (q (w 0x1cdc5208755019e 0x1e4c16a489d8f32 0x227418b87990e6e 0xb5624684c10906) (w 0x1dc406a848d1371 0x9840a4879105aa 0x1c9c36041498a06 0xfe428f42618db2))) (q (q (w 0x1cc439142d588da 0x120e1d185d70dea 0x47c002868d0d75 0x140e24e88f28983) (w 0x2f2346c04f1095 0xedc09280e50836 0x8dc48180830032 0x2614030822f0466)) (q (w 0xbc2360c26304b6 0x17436046d98ca2 0x247c17a46c184c6 0x172c2e183b7025a) (w 0x1bd44f386c08deb 0xbc40968a2e8d83 0x18412b890305ea 0x1c9e11982f08deb)))) (q (q (q (w 0xbca127c2a7049d 0xedc48181290ca6 0x8cc11b80610032 0x212e12d898504c6) (w 0x147237ac0650de9 0x227627183f908c2 0x1ddc481c4ab13a5 0x1f540a486c1123f)) (q (w 0x21ca360c73d0fb6 0x194411783b700ca 0x24b404186370ca6 0x24c40d28199093a) (w 0xae439e87db0faa 0x1b0636087a9123e 0xb1c0e3859d10b5 0x18fc15986130cb2))) (q (q (w 0xb2406b80c7083e 0x21ce25384950566 0x1bcc397871d0b7d 0x1f6443946f38746) (w 0x1b0636087bf11e6 0x794343872f0d85 0x21b43df4687800a 0x33c25589ee90e7)) (q (w 0x212c37a8154923f 0xedc09682ee9373 0x26e40aa806504a6 0xb624dcc2b9112e) (w 0x26e443949e781e6 0x1f540a4891f0eee 0x33c3d4873d0fb6 0x195a4dcc6c10eb6)))))))) (q (q (q (q (q (q (q (w 0x2744964a198c72 0xedc00c83cf005e 0x193c179812d0252 0x9641198a190fce) (w 0x75442585af0dea 0x1cf43ed87d50986 0x1ddc44b82b91372 0x1ea4360875b123e)) (q (w 0x212e2e5825e8deb 0x194c17783b70286 0x6b4424892d045e 0x225c37a849d0fc2) (w 0x1cf43ed87d50572 0x247c3bb89b90f52 0x15c2177c6c10eb6 0xbbc43946f58c3a))) (q (q (w 0xbbe360875b019e 0xbba360c53b03a5 0x26ea177c245118a 0xccc1bb4873893a) (w 0x26ee24e86569373 0x1592515c4c70cf5 0x8d412d4a2d8ba2 0xbbe18c82ee945f)) (q (w 0x12520c0450435 0x33c436468b8d16 0x1b8e3718308948b 0x292e317864f0cf5) (w 0x1ac2526c67f0641 0x1d24a3c005128e 0xd9c2b746a78d4e 0x138c2904a4f8c62)))) (q (q (q (w 0x294e295856494a3 0x24fa1fdc3fb0105 0x9fc2d4493f87ce 0xdae193836a8b53) (w 0xda22f4c3e90bd1 0xc9c1b64369864e 0x13be1f384ee86db 0xd5a1acc32506b1)) (q (w 0xd41054357864a 0x21f613e887c8417 0x3da07cc03301f1 0xf8c20040f78066) (w 0x15601880548803 0x28a1aac32506a9 0xfa44f640a387ce 0x13661ef84d893db))) (q (q (w 0x136a26bc3df09ad 0xf842eb44db87be 0xfc61ed83f08baf 0x241a2ecc3e10bb1) (w 0xae412649078b26 0x24a615c8928849b 0x25224a2c3271289 0x11ac4a749498afa)) (q (w 0x29561528a4c929f 0x250a477c2b911dd 0xf8424149438ca6 0x28ce3418a328907) (w 0x24b214dc2a50535 0x344bd492d8572 0x1afe52a86be92f7 0x12507c3b1141d))))) (q (q (q (q (w 0x1a9403a40058d26 0x1a8635080748d27 0xe8a03ac6a900e9 0x1c1c20743a38df6) (w 0x1aa6381840e8d4b 0x14d2207c705081d 0x1cbc35045358e36 0x1aa639786a88d43)) (q (w 0x2482345c7310d15 0x1cb437846fb8e62 0x1abe39686ae8de3 0x1b12359c72d0d65) (w 0x1cb436546c58e5a 0x103e396840e8d97 0x1d2002c7170009 0x1c5c1d140758e2e))) (q (q (w 0x1a76373869c8747 0x1af235bc6e70d6d 0x1b9c36746bd8dce 0x1b4e37386d28d9f) (w 0x1b9236ec6e70db9 0xcac00c46e58dce 0xc9619280188657 0x621d3c3a70031)) (q (w 0xc9c00c43298652 0xec61d88018864f 0x62373c7eb0031 0x1fa400c47038fda) (w 0x1c1e3c980188e0b 0x6238bc7f90031 0x1de400c471b8fea 0x1cbe3fb80188e5b)))) (q (q (q (w 0x62398c7f10031 0x1eac00c47798faa 0x1d763ae80188f27 0xeda00cc7f30031) (w 0x341db4015802a 0x5e00b83b6801b 0xd821dbc73f076d 0xf741b1436187ba)) (q (w 0xd961ee836486c7 0xdaa381c7450e05 0xf941b4436b87ca 0xdb61f2836c86d3) (w 0xc9a39fc03510f9 0x1d0c3734327806e 0xede3a283b68dcf 0x1c123d5c3e51289))) (q (q (w 0x1cdc38347058e82 0x1c5e3a887168e0f 0x1cb238dc74d0e35 0x1d3c397472d8e6a) (w 0x1cc63a487308e5f 0x1de239ac7470fdd 0x1ce43c947378e7a 0x1d1e399875c8e83)) (q (w 0x1afa00cc74b0031 0x5439b46bf8cfe 0x343ed8233046e 0x7923a4c7db046e) (w 0x1a3c36186f70b6e 0xac033475d93be 0x8cc381808280cf 0xc9421b4703845e)))))) (q (q (q (q (q (w 0x1e4e31382bf0ef3 0x343eac0150e69 0x1fa64068233046e 0x15da3f5c1350761) (w 0x10da2b9c5730c2e 0x18ec37b45778c4e 0x197c32c8499095a 0x20c09282f48fdb)) (q (w 0x39409780bc8fdf 0x22d23f8c2c1082a 0x14bc30947f38582 0x1bf434886a50d2a) (w 0x23b23fac4cb099a 0xa8c3f747f78c36 0x12c445f42938526 0x1fe620986530266))) (q (q (w 0xbc243ec0450151 0xbca45fc2b90c9e 0x10da476c6530fd6 0x10da490c3d3079e) (w 0xadc347494587a2 0xafc1d84a55856a 0xae447c4a578582 0x296629c862891f3)) (q (w 0x1144229863106d5 0x296e329848a88a3 0x2976160873b0029 0x297e11986d9002d) (w 0x20a530c29d0631 0x1fc4088824d009a 0x185c16b4a6381ce 0x8cc0f381fd03a6)))) (q (q (q (w 0x1aac38c4a658572 0x57423c84d70122 0x278c18983110cb6 0x19f430247198c72) (w 0x19f42934a6787fe 0x204c42f4a6987fe 0x29b630f843294d7 0x179631585e50add)) (q (w 0x156c2ac83cf06a9 0x1f5600b87d494df 0x29c600b80150e59 0x29ce00b80150f81) (w 0x29d600a80170e0d 0x8a600286d10451 0x1cda368c0cf0591 0x29de00b8015001a))) (q (q (w 0x22ba53ac00d14e9 0x29ca53cc4cb09a2 0x14ac2b34a73801a 0xfbc1f68a7894f7) (w 0x123c24d86fc94fb 0x3400a87408937 0x1e1253fc7b1002e 0x243a540c193030a)) (q (w 0x1bfa541c64505fe 0x1a4a37fc3f10d12 0x29c2542c3010606 0x1f6c53b4a71801a) (w 0x1f5600687d494ef 0x2a1e1a185870aad 0x19aa262c3430989 0x123c2134a89860e))))) (q (q (q (q (w 0xfac27f448f880e 0x2a3617f866a9517 0x2a2632284d11511 0x2a3e1f083df0ccd) (w 0x2a460ad815d0cd5 0x38a549c94701c5 0x11e42134a95899a 0x1c4426b4a97880e)) (q (w 0x5fc17e83129533 0x2a5e54b84d69537 0x2a76012868b0d91 0x2a7e21383c10851) (w 0x2a861ed83df09fd 0x2a8e194832b0c51 0x2a961de83bb0855 0x40a553c2b305cd))) (q (q (w 0x295437b4aa982c6 0x2ab60c983149557 0x1592557c3f90a45 0x20343ea4ab183ee) (w 0x2ace03283d68fab 0x42255ac18f0d25 0x1e5c4574ab7807a 0xf6c1ef84f88f2f)) (q (w 0x1be637c84ae9573 0x20f255dc1c70c25 0x109255ec8350cfa 0x166c4a04abf880e) (w 0x14fc10385709583 0x2b162c58ac38c66 0x1a3a563c2a505dd 0x19c2564c6f70a5e)))) (q (q (q (w 0x159a565c5dd0c96 0x14b42a54acd8c1a 0x2b461368482959f 0xbf4189815705cd) (w 0x2b4e204842882af 0x196a151c2a310c9 0x12ac4fd4ad5893a 0x2b6624a865a95af)) (q (w 0x2b6e2a5860d0849 0x10ac247832f115d 0x123e2668666865f 0x19f456ec62f0b49) (w 0x138c44a4adf8ca2 0xd1c467855a95c3 0xaec15e832495c7 0x2b9e11e81d295cb))) (q (q (w 0x216a574c3eb0bfd 0x1482575c40b081a 0xfea576c4b109be 0xfee290852709ce) (w 0x2bbe25b83f50a4d 0x2bc623486271151 0x1bda579c3f9072d 0xb6257ac3610de2)) (q (w 0xab44a94af78572 0x7360e6824092a7 0x2be6160812905e5 0xb2a393c2bf0e4d) (w 0x9f40e64afb83c6 0x2bf61f983d6839b 0xc4a57fc1770235 0x11ac21a4b018302))))))) (q (q (q (q (q (q (w 0x2c1631384329607 0x40a583c5370ae9 0x1a543764b09830e 0xd7c2b146ed867a) (w 0x13f60c684fc9617 0x199a586c3490869 0x18342b14b0f8c86 0x2c4e01c837c9623)) (q (w 0x295258ac643115d 0x10142204b17866e 0x19063208b149633 0x11544eb862713fd) (w 0x1334267896493af 0x2c6e3038656962b 0x38258ec4c71129 0x7dc2b44b1f815a))) (q (q (w 0x2c8e0c388849643 0x98c12c85a70485 0x26fa121c1ed00c2 0xd1c2af4b25880a) (w 0xc0418188ae964f 0x2cae0fb856a9653 0x152a596c5b10ded 0x2fc1644b1b9636)) (q (w 0x1a8c349868b14aa 0x2cc60668a54965f 0x22ba599c2cf058e 0x442264c4cf0992) (w 0x5dc18c4b3582ee 0x2ce624886f6966f 0x2cee32d8659078a 0x124459ec63d0cb5)))) (q (q (q (w 0x2d0630c8434967f 0x2d0e24884a10df5 0x111a388c71109b1 0x76c1634b4586be) (w 0x127447889be968f 0x1bdc0e1868e91e3 0x18ec2da8658937f 0xb1a5a5c28d1693)) (q (w 0x289c2124b4d8386 0x2d3e0288390944f 0x11025a8c5970c05 0x18ac3394b53959a) (w 0x19f43384b558bbe 0x16144fc4b5789c6 0x17240f7855893f3 0x117444a4b598a6e))) (q (q (w 0x2d760cd808296b7 0x15c25afc2a11309 0x293a5b0c5db0a7a 0x2d72527c5db0a7a) (w 0x77c1464b5d8356 0x2d960ed868e96c7 0xb1c5b3c60f0a9d 0x2dae06182c896d3)) (q (w 0x76c0f18a550d16 0x2dbe029822496db 0xb5a5b8c333126d 0x15925b9c2050c66) (w 0x1a4a5bac26d04d2 0x140427d809502ce 0x5ac4a94b7784d6 0x814111811b022e))))) (q (q (q (q (w 0x46c0b5811696f3 0x2df624f89d296f7 0x2dfe4ef86e90675 0xb1c5c0c60b0cb1) (w 0x2cb25c1c1df0b72 0x2cb632c8499095a 0x182c15a892f0d1e 0xb3c16380c301a2)) (q (w 0x24bc52a8b2c970b 0x126459e4b2d8c16 0x16dc2d886f7167b 0xb24061868f0fda) (w 0x2e140ed81e3165a 0x3244f74b2d8f8a 0x117c4534b87894a 0x23025c4c0ef0c6a))) (q (q (w 0x3ac16e48c181ce 0xb7615482970106 0x13ea296c52d1591 0x152a249c4930996) (w 0x25d2564c4290c1a 0x19625c5c5b903be 0xc6a5c6c63b0b62 0x26f432b4b8f8cfe)) (q (w 0xedc1618aa29723 0x2e4e00b8015001a 0x15d23bfc77f14e1 0x14dc0f881e9064e) (w 0x269615e89a494e3 0x1d925cac6391399 0x8825cbc0d50192 0xc9a04fc21d013e)))) (q (q (q (w 0x81c16d4b998576 0x193433a4b9b8576 0xec0844b9d89be 0x5bc07b403b819a) (w 0x714133885e973f 0x217e0ca830f05ca 0xb625d0c0510449 0x2e8e15e808301e2)) (q (w 0x19ca47ac4c711e9 0xfac27c4ba58bc6 0x2ea61b38392974f 0x18125d5cb5d0631) (w 0x7c41124bad879e 0x19a25d8c04b175f 0x9025d9c3010baa 0x20c3f7816f138e))) (q (q (w 0x7f45d5829d0552 0xae416c82d70402 0x271e05d8b9e8fdf 0xe425cfc1d70d1d) (w 0x11125dac04b0696 0x188c21b4acd959a 0x26225dcc95b176f 0x11451e49898576)) (q (w 0x9c1114bbb853e 0x271c47c4bbd843a 0xcc01a82da977f 0x10cc1e683569783) (w 0x12d400643cd886a 0xd4c5dc8539097a 0x193c3394bb992b6 0x2f1631c86669787)))))) (q (q (q (q (q (w 0x133448786090881 0xcc419b885a978f 0x2f2e1f7837e9793 0x26da5e6cb8d1675) (w 0x54a4dbc57f0a56 0xfbc27f4bcf8252 0xfbc0ca850097a3 0x1064079845897a7)) (q (w 0x29ee2bf8a7a97ab 0x2f5e29f81ff0ae1 0xc6c18e829716b9 0x2f6e022822497b3) (w 0x287a558cab105ad 0x27fc0414bdd8572 0x1e402a88d697bf 0xda601b836897c3))) (q (q (w 0xa5c5f080270439 0x116214bc8d70402 0x2c1a5f0c62705a2 0x16544b14b078b12) (w 0x13342658af492c7 0x2f8e31a89c695eb 0xb5a520c1ed1481 0xaa45d04be58572)) (q (w 0x8143198b068553 0x2fa630b855897cf 0x23b2588cb110889 0x23b616080130012) (w 0x2a41eb8145026d 0x9c128825505e6 0x2a602d8009005a 0x956295857f0a99)))) (q (q (q (w 0x3625f5c49d13e1 0x18644544bed8042 0x5c00a871697df 0x78c2a74bf19042) (w 0x12dc00b4337866e 0xa842ff4bf38962 0xbde11b82f697eb 0x14ac2bf83330a9d)) (q (w 0x20840068bf08aff 0xbec0ca869297e3 0x1c5a5fbc311062a 0x5540a780610252) (w 0x7ae0f58a2e97f3 0xdb21b5c03706d5 0xdc3d5436d806e 0x19e1e880668f57))) (q (q (w 0x29d2517c7c714e5 0x14f42f24a738f32 0x293e2c58a4e8bcb 0x269253ac63517a9) (w 0x11a45f749a58c6a 0x13162e384c497ab 0x2b9a543c537150d 0x14dc4cb4ae7857e)) (q (w 0x267e31a899e932f 0x287a5abc62d16ad 0x19fc5d24bef8c5e 0x2ec62ca8bb097f7) (w 0x2f825dac5951769 0xa7c5204be18c36 0x7ae2e281ea9483 0x27223c9c2c10f25))))) (q (q (q (q (w 0x18f456c49c98566 0x252e315894a97fb 0x29c25afc5cb16bd 0x258c4bd4a718b12) (w 0x25ee15f8a5e92c7 0x2d62121c00b0485 0x3c5d14a5f8b0a 0x2bd61ef8af496b3)) (q (w 0xfea53cc3df14f1 0xf7c52343fb88ae 0x13261ef84c888af 0x29f2523c3df1629) (w 0x16345bc4a7d87be 0x2dde5508b76962b 0x27ea3fac3df0fe9 0xfa42b94b79893a))) (q (q (w 0x19345174ba387ca 0x2b9a5ffc64f0c96 0x3c4764ae78a82 0x298e0078a6291db) (w 0x30061a3846b119d 0x155a601c8cf0aad 0x4b452d4c058c46 0x170c2ed85ac980f)) (q (w 0x4b40a94c09846e 0x14fc0f389e89817 0x13c40cb49e9857e 0xb1c5988bcc89e3) (w 0x128432f4b31859e 0x10644f94c0d8b6e 0x1b662d386d893e7 0x194c607c12d05e5)))) (q (q (q (w 0x304e11782589823 0x29fa60ac1490f65 0x305660a84bd096a 0x305260bc30d0291) (w 0x8f43a04c15861a 0xbd260ccaf905e2 0x123460a8a210476 0x1ce43d88b5d028a)) (q (w 0x305651487bc8477 0x1ec460a86bf1441 0x8ee11d848d0e72 0x1ca2510c64b0b49) (w 0x9dc3334c1580ea 0x1841314c1b8cd6 0x307e33f8bd8983b 0x1bda610c5dd0ced))) (q (q (w 0xb3a611c68f0b7a 0xccc5644c2583be 0x3062613c5831593 0x30660968a7f0ca2) (w 0xba416382490cb1 0xabc18c42498566 0x30a65bc87b2855f 0x30ae2e585c314fd)) (q (w 0x97a60cc7931831 0xbd409681431856 0x25043de4c2b845e 0x194436c861b17f6) (w 0x23dc3de46d98b5e 0x29fc2e387b9183e 0x2354615878d0db2 0x1ce43d88b5d0336))))))))) (q (q (q (q (q (q (q (q (w 0x301236cca23025a 0x274621b89d10b22 0x27441a683531831 0x2b543d98b830f72) (w 0x1ef431c87b70e72 0x6bc0d3823b183e 0x66c46a8c2b0f1a 0x288c39c87b116ba)) (q (w 0xdac22c46d98db2 0x180c1e585fc9833 0x30b63278bfa8797 0x1ee2617c02b0aed) (w 0xac0344c318b26 0x1ee42d789d1069a 0x54c3d98b831282 0x30b43de863915aa))) (q (q (w 0x30ac3c686d90fee 0x23540d58b5d0476 0x69c3d887390336 0x8ee51181af0f6e) (w 0x1a3c0ed8c310439 0x9f4174811f0d76 0x89e0ea82b3044e 0x2d240eb868f1675)) (q (w 0x16bc113825b0f1a 0x2a24163894103aa 0x27ec06680bf0922 0x1d5c3d782b30592) (w 0x1e9c60f87bd0c8a 0x66c46a81af0f6e 0x69c39c87b116ba 0x89e11d81391446)))) (q (q (q (w 0x214a11dc62117f5 0x33c21346d98b5e 0x194c52b8914983f 0x34452a4915825a) (w 0x54c04c80689857 0x3241674069829e 0x30c625e83d6985b 0x9642d781d50a99)) (q (w 0x93c4f54c3384be 0xbd403281250022 0x44005891512f6 0x7fc4f4400b8466) (w 0x251e4a38b1e922b 0x1f724bdc4e306d1 0x93c42549e98292 0x209c067876a9097))) (q (q (w 0x30de4a08820986b 0x2e8a61cc6d90f8d 0x30da5d1c58d040a 0xfa461c87b11496) (w 0x252261bc5af07ce 0x16bc4a04c3983be 0x30f614488ae9877 0x208261fc6351129)) (q (w 0x18fc31c8a2f1496 0xebc1f383a507d2 0x100c21b4c41875a 0x311619985509887) (w 0x2cde2668b3709f5 0x184c0ed80b30eb9 0x2e3432c8a55058e 0xf645c58337179a))))) (q (q (q (q (w 0x27ec623c4910a56 0x29541644c498c72 0x3072625c3d9179a 0xcdc6254c1d83da) (w 0x205431c852b1892 0x180433f86831042 0xaac40c881d0ffa 0x1f6c2c9858d0b2e)) (q (w 0x15ec61b83e307d2 0x31360ca86aa9893 0xf9c1f4867d0ced 0xc540bb8522989f) (w 0xf8c1f382850bee 0x1ff4585881c98a3 0x16c440c85910b0a 0x314e2bd859d0b36))) (q (q (w 0x196c62acc410f61 0xcdc6238c4a98af 0x206440e87fd0a56 0x315c2c9858d0b2e) (w 0x206662a857b102a 0x167462986a90c25 0x2fc25786f90e12 0x1aa61e283d90192)) (q (w 0x30c623c1db10b5 0x204462986f90de6 0xb1435487631712 0x10741e283e507b2) (w 0x199c18184d68d53 0x1bdc2cd8c530cd2 0xb1c52a871309af 0xf1431c83d90d52)))) (q (q (q (w 0xd7c22d88108d53 0xcb419d85670872 0x16fc2eb854f03f2 0x1c7c39286e90d9a) (w 0xadc52a89df000a 0x1074163860f056a 0x2ac34a87209897 0x71c2a287030b7e)) (q (w 0x96c131861300c2 0x28bc62581d5058a 0x278c60d866705fe 0x11ec59e84790efe) (w 0xebc1d286a90742 0x1d141d6808100f6 0x13cc122857b186e 0x18e43d8848d18a2))) (q (q (w 0x313c4108941078a 0x29545a3868e8d53 0x204462986f70de6 0x1d8c0d4851f08c6) (w 0x31c06784950efe 0xe94354880d01aa 0xeb41d783e307ce 0xf14246824507b2)) (q (w 0x1aa662788211282 0x1c4c31c83d909ad 0x1c0c53a881089af 0x159c03087fd06be) (w 0x7e412d82630b2e 0x1dfc60d86670bae 0x135c1d08b3d08f2 0x75400287250d9a)))))) (q (q (q (q (q (w 0x183c15a82b714aa 0x21b416482cf145e 0xebc1f383a50d52 0xf941d6808100f6) (w 0x13cc2bd8c370e8a 0x18e43d8848d18a2 0x313c4108941078a 0xf9c22d8c3e80f7)) (q (w 0x23ec084408187ca 0x6a43b186a9819a 0x63c60a472182ee 0x1ff41af803b0bae) (w 0x11a423384410ec6 0x20440887210a3e 0x306c333880d0606 0x11e424a877f13c6))) (q (q (w 0xe941d0847b167a 0xeb41d783e307ce 0x1c8631c848d07b2 0x20423a2c1e31491) (w 0x2e2406886f918a6 0x2ccc06b8763101a 0x1c8426b8745059e 0x1ec44a083c500f6)) (q (w 0x20642798c4f1042 0x31241f283d918ae 0x1e645c18a4880f7 0x2bc42f407b80f6) (w 0xb9c01083110626 0x217443682ff0c8a 0x22ba1f2c2b31512 0x18d44c744d7812a)))) (q (q (q (w 0x196c246814e8e43 0x5dc0c6811d0efe 0x292c3e383150492 0xa843ed86850f32) (w 0xf9c1d283e90556 0x205414283ad075e 0x39c16d43a59882 0xf8c1f48bf4875b)) (q (w 0x1f6a1d7c07b186e 0xe943d847458556 0x30dc03d85fb0bfe 0x147a1d2c3e907c6) (w 0x27ec18a848d02ee 0xa141f3c3e307ce 0xdf23e3c8210fb6 0x2e8c40e835f0b02))) (q (q (w 0x1ec4457808b0126 0x2a441888b490602 0x27ec18a84a7092a 0xa843cc863907b2) (w 0xf8c61b85ff050a 0x20443fe880d07d2 0x1f1c234846308da 0x1a0c33e87db1042)) (q (w 0x1ec2fd85ff074a 0x22e1f483e3186e 0x199c220835f0bad 0x11ec23c88110ffa) (w 0x12bc04084670742 0x1c3c39584f3101a 0x16f445786ab092a 0x25045a483010f62))))) (q (q (q (q (w 0x6140c7817f0622 0x1e641f389fb062a 0x1f6c4108639075e 0xa141ec86830cfa) (w 0x30dc03d85fb0bfe 0x22c3b183e907c6 0x1d141428aac8103 0x1ec2ff8081102a)) (q (w 0x1d8c1f483e3186e 0x36c223407b8116 0x22e03081548103 0x24f21d2cc2b059d) (w 0x69c18c43af899a 0xb5c5f188da87b3 0xf9e256865e87c7 0x86a1f4c35f0881))) (q (q (w 0x33434a474580aa 0x69c5304763817e 0x18d415c898e8f33 0x1f1e15c82da8f63) (w 0x13fa3edc2ff0625 0x10e23fec4fb077a 0x1ae4071480d868e 0x210205ac0b5023e)) (q (w 0x2fc34a46b988ba 0x14f43288c089023 0x87c0148438902b 0x76c3ae402983da) (w 0x20761a784389033 0xf5603283d502a9 0x208602583451751 0x20a424c07b1091)))) (q (q (q (w 0x1ec496408380f6 0x21de03d887690bf 0x2352446c07b1119 0x1ec12748d580f6) (w 0x23ee03d8908849f 0x28ca35fc07b0d7d 0x1ec14d490980f6 0x5e03d80168537)) (q (w 0x26d2149c07b0525 0x1ec531492d80f6 0x26d603d8a5c931f 0x3200ac07b0029) (w 0x1ec4a9400d80f6 0x28ce03d8b5c92a7 0x275a524c07b1629 0x1ec5ec49d780f6))) (q (q (w 0x298e03d8bb894bb 0x2d6258ac07b17bd 0x1ec3f74b4780f6 0x2d6603d8b928fdf) (w 0x2eaa16ec07b05b9 0x1ec0054b5d80f6 0x2e4e03d8bf28017 0x1ae203dc07b1095)) (q (w 0x177c2b846b98822 0x2e8e4e382f29097 0x2cba5d4c1f711b5 0x58c0834bab84d6) (w 0xcc01a88da9773 0xfee42483fa97b3 0x13b45efc5e30105 0x11525f1c6750ce6))))))) (q (q (q (q (q (q (w 0x18a201bc033006e 0x5c3824bf38572 0x2fce3278bf297eb 0x17ea604c0db020d) (w 0x2d5a615c5df0b16 0x12f440e4c378bbe 0xd342e6855e9883 0x3126006872e8b9b)) (q (w 0x238a625c015002e 0xc92627c67f0bbe 0xedc628c015002e 0x23ca629c353069a) (w 0x156a62ac61f109a 0x5c00c4c57864a 0x1cc262cc015001a 0x316e0068015002e))) (q (q (w 0x225262ec4610a49 0x2e4c0068015064e 0x2e625c9c4b708b6 0x2640df4b99857a) (w 0x317e0a7815302d6 0x156a630c4e914e9 0x2e645834c6398a6 0xf041bb4c65840a)) (q (w 0x31a60968c5898cf 0x14dc4ad8c650c51 0xe0c21b4c6b8b12 0xe41bd43838866) (w 0x15d45de8b9898db 0x2f92637c625040a 0x2d201ac7ef006a 0x89c3b940b582be)))) (q (q (q (w 0x89e37a8b5682bf 0x1bd62c685df0ae5 0x15c23f7c4b11725 0x89a2bcc5790f56) (w 0x19d2113c5df0b1a 0x11401747ab89d2 0x31c64f0885e9727 0x45a568c59b15a1)) (q (w 0x16244b14c73808e 0x31de10288da98eb 0xb6410480eb0105 0x46a104cbc105ae) (w 0x296462940438086 0x24060fe890098f3 0x31c25e0cbc111f5 0x6943464c718c9e))) (q (q (w 0x179c2bc42a7854e 0x31ee4a988468d1b 0x1c6a507ca0f180d 0x31f60068015002e) (w 0x20a63fc0af0d59 0x543a34c81834a 0x321610180829907 0x20a428c58d10a1)) (q (w 0x1572643c1b1033e 0x2be2644c35303e6 0x13a433d4c8b8c9e 0x113433d4c8d8c9a) (w 0x81416e8222991f 0x28963258a249923 0xb723d5c64d0f55 0xd4c21a42dd840a))))) (q (q (q (q (w 0x32561f583769927 0x320a64bc0a10bfd 0x452641c00d002e 0x319264cc0ef08be) (w 0x3196312820518ea 0x31d61bd893b007d 0x44264dc1290179 0x14c08b4c9d8072)) (q (w 0x117c5c4836b193f 0xb41c84ca181de 0x24fc53a4027804e 0xe4620c80f3017a) (w 0x248e15c80e71245 0x24fe60d84830ccd 0x16342ba862505ad 0x2e6a53ac2050c66))) (q (q (w 0x2a0c3c74b9b8c66 0x18439a4ca38f3a 0x329e2cd893e994b 0xb221d2c3a5058d) (w 0x2de58f80e1016e 0x120a654c3031601 0x32ae24884a10b36 0x32b6188809109e1)) (q (w 0x1a4a5b5c2b716d5 0x2f42657c17b0312 0x3bc63b418b8316 0xb1c15882d69963) (w 0x14c2c788fd03aa 0x2f92659c2050c66 0x31fa65ac633040a 0x18942bc4c7f8042)))) (q (q (q (w 0x18cc33385d105ae 0x1f3a65bc4cd040a 0xda453a4cb9965a 0x32da53accb11966) (w 0x1f7c65a87bf0c8a 0x285e24f8a169963 0x23dc4178a830f9d 0x21743e04a839946)) (q (w 0x32ce14483149947 0x1e2465ac35f0ef5 0x32f60cc814a9977 0x32fe37d86b1016d) (w 0x15a2660c61510bd 0x2e543c0456984ee 0x172412782629987 0x2a363228a8c998b))) (q (q (w 0x23740414cc78fa2 0x4440d281991993 0x442665c007008e 0x2f646644ccd92aa) (w 0x333e43f883a9993 0xe42668c3af1061 0x127c4fd4391857a 0x32060cc8c8099a7)) (q (w 0x2a343e44cd58222 0x335e22f87210572 0x336602681a50221 0xdea3bcc3290ef1) (w 0xd7c5e34cdb86be 0x1f6c3d887c8978f 0x117c3c08cdd831a 0x1c145e3873099bf)))))) (q (q (q (q (q (w 0x2f1e666804711b2 0x1de4396848d1145 0x199c2e986fc9147 0x1e0c32086ab0926) (w 0x2d12249c7fd1542 0x1c0435983f101c2 0xc0424986ab150a 0x13fc3fe83130606)) (q (w 0x5dc0418aa1010a 0x3c055898f0fe2 0x189c390464181f6 0x338631a8ccd88b2) (w 0x34428084a31381 0x183c29882c914fa 0x199446d81f70aca 0x6345b583130602))) (q (q (w 0x20c440087830b02 0x133426583df19be 0x191422187ca94fb 0x2d143e54cdf8c12) (w 0x19ac17f8ce38f86 0xf9266fccc719be 0x220666f888107be 0x32a418983010925)) (q (w 0x20043c1818d0316 0x13fc3fe84d68927 0x63418185d3062a 0x32ec33586671766) (w 0x111c304840b07ba 0xa32249c4930886 0xb1c36d80d1173e 0xc0454280750592)))) (q (q (q (w 0x32a4189818b0c22 0x6345b583150886 0x206c40388310f12 0x131c66b44938926) (w 0x24446644b9f99c2 0x174c34b491199b2 0x2dc1e28491151e 0x25044fd8639178a)) (q (w 0x1a5e66f8cc71952 0x13fc18a80951509 0x11c08881771542 0x2f1c46c8bd91146) (w 0x190465480b70d66 0x1e22320c24d01f6 0x24442498641172a 0x1f2a320c0fb0d2e))) (q (q (w 0x27ec27b87db1222 0x11bc32084cd14fa 0x2de453a836b173e 0x65454585fa9147) (w 0x174c2d788af0b2e 0x2ecc65489410ba2 0x27ec2508491178a 0x20a440584cd0c72)) (q (w 0x29f6232846b1046 0x174c457819517a1 0x2ecc65484a10922 0x200431c89fb178a) (w 0x1abc5f64a8b901e 0x174c59d82c70592 0x182420683dd0cce 0x2a2c22184470c22))))) (q (q (q (q (w 0x250460d8caa9517 0x2a2c31c89fb178a 0x2d2a545c4930272 0xf7c03a8a790db6) (w 0x33043ce4a7989a2 0x29e4042828911f6 0x13dc3c183151766 0x19644fd8b95078a)) (q (w 0x2a2c26688310c72 0xcc07788810572 0x1a1453e88a301b6 0x228e5bc8a7501f6) (w 0x19ac32287b10f7d 0x29f60cc808294f3 0xcba5a5c04719a9 0x1ddc24f80d50316))) (q (q (w 0x1cdc33385d31696 0xaf43228a89060a 0x236c16c87bf0402 0x1f5c53c87b117b2) (w 0x1f6431a846511ce 0x3352197ca750fca 0x14c46d82010e7a 0x228c20e832f08de)) (q (w 0x236c0fb8b52893f 0x1f5c2c0835f14f3 0x117c23587df1513 0x29d43f2849f0fba) (w 0xcbc3ee449f9146 0x285c3ef432f88be 0x1f742358a8896a7 0x1ddc19787df16a6)))) (q (q (q (w 0x228c53a87e5093e 0x127e49e87de865f 0x1f742358b450fad 0x36c07787df093e) (w 0x228c53a87e5065e 0x11941b58ccc865f 0x13343ef863501de 0x29d4451832f098e)) (q (w 0x127e3d887cc865f 0x11c08881770fb6 0x18d447383910032 0x31fa451c46506d6) (w 0xb9c43682e5038a 0x191417f82b310ba 0x3ec09c89110f9a 0x1b240fc4a89883a))) (q (q (w 0x2ecc2b38b458d16 0x344305860f056a 0x2d4e5b582cf058e 0x2c863328b2111b5) (w 0x159c5ba81c314d5 0xdec1dd80251382 0x624088803906fa 0x2c84189831102ee)) (q (w 0x29e426984d516a6 0xd7c544878516d6 0x204c401846f0b02 0x336453e4b9f905a) (w 0x15ec2e9856494fb 0x236c11286f703ee 0x943078a5503aa 0xb3c54f8497050a)))))))) (q (q (q (q (q (q (q (w 0x274c18a88df0592 0x93453e878501aa 0x10140bb87db0f9a 0x11ac02988250222) (w 0x20b43a58813173e 0x86a451c8371146 0x7dc4a989d39106 0x1114308860d0ace)) (q (w 0x1d2c401858106be 0x14ac5ba4a9f905a 0x2445d884f1106a 0x204c1898311050a) (w 0x2f1e4a98bb0973f 0x159415a82b71689 0x2f1c41a852b0c26 0x2e7c18086650cc6))) (q (q (w 0x198e09c874b0036 0xc44048828709e1 0x72c1784b9f8626 0x2fb64a9821a97a3) (w 0x7f44c4861517a2 0x1d2c07d86630032 0x62331c2b90fc2 0x15f441a8901178e)) (q (w 0x2f46331874b0af6 0xbfc3ed8bb31959 0x4e45e887cd0c8a 0x2f463f0881301f6) (w 0x48418a80890281 0x1a3c53586bb195e 0x182c15a80251766 0x21b416482cf11be)))) (q (q (q (w 0x2f443c280d516d6 0x101449e84d309aa 0x20b454f846b104a 0x3bc07380eb021e) (w 0x29d441b88a301b6 0x22619787e11026 0x3322090c2010435 0x336438b8b4b00fe)) (q (w 0x3bc47387510722 0x20e45be878b0c6a 0x117c232882b06d6 0xcbe0cc8cc88283) (w 0x23ea1c8ccd90222 0x894168802707fa 0x3ac02989530446 0x1c5a451c7510b2e))) (q (q (w 0xe4407388a31312 0x254c11148a380a6 0x86a46fc7510b2e 0x237a535c1e7049e) (w 0xe4407588a305a6 0x2df4237878b00a6 0x29d40a0836d083a 0x159a169c0891072)) (q (w 0x228e4e086ad0386 0x237e20680ad0889 0x21b41dd80251146 0x1f4c1bd837d10ba) (w 0x4e41c889110072 0xe461af881f01f6 0x111406884cf128d 0x183429982c90882))))) (q (q (q (q (w 0x236c0fb85670c1e 0x3ec1c8878b16d6 0xe461af89e50b02 0x7dc441875117d9) (w 0x1114308860d0ace 0x160406d80eb021e 0x20ac235880906be 0x11ac4048391107e)) (q (w 0x20cc41f82d31056 0x22441c8a750282 0x189c5cc899e8113 0xb4e1f585008283) (w 0xba451c5a718b5 0x25427f49118692 0x22bc0ca8315128f 0x2ecc5e28ca90ba6))) (q (q (w 0x13344fd84a10922 0xf0c5bf49e58c72 0x2e6254fc2b514eb 0x16441c640498092) (w 0x1241b54bd1868e 0x3bc4eb8721022e 0x49465e40498c6a 0x316e5bc882897db)) (q (w 0x275a63fc1630885 0xff41ca49d781de 0xd7c0408a789957 0x32b62668a798b02) (w 0x2f1a65ec0e7022d 0x165448088e116f6 0xb625e3c053197a 0x23845728cc181ce)))) (q (q (q (w 0x165448083930696 0xcb42a84cc780a6 0x335648588e0999b 0xe52655c5971955) (w 0x16541c94cd78b2e 0x33860298cdf868e 0x165c4a9894f19a9 0x2df43c34cd580a6)) (q (w 0x31cc1934ce5904e 0x3bc4eb89a511ce 0x236a4d2c2050c66 0x32dc304844301b6) (w 0x133404489a5040a 0xf945f287ca93af 0x32de1028633101e 0x18cc2c48a7111f9))) (q (q (w 0x6941974589840a 0x29e43eb80530232 0x2694658432f899a 0x32c65bc8cc294e3) (w 0x208a673c0890091 0x2de43ff4ce996f2 0x111c1ee89e499d7 0x14c08b80db19db)) (q (w 0x133462d8a7919d6 0x2b9421a4cef99d2 0x45c02382d90c4e 0x7540f68ca299e3) (w 0x2a0c53582910436 0x8045ee8881178e 0x36c08d81a50106 0x2a0e67880eb01ce)))))) (q (q (q (q (q (w 0x14c0418bdd1101 0x36c0758a83009a 0x2245ec8cef19e2 0x22408b488199ce) (w 0x334453c8cea9507 0x328e67484cd1516 0x36c2668ced18b5 0x2a0e6738ce91506)) (q (w 0x93404181990229 0x14c34b8ca301b6 0x13345418031009a 0x339c04480fb19d2) (w 0x1a5e51484328063 0x22444086190062 0x22065ca87828063 0x13fc3fe80851355))) (q (q (w 0xf7408d8177037a 0x3ac249844706de 0xc04181811701b6 0x124e44084cd13c6) (w 0x14c32080db1515 0x3ec44084cd0926 0x339c0188cb116f2 0x275c65b40318112)) (q (w 0xc60448031134a 0x1f5c5bc8cd50fb9 0xcbc53c80e701d6 0x1241b687df099a) (w 0xcbe3f2873d0112 0x29c41978b950eed 0x327a018c0890062 0x29e449e880301b6)))) (q (q (q (w 0x5dc3ed87cc865f 0x3ac65e811b0cc6 0x15f43f08053022e 0x124c5e388348927) (w 0x2c844aa81188927 0x199457f83128c83 0x160432080db1622 0x26fa320ca7906be)) (q (w 0x27042b185670ba6 0xdec1be83bb004a 0x2d4c26986410072 0x2dac2c0835f14f2) (w 0xc4c04986a68777 0x2dc1be8b210d6a 0x1904500803901b6 0x135407d858106be))) (q (q (w 0x2dc2498802816f 0x20b4202832f09aa 0x22425587850092 0x2ecc4fd874b1026) (w 0x2de31c88370fc2 0x16041af8c6d0c81 0xcbc66a8802865f 0x10e407380eb065a)) (q (w 0x124544882d06da 0x27ec24688370e96 0xeec5c4882c865f 0x20dc409880306d6) (w 0x3ac1b68cd48777 0xeec64f80ef01ce 0x2dc412832f0f0a 0xc43f0874b0112))))) (q (q (q (q (w 0xb6c15e8018816f 0x62197c6331736 0x11c19780e71312 0x1f32197c2050c66) (w 0x1f8457f87db17ca 0x2dc19782050c66 0x2022018c0890062 0xd741b883eb071e)) (q (w 0x36c0bb84450a02 0x268419681170236 0x75442e40b7880a 0x20cc24e80b6865f) (w 0xc404488390092 0x29f413286a6816f 0x109c58f81150d6a 0x133c06d84f507de))) (q (q (w 0xd7c2208a0106fa 0xe402988090b02 0x1244198405016e 0x207c04480fb107e) (w 0x20e45be878b0ea2 0x1d4452440b78062 0xe3e05b80890062 0x20f4199849d1341)) (q (w 0x14c4048369160e 0x8144d28833071e 0x20e404480b70c66 0x15fc41e40b78062) (w 0xc405b882a871f 0xad415b86ac816f 0xfbe5a186a28777 0x159c01081c30d59)))) (q (q (q (w 0x183420682c9058e 0xe4406d84450c22 0x124e07d858106be 0x14c65e8b7b19a9) (w 0x20cc1b684931012 0x10743a8883f0092 0x2da2249c1391072 0x1d4463d464183be)) (q (w 0x1c5c15d82d68cc7 0x39c0758663008e 0x124c319820519e2 0xc404480b70ea2) (w 0x70c3478b768927 0xb1c2b3848d01a2 0x184430684330592 0xe4406d84450806))) (q (q (w 0xd7c5b589a9083a 0x20cc0c685810626 0x20fc404836b1712 0x6f40528cd68723) (w 0xdb4029811b16f6 0x1e2c41c83910092 0x1f9c04480b70926 0x11c4e940498062)) (q (w 0xb5c07387170562 0xc541428c771312 0x6340248633040a 0x1f9c41c84930f16) (w 0xb421a40318062 0x106464d4049879a 0x2de17f87a68113 0x2220dec091128d))))))) (q (q (q (q (q (q (w 0x14b2044c2c101d2 0xd5a1c8c3c508f2 0x314c21b44938056 0x1ad60c08c4c8cc7) (w 0xb0409482f70029 0x1cf61a5855e85ef 0xbc462082370019 0x187c20984150652)) (q (w 0x1cda3a8c00b0c4e 0x75c16348818582 0xa44609494794aa 0x26860f78be892ab) (w 0x26960f681e70e81 0x26ae0eb81dd0d59 0x2bea4dfc0c715a5 0x15f44d949d381ae))) (q (q (w 0x275e0188c289367 0x1a8c3498b6d0749 0x123c653894094e3 0x13344f284a10922) (w 0x1ebc3da863913f6 0x1a5a53ec45f13cb 0x275c0188a7d0822 0xc43d4803113ca)) (q (w 0x13c234bc0310f6e 0xc43de49d79522 0x194433140318d2e 0x19aa331c61f0ca6) (w 0x41a321c6430996 0x2340de86b1152a 0xadc0668a850d16 0xb1c1678b33056a)))) (q (q (q (w 0x2d240f246978326 0x29544ef86f70d86 0x264c4a080250a92 0xadc24a84a7059e) (w 0xb244f88611056a 0x2de43b48813019e 0x194c49546c38062 0x219411787e9116e)) (q (w 0x7543cd825b130a 0x250434b85af0496 0x1f2415c8ca910d6 0x330c1f28c29050a) (w 0x20944058193062a 0x1a5e01886c30eca 0x27bc16484951555 0x7dc01c821e8fd3))) (q (q (w 0x219e433885e9257 0x184a3f4cb490fd1 0x30f2207ca55081e 0x1a7438049939692) (w 0x2a941ba83f10082 0x10ac2808109011e 0xdd61398564811f 0x1f843ad8beb0fb9)) (q (w 0x4b452b82f287e3 0x1a5c1f847018ca6 0x9fc2f443f18062 0xdfc2c083648d2f) (w 0xefc280436586f2 0x27962db865686f3 0x181253ec5b10cad 0x7cc6624a838b92))))) (q (q (q (q (w 0x2a26015835483e7 0x19430f841b05ed 0x4a462f8bcf017a 0x198418686c28837) (w 0xa1c0bf89928d87 0x2c42545c3110626 0x29e42c0835f0cca 0x2a9620283e8952b)) (q (w 0x46a45ec5971179 0xdb445e4aab809a 0x254c5d0808295a7 0x48c05e4aff8b2e) (w 0x80410e40f181e2 0x2c1e2cb895315fe 0xbde17b86510029 0x2be258fc02514a9))) (q (q (w 0x21240a84b218ca6 0x2ad20a8c2f5045e 0x5742784ab582fe 0x2f3c03282f69687) (w 0x540068bf496a7 0x2e6e2598c0696db 0x27925d0c63512f1 0x255442449e5894e)) (q (w 0x7e454e8428978f 0x183c15a82b70aca 0x10a620282c9059e 0x2a763aa87b10f39) (w 0x13541368993109d 0x278c33483110626 0x27ec24a84a70c72 0xc441368718909f)))) (q (q (q (w 0x19a436184f3109e 0x32fc49e47198c72 0x20a427c6650b36 0xb225fac03301ea) (w 0x30f60638c29856e 0x2be4393808b0e81 0x316e026821a989b 0x2892249c3d10925)) (q (w 0x18bc57b4a258c56 0x1f1e31787c695ef 0x3b262fc62d1919 0x18bc5f940ed88c6) (w 0x319630d8c6497e7 0x2c32636c0511955 0xaf40784b0d88d6 0x20862c7882081e3))) (q (q (w 0x31ba113c62d044d 0x18cc1044c6f8c36 0xb7631982dc8413 0x2d2a008c01114d5) (w 0x1c0f94a6b800e 0x2d2e0058bf883e7 0x31aa5f1c62f17c5 0x1dc0544bf98c66)) (q (w 0x31ae3178bc08153 0x3112124c63f0491 0x18cc6484c458b06 0xe461ef8390991b) (w 0x264a054c3a90151 0x2445a14993850e 0x15e25a1c3130622 0x18cc30e862112f2)))))) (q (q (q (q (q (w 0x2be43974579840a 0x3400b8aa292f3 0x3246094872e9547 0x326e319820505bd) (w 0x2012651c5b70a95 0xf32653c5810afa 0xbda1e6c053008e 0x106c655c4bd096a)) (q (w 0x225c6088c828837 0xcb45b34cb18572 0x314c2184b67858e 0x32de30f86510ca6) (w 0x236a65fc6650ac5 0x2a9406d86651656 0x216a595c35f1402 0x2dcc5694cc383ae))) (q (q (w 0x334623680530f62 0x10e266ac02d0649 0x16545714cd786a6 0xd5c1e7825c99cf) (w 0x172c5594ce98926 0x102c2204ab387ea 0x1d72676c47919d7 0x25045c68b3d056e)) (q (w 0x76c0f181df0592 0x166c298856299df 0x33ce3298c5299e3 0x155a67ac6530c51) (w 0x194452c4cf78b8e 0x33e61ff851e94b3 0x33ee2de85b50df9 0x27ec5a483c50df1)))) (q (q (q (w 0xcd43f44cfd9282 0x54a67fc0cf1272 0x124467d4d0185da 0xf1423c8ad09a07) (w 0x157a568c94113f6 0x7541674d058b8e 0x342616083269a0f 0x342e18183010da9)) (q (w 0x130434784a30ded 0x2c17b872e8947 0x129c54544c18f46 0x201a56ccad913e2) (w 0x34362be858316e6 0x34044d74d0f8572 0xd64003802d10be 0x2ca40328ab3010a))) (q (q (w 0x16bc2db85b11962 0x2b5c32c8bfd0ea6 0x1d843ac87550c72 0x2062003c8f705fe) (w 0xd66295857f066e 0x343c1ac87b11001 0x1bec54c893e86b3 0x2a3c2798359151e)) (q (w 0x35c21443598c72 0xad437e884f0d2a 0x30f4547852b0c26 0xb142a74429880a) (w 0x267406b852d0c26 0x11122a7c4050666 0x1bbc358836301c2 0x1014214854f0df6))))) (q (q (q (q (w 0x279424a8c3d06b2 0x2e344a089fb151e 0x343c18083030c72 0x3bc0768cc886b3) (w 0x21449d87cb06ba 0x129c2d888af0a9e 0x27ec4df8bfd0cb2 0x1f0c2c183330c72)) (q (w 0xbfc00383590f8a 0x1e47b83010606 0x14ac1af8cbf14f1 0x1ec45b988231052) (w 0x1f243ff8d0f0572 0x1e17f80070eca 0x29fc04489a516bd 0x153c32886530f6a))) (q (q (w 0x1dcc25381a9189a 0x18e44fd89bf17fa 0x1e342c1833315ae 0x1eb43d980b70f5e) (w 0x1e47b80070eae 0x2dcc4178a951075 0x33ec35b80e10f62 0x1ee415c88170ed6)) (q (w 0x30f44fd84951282 0x30444ca8c7c8113 0x3b60d482b9112e 0x1e1c07680890f41) (w 0x209c3dc87cf15ae 0xbfc003876b100a 0x4a40a840078606 0xd143a3800f0113)))) (q (q (q (w 0x32c400580651566 0x23dc3aa8ad70ea6 0x1d943ab82ff0eb2 0x3b615c8cd0801f) (w 0x125442789050f95 0x19642db866713f6 0x2cb43ba87c50c72 0x1dd40d482d5098e)) (q (w 0xc0c17f80ed165a 0x194c4ca8a7e82a3 0x1dcc0d48c4d0ca2 0x2dc47b878d15ae) (w 0x3b43d940b782a2 0x3c17f80b70f92 0x3b43e7400f800e 0x1c007876b0f72))) (q (q (w 0x1b0c3b2400785fe 0x3e330830d0062 0x1e0078a29000d 0x9840cb40b78e32) (w 0x9b40488a91051a 0x54633483110626 0x3c279863911ee 0x2da0cbcad7000e)) (q (w 0x2afa05bc197102e 0xf142124197892a 0x23dc41342618a96 0x27ec09f8cee868b) (w 0x209c4058313170a 0xd121acc0b7000e 0x3c2798151016e 0x1e31c8359000e)))))))))) (q (q (q (q (w 0xe9a05bc3431a09 0x2acc03283510112 0x1ccc0058cb10976 0xd464a3868e8113) (w 0xd4400081dd0455 0x22bc37b86d3010e 0x25045a4831519f6 0x12542538993187a)) (q (w 0x774167408793f6 0xd661a880d70457 0x1d5c04480870ea9 0xbfc18183010eb2) (w 0x1d4c3b08007001e 0x2263b0871915ae 0xc0418182ff010d 0x2caa043c639151e))) (q (q (w 0x1e543d186f30b3a 0x2fa402688fa86c7 0x2f642c981ef120e 0x10a41b18a9c8853) (w 0x125425389410b5e 0xae45b9854313f6 0x139409b40ed81da 0xed442c82f905aa)) (q (w 0x1cfc00982bf0016 0x223410585e906da 0x22f446182810ada 0xfe402989990bfe) (w 0x7bc2e4859308da 0x1841aa41378542 0x2b5c3b98b5f04c6 0x7bc150896b026e)))) (q (q (w 0x3b439c878d0b92 0x1c2c98661151e 0x3c04480870c72 0x25ac0238ae481db) (w 0x7bc5ec89070852 0x3b43d3878f0b92 0x164c04482ff010e 0xa1c4eb4087800e)) (w 0x2b5c18883130512 0x2a3c00784f30c72 0x76c0870c72 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(3,1026937271796375576),(5,102815948365981),(6,128657491853445),(7,1008922873286893592),(8,779214005940240520),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,2415992837),(19,8560226109437932511365),(20,574470677118448055489593131141),(24,139653010686105),(26,1107991623756079261),(27,1108004270019068039),(29,40134322102277),(33,972865490711093381),(36,8412688192243150422181),(42,900803498022609028),(51,108312365498509),(52,8117486221324723634308),(58,1824000733125787664),(61,7563944286425543966854),(64,83019436843078),(65,95668115996806),(67,7821991491139132710936),(68,7822104104220903350296),(69,990887036516016261),(71,29319845709387882234544132),(79,127554490237073),(81,1004400035360940166),(84,41542594117088120532585155280040501381),(90,405371247342608407),(91,1044961021390299300),(118,7821991491139132563480),(120,945856537733341331),(123,963857191877664914),(124,963870386419859607),(144,824255500577439880),(160,7969961814379738636420),(164,14831755328),(168,314473645758052466230032564248),(171,549474892626935839),(175,12953501724),(197,436900845800628241),(203,6107603012),(222,53332622581777),(230,128654404575399),(231,9224480046622017118371),(245,1058471818326024355),(249,1031419433027993733),(260,1040432131183157392),(261,1035927981531652258),(275,1148544913673740454),(276,32038231518424479794610180),(277,3020062725),(285,1148553157863170223),(289,6862981524623493144709),(292,3959791642),(294,102816619552918),(295,97318390186118),(298,486445391383437348),(304,31435797993682746101833796),(329,58337570675921678262050950),(331,8560190076241860485272),(333,9408708775136170582150),(337,8707732492637753811089),(339,905318643394617489),(340,1044945627421900945),(343,12953321617),(361,114905475416096),(366,8523265057399088816262),(375,792728652911124544),(378,12550750362),(379,8043699253277296402579),(401,1810491),(402,887298196832829572),(403,109412279795844),(404,950348591616016516),(405,1022406185653944452),(407,1351739),(411,468429893161000965),(418,1026937271796531245),(424,218256078159876),(426,954875284611965060),(427,1026932878649892996),(428,218258762735634),(429,1026937276964839556),(432,179226167279687),(434,12027664489611946131464),(436,14362935495),(437,15436677319),(438,15436792007),(442,4058752127208773902383),(444,490945691871977504),(449,990909030104375495),(455,76775201828336747751743524),(456,32946955272710130493440004),(465,1824016129241759820),(466,26642513949),(467,923326993851793540),(470,9076622340864584392851),(471,572010484829167638),(472,986377388634980484),(473,1058434982672908420),(475,128657491853447),(477,3099282703358974140420),(485,1153052362061488304),(486,8412688192243150037129),(490,7563957798874498990237),(492,106114684526745),(497,824256599485014168),(498,572010484225024059),(499,7248388125),(500,463922444504809545),(503,32040113307015622168920080),(504,1144037464883069055),(509,5192928275965058066074050271355014),(512,1008921229187940496),(519,982961267046057394157905920004),(525,4543787171710048972482911038275731),(528,3837377677628765667349),(552,67103352950441143751065734),(555,38387305910397901178519568),(570,1153051262348558512),(577,4095654622005155168302),(583,572024230268117079),(585,125357748953229),(589,15053020599040051159118),(591,8265109719557346164794),(593,17614238568165740543873841100264456196),(608,569518312055557765267955957804),(609,50583239426073),(610,125909249663177),(612,32040113316027771239383056),(619,262470492148165809931658051614),(620,12913288357932669026334),(621,12913288357382577635358),(631,1008928926708973726),(632,237708063293524588113074257936),(638,3579091739247529959453),(641,6510256187),(648,140752589430937),(662,30529029805962833669799940),(666,14905446649199623692322),(692,3837386676580341112870),(697,1071984270166769830),(699,120960574849203),(700,1130534363857346713),(703,463926292661215268),(708,1040457420286083208),(720,499958389490360388),(722,1153061709118619883),(724,131403183644834),(742,8560320691627646886052),(747,1648378493627318318),(748,1648386740300103726),(754,1148547113166889158),(756,1144045712696983726),(800,57181383196717),(801,69825498669118),(814,7248511027),(817,1130529415317070011),(827,140754603065566),(828,137455530893482),(835,3689546993468761587716),(836,1751958535203831884),(837,216056316706820),(838,77078097838972648086167718),(839,218255339962372),(840,1806001730732277836),(841,1783468336479453200),(842,224852409729028),(843,1144045712696983723),(845,3252489),(846,3350793),(848,1751943139087859728),(849,1765453937969971216),(850,14757800630218742456338),(851,1805986334616305680),(852,2147688453),(853,1842015131635269648),(854,25388696716618210033680388),(855,3252501),(857,3252503),(858,15089873544343584096289),(859,3350807),(860,1031445275377049801),(862,3350811),(863,9408708775135029731462),(864,8449410519962276364451),(865,123153825833025),(866,3252517),(869,3252519),(871,3350823),(872,5704663065),(874,2877912777172151681040),(876,1941563),(878,3350833),(881,23576414949485369178177552),(882,3350847),(883,89070240825423),(885,3252549),(886,30225949719762041823182852),(888,3252551),(889,32947139744651717431099436),(890,140203236311206),(891,1783483732595425356),(892,262472305979671137239970709532),(893,1769972933713313868),(894,1837526928123871308),(895,32039854998555396720361488),(896,986391133268525188),(897,463041867043928677747883294852),(898,900808995714924616),(899,774708206148550700),(904,14462814860124271362078),(907,1144003375592931454),(909,1026909785281298532),(912,118209782366361),(915,137451504246947),(918,729668911339962396),(919,1035916984536039526),(920,963859390498111574),(922,954852191243370580),(923,864780198695960640),(925,129205167079597),(926,8707908163812029923461),(927,126456052408487),(928,100066430959748),(930,60452784982333112796184708),(931,729666712316706840),(932,65893984305373307922112576),(936,65289853522527713026613382),(942,2211045117290069408411910976716804),(945,224852409786389),(956,8117526748223073468548),(959,1053962173263609884),(969,8117526761969183408260),(971,425883413369146834369548369936),(972,106114483200153),(981,1153061708849963223),(984,118210050842777),(992,837758600931737658),(995,1148520721598955670),(1002,1053962173800874068),(1005,69823350923296),(1012,3136297815086020591620),(1013,8080516166485946712196),(1014,217710550695965),(1015,74357571995958167096451285),(1016,959369535638675603),(1017,959369535303106707),(1018,172883715272957970601425180759861584084996),(1019,16577421466),(1020,1013430326977323167),(1022,53332622811168),(1030,1031445275444158665),(1032,1841990940970098692),(1034,129208119943341),(1036,2211045120615058287336146059018244),(1038,990910679573176453),(1040,8523368657784583823493),(1056,8449599696438547857609),(1057,436899197472735261),(1058,52594619603403980974112900),(1059,127005875372168),(1060,1013405584475791494),(1061,9408947490659057287334),(1062,117112082825309),(1064,1153052362330136749),(1065,884795),(1066,8560230599291517042833),(1067,1941626),(1069,32039854985043495507607556),(1070,483364),(1071,75564763632451740893315206),(1072,53330676531229),(1073,1153051262348198033),(1074,8707655931444088512657),(1075,619041353165953937988813824134),(1076,9445746397716004733073),(1077,53330676531225),(1078,483348),(1079,9445732870418139185210),(1080,127554490146961),(1081,53332018495508),(1082,15906611322),(1083,1013416030708703366),(1084,127554960015524),(1085,140750441783456),(1086,7674638256168252833925),(1087,6778404909),(1088,7084391995851949506624),(1089,1351730),(1090,53332622442525),(1091,128106527227976),(1092,1941725),(1093,140750441668761),(1094,1013405584475758726),(1095,127555161096242),(1096,8187977757),(1097,120960776315027),(1098,9076798002144061595846),(1099,129205167120557),(1100,9445777926758532939921),(1101,9076798002144061595798),(1102,9445881507354093740233),(1103,1108016365720871078),(1104,129757741858980),(1105,8744738593318530015318),(1106,436900846606229533),(1107,9076770979996407218326),(1108,1013428677710069917),(1109,8560320693827207323812),(1110,118761551708229),(1111,32039854985043496313012240),(1112,1004422574141300882),(1113,1153052362061512897),(1114,959364587500781715),(1115,954858789118541908),(1116,1022438076189417668),(1117,56631627382820),(1119,140200283398314),(1120,7859218299540953260168),(1122,11878793260),(1123,9408839395470833500310),(1124,8707908161613006905520),(1125,1071986469458567338),(1126,47834460618772),(1127,124809067012292),(1128,120960977666261),(1129,8560316167684839506052),(1130,106114751643782),(1131,1044941228704391304),(1132,12282257558),(1133,12282282134),(1134,12282355862),(1135,47833453600787),(1136,574469467638996418572978274436),(1137,1153061709118554295),(1138,1044925282630762540),(1139,135252212474006),(1140,8560081979953923776648),(1141,8560320698775009566884),(1142,14698373267),(1143,102816619380886),(1144,6510256148),(1145,753723),(1146,122605680648274),(1147,8523653165),(1148,1148520721598988442),(1150,1044962119425228936),(1151,140200014921878),(1152,1044961019913592968),(1153,696349),(1155,15369347208),(1156,9408852909017017884806),(1157,127555161317512),(1158,124809335472341),(1159,572024229395619902),(1160,7859218289094720290949),(1161,120960776331477),(1162,127006143783075),(1163,35736275525641),(1164,9445881507353758081174),(1165,118760745992345),(1166,1153061709118447831),(1167,5704491033),(1168,130306423800013),(1169,7859155249146438557843),(1170,127558718357677),(1171,8707908163813708046537),(1172,1126002723462176941),(1173,1044931881579372553),(1174,869292046472691846),(1175,753715),(1176,725165861937872960),(1177,1153061707910348975),(1178,571991241496346666),(1179,5704810516),(1180,5704810521),(1181,468414498119122961),(1182,51682885672982),(1183,38387896255756103330775116),(1184,1040492),(1185,9408947493956786544818),(1186,990909030104408205),(1187,218256078299140),(1188,59380540940324),(1189,1153061707910537414),(1190,9408947490659057287351),(1191,8560248627436069265541),(1192,129208187396292),(1193,11879563398),(1194,842269349196890252),(1195,9076811514592278274246),(1196,1108014716520554694),(1197,1044961022799683717),(1198,1040457422299799716),(1199,8449599696438547857613),(1200,8191327264457341984921),(1201,1044961022799298693),(1202,38084041293694983142096912),(1203,140750441619601),(1204,995382389537726610),(1205,1044961020786090148),(1206,137451504328858),(1207,5704548377),(1208,6899884017770002833554),(1209,884835),(1210,59380608049188),(1211,1040457422434017446),(1212,75566350070450431110185062),(1213,1148541615004516551),(1214,486445941139406884),(1215,824254941223919636),(1216,8560320698774203957381),(1217,128655344099495),(1218,8707786537483153735837),(1219,752158319288533062),(1220,16510279843),(1221,6494001601654664929431),(1222,10805059632),(1223,7859155249146639884435),(1224,5704736797),(1225,27203708975713964217704478),(1227,129757876101284),(1229,454916894383218717),(1231,7969961829224420925593),(1232,1112518865903722669),(1233,35738288889881),(1235,50583374045204),(1236,53330676416541),(1237,25389102585522427514757138),(1238,972895729294188680),(1240,6778478637),(1241,60480052568134),(1242,981896881503576211),(1243,463926292795432998),(1244,3837377677628564643910),(1245,67077457846357),(1246,67626139820052),(1247,5704810515),(1248,31133492715770148257153028),(1249,138000991666342),(1250,46731391868936),(1251,117658147291287),(1252,3959660569),(1253,1941596),(1254,8188076061),(1255,6510043165),(1256,71335072974976157388144792),(1257,55531041865733),(1258,17181450413),(1260,31435871780664538833403927),(1261,83018967040070),(1262,1044945626281066649),(1263,213857293451268),(1264,990887036314656913),(1265,8523595838),(1267,1108003718115508371),(1268,121510263521344),(1269,842269898952695948),(1270,1144045712361414830),(1271,753684),(1272,6174711833),(1273,9076798002144061104275),(1274,9408951996457774514276),(1275,17181450400),(1276,140203236565190),(1277,1040476),(1278,9076793500193768792262),(1279,118209782366367),(1280,47834460635158),(1281,1810468),(1282,67626139820100),(1283,6174711876),(1284,6778748973),(1285,1062978720246833316),(1286,140750441652377),(1287,549711573879807522209350787206),(1288,129208187396260),(1289,15772459172),(1290,5704663069),(1291,53332153114653),(1292,8523710556),(1293,463918595878494230),(1294,7969961814378463568008),(1295,135252212596911),(1296,140754603131115),(1297,1581216),(1298,140754603040999),(1299,59379802611780),(1301,1148555360443678815),(1302,1076417492459208742),(1303,1053962173263855674),(1304,140754602934447),(1305,869290396399935622),(1306,9445881512850846253229),(1307,792728653180010605),(1308,140750441807905),(1309,9445881510651823202480),(1310,1044931882184147077),(1311,102816082665626),(1312,95118897062021),(1313,9408902454662783312048),(1314,5704736793),(1315,29319956398876568391630864),(1316,8523368640188907585670),(1317,1148548761762881719),(1318,140200685994144),(1319,129208120172745),(1320,77380661308244735987212448),(1321,495453140528439334),(1322,26642636804),(1323,986391134744920196),(1324,9076856556085707235506),(1325,8191345281055680061594),(1326,140750441652358),(1327,15504023725),(1328,12953428128),(1329,1044961021926809733),(1330,102816619536547),(1331,9408902454662380519569),(1332,9408852908468805566609),(1333,783712657094131845),(1334,138003475005653),(1335,70126147164364328548991108),(1336,3726593608951045267472),(1337,1053962173263740972),(1338,32946327961800136819097604),(1339,1053962173263904832),(1340,824215362966577225),(1341,463926291855884326),(1342,67077390770268),(1343,128657491853494),(1344,1008892082800304153),(1345,9445777926760881848493),(1346,14610393306415957008400),(1347,1062976521022054601),(1348,954875284611965069),(1349,27203708975713965090119705),(1350,69825297129531),(1351,8523825231),(1352,69827175915551),(1353,3172993119559591542788),(1355,105784551419031454325391380),(1357,35738087579673),(1359,32946327961800137959948292),(1360,6510207008),(1361,619044377214654560520776073350),(1362,463922444504834121),(1363,67074370527258),(1364,283744370790965268),(1365,118757994471569),(1366,53330676416537),(1367,9445746397716005068960),(1368,74355690216331885731962978),(1369,8302025737800416338077),(1370,14610172622886114959385),(1371,328780366661976081),(1372,6510313551),(1373,549484237871685667),(1374,1157550457016320096),(1376,8523735147),(1377,1071984270166646947),(1378,1071983718397567139),(1379,869289846576422976),(1380,3984965149813551734804),(1381,1153061708850094302),(1382,3837386685926659637270),(1383,486447590608248900),(1384,572018182417276977),(1385,8486515702584170848392),(1386,8188076117),(1387,8523522077),(1388,36875373796055229676232729),(1389,3984965149814021595204),(1390,1153061709118529719),(1391,1148547112696766647),(1392,77078097811945552831226054),(1393,8560320693277451428004),(1394,887309743919513732),(1395,1058448727910678691),(1396,1071986469256953937),(1397,32039744327098153717481476),(1398,77380661308244186231382176),(1399,9445746394417000456352),(1400,1013427026160492697),(1401,8560302678878136598664),(1402,38387305919409498479984711),(1403,140200283398294),(1404,137451504115859),(1405,55528692809733),(1406,8707854107422362206348),(1407,905319193620234374),(1408,53330676531231),(1409,959382182841319577),(1410,120960776315059),(1411,905324141422559366),(1412,436865108451442708),(1413,4058752127208774099017),(1414,959382182840967301),(1415,69826371108955),(1416,4058752127208035762198),(1417,617050328923709510),(1418,7932924208295128989830),(1419,1787984582302801971),(1420,51682885673030),(1421,486445941139406916),(1422,9076770979996407218271),(1423,218257689042981),(1424,120409073885331),(1425,53332622417945),(1426,53332153114644),(1427,8707908163812835532964),(1428,314468809833471633321965903888),(1431,23575750736078931868385284),(1432,4501460470879043747865),(1433,26642513945),(1434,84122706968609),(1435,7121235915811802808407),(1436,14610298741271021862988),(1437,1783492529762345038),(1438,745501),(1439,794715),(1440,135804183290052),(1441,237713202408993703785947955224),(1442,207187025617633284),(1443,1107986125325230224),(1444,876589),(1445,76774906955189633609343102),(1446,3355762723),(1447,8560226109437932765329),(1448,1153052360450842800),(1449,8117549279966917795987),(1450,140754603163879),(1451,1148555359906701527),(1452,75566940577960761782386870),(1453,9076798001594171465926),(1454,869291496783978630),(1455,112711553024157),(1456,1108014716520554662),(1457,11216075287318893994000),(1458,1787984579886465028),(1459,108308875485220),(1460,57181383196708),(1461,237587),(1462,1053962173263970376),(1463,1044945626281050265),(1464,55531042054164),(1465,15503646898),(1466,468430992672432175),(1467,14610258206123582955552),(1468,8523620437),(1469,118757927362696),(1470,6510256157),(1471,25390246441303525124358148),(1472,884787),(1473,827437),(1474,55530571989021),(1475,6509797401),(1476,968391031162069145),(1477,6980149293),(1478,876645),(1479,17114341552),(1480,59379802611732),(1481,882795696650027141),(1482,8523620381),(1483,116558433329173),(1484,109413689352324),(1485,8302034752697192112285),(1486,1153061708850012379),(1487,237708063994631475549702422552),(1488,968374537145335961),(1489,9224335909991316914327),(1490,1153061709118619823),(1491,114905475432540),(1492,12282150951),(1493,193137688518112311398983925764),(1494,9445777915215808602288),(1495,1044961019443609733),(1496,125907571703941),(1497,572024229798092847),(1498,1031438677367636101),(1499,124809335447748),(1500,283744370790965256),(1501,127554959843461),(1502,127555161342085),(1503,77076917049169904617586839),(1504,1107986125593714832),(1505,1153061708850118843),(1506,8523726942),(1507,557129541343800235982140309638),(1508,262473817026211141840735059986),(1509,3837359656632179630088),(1510,1783492529426800718),(1511,990894732896002188),(1512,8449581680390435315910),(1513,436899746289295377),(1514,1112512817314111641),(1515,1108016365787996323),(1516,1499271),(1517,1044931881580241029),(1518,135252481073327),(1519,1148549307223376006),(1520,8191322751510859112615),(1521,77380661420831975677231238),(1522,135252481073318),(1523,127008962560183),(1524,1112518865903722660),(1525,6510256153),(1526,842260552030036108),(1527,140200014921903),(1528,1144042962843959422),(1529,1148542163887808695),(1530,968374536876777616),(1531,119687235161515096971542558),(1532,9224412494277075681463),(1533,1148555360443310255),(1534,745557),(1535,140204578537530),(1536,1031449123533430937),(1537,8707908163813036957892),(1538,1062977070777917636),(1539,8191345281055680061597),(1540,83015275585544),(1541,990912327095394444),(1542,6778789965),(1543,1126020315916681373),(1544,120409074057373),(1545,6899875013320668119180),(1546,1652863947285708816),(1547,14832640085),(1548,74357424408490929508909206),(1549,69827176415279),(1550,1062946280693801093),(1551,50583239802905),(1552,140754603040990),(1553,269902968419197926381086457860),(1554,6778363924),(1555,486444290798067732),(1556,163859),(1557,9445881513402145833161),(1558,2416156697),(1559,990909028023509125),(1560,71334482607099957166186636),(1561,53199119402182096639008866),(1562,1026937273474383893),(1563,1148555359436939479),(1564,59380540940333),(1565,1941631),(1566,696339),(1567,8191327264458348740791),(1568,972894631258988677),(1569,120960574849107),(1570,486444290798067748),(1571,262473817026211143487854886916),(1572,70730646931626592939688038),(1573,1053968771273293926),(1575,1148555359436677303),(1576,8634058123378244501636),(1577,1053968221517553861),(1578,138003005079611),(1579,574473397570256385799292502148),(1580,1053965472738410592),(1581,792724804889419921),(1582,77379554490086765215948960),(1583,140203706245335),(1584,9408825884121054503059),(1585,70730720768154582065520804),(1586,127008962437299),(1587,3837341646082565283910),(1588,70730425507637967457575008),(1589,1148518522240049296),(1590,118760746303633),(1591,1044962119425351856),(1592,631415917855529282220636446854),(1593,118757524684933),(1594,79792941346134117385961476),(1595,15503646870),(1596,619044377030187124733630783666),(1597,1040432129840840838),(1598,1053967671761666148),(1599,423386199232077855),(1600,783714856385847430),(1601,1053962173263577112),(1602,1040423333747884166),(1603,869290396399902854),(1604,8707894651364685750405),(1605,140200283185299),(1606,70126220802705889611022470),(1607,77078245480485829310210199),(1608,69520134439794206617665638),(1609,1031443076219551877),(1610,941309501624598596),(1611,8781713156152967176329),(1612,968391030155247769),(1613,127005875388566),(1614,87971199107081),(1615,118760745934998),(1616,1035946126090887321),(1617,468429893161033796),(1618,64079451742694310860136532),(1619,125357748199527),(1620,69825498456095),(1621,8154420250116200046739),(1622,6752080344761731047497),(1623,14610172622886114959389),(1624,61662116706883505384259608),(1625,35737148063761),(1626,7379400247656378327068),(1627,9261296970277639069883),(1628,125356808290333),(1629,8486403079599613861916),(1630,972878135094829192),(1632,1107986125593714835),(1633,262470492037476321246910234628),(1634,8449387998665067561094),(1635,609135718301478805002182140038),(1636,100615918370960),(1637,824245053740466309),(1638,887268507200036900),(1639,1035953265466294317),(1640,8301940159511019274393),(1641,69825498619933),(1642,887299847174111366),(1643,1031445275444158597),(1644,86321931665553),(1645,3837386685926861209608),(1646,4361243006675767665451540748443677),(1647,8449581680389965529224),(1648,8449581680389965529241),(1649,64684910884738306515877910),(1650,1026937273742819425),(1651,1031443076219478180),(1652,564561111473924030507882152068),(1653,51683154124870),(1654,51133398310982),(1656,490951190235635782),(1657,9261319493223376789691),(1658,9076816018191502762162),(1659,1044961022799618244),(1660,8302034753247350358161),(1661,1837528577391312941),(1662,38386936952996779717402652),(1663,3136297815087899844633),(1665,15053034109838933213229),(1667,1351700),(1668,896319142197739652),(1669,38386272757608588671025168),(1670,900820542734278757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475552,get4 s2475552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc31c8ad702a1 0x3e0768087001e 0x2a22043c1f90ac9 0x23436a40ed87a2) (w 0x5460fd81d2826f 0x7ee5428ab51965 0xc54084808d1a15 0xd8e31c8a8e85ab)) (q (w 0x22ba214c9930629 0x15b6214854f831e 0xb561b180cf05a9 0x23343098b1f12dd) (w 0x1c543338a97080a 0x2ad4353859d0b36 0xb540c780cf115e 0xc0c1b186c309e6))) (q (q (w 0x129c24a86390602 0x10a216ac94113f6 0x27ec253849506c6 0x129c16a8b490a9e) (w 0xc0c1b189fb092a 0x166c45742d58602 0x19a424a84a704da 0xd8c31c89fb1282)) (q (w 0xc4c0bf83110122 0x4dc08442d585aa 0x10a62db865e826f 0x264a2a7c4a71325) (w 0x153c503865f0786 0x16f432f454f97fa 0x1b4e2d486728d87 0x22c238cc4a70d85)))) (q (q (q (w 0x64c55047338912 0x15b65a4856c909f 0x19d433984e717bd 0x2c6440748598cfa) (w 0x246460c48b187ba 0x22f627186150c3e 0x19dc29185e31091 0x22f2461c3f50976)) (q (w 0x19dc46185df0066 0x1dca019c67d09c6 0x193453f8033123e 0x247c3ba48bd8c96) (w 0x22ba019cbff0066 0x2fac3db48c3901e 0x23ee5fe885a919b 0x22c2482c15b1551))) (q (q (w 0x33fc0f248b187be 0x1ba4185833d00e6 0x144ef86df0d8e 0x196401285490d16) (w 0x129c4b78905126e 0x182c15982b5056e 0x33c16a82c913de 0x1fa4433879e800b)) (q (w 0x19640ea80250b5e 0x1f343c2896f126e 0x182c15984a70956 0x204c06782c913de) (w 0x13ba19ecbeb0e96 0x2fc2363c1710912 0x1e942cc8ab31822 0x9419687e910b6))))) (q (q (q (q (w 0xadc3c5896f126e 0x129c25582b1056a 0x27bc368848d092a 0x2fac41c80cf103e) (w 0x2a8a36fc7d305aa 0x101c213474b802a 0xede1db874a8fd3 0x21aa3a5c67d0f6d)) (q (w 0x22f448e4919800a 0x1418948bd8cfa 0x14842468c1e923b 0x10141af8b19098e) (w 0x24740bb87bb0f5a 0x107407d84710f6a 0x26560678b70923f 0x247c4fc87ad0f72))) (q (q (w 0x22f633e88bd06d2 0x2acc51a84df14fd 0x1234196878d155e 0x33c4f889370a9e) (w 0x5dc0bf82850f5e 0xfe433e83130622 0x233445e8773000a 0x2d5c2ee83b68a9f)) (q (w 0x1164313861f082e 0xfd436a826517ea 0x129c43485231516 0x18bc4f8848d092a) (w 0xc44271867d06d6 0x14189818f02ee 0x193c1598032917b 0x22f43a18be30da2)))) (q (q (q (w 0x27c40bb848d10d2 0x138c33e80050626 0xce002831302fe 0x63c5ba8335165d) (w 0xad4189893902fe 0x1b4418885810c1e 0xcc418880f1002 0x217c3d14033800a)) (q (w 0x1f0a19ac7d10e9e 0xcd41db835f15be 0xf7465d8ad917fe 0x2c64158860b0566) (w 0x131c26f83f50da2 0x5dc290852714d2 0x144f88313091a 0x10ec238867d0c5e))) (q (q (w 0xce20e80fb0066 0x19f41fc84e318b9 0xe2e1c586048e87 0x196401285490dd9) (w 0xad415b896f126e 0x27c425386d10c16 0x2272376c0cf06de 0x1bb401948698cfa)) (q (w 0x1f3c32788668067 0x265c3c3874d0f42 0x7542a485af0496 0xacc4b789370cb2) (w 0x1436883110c16 0x162a78033019e 0xcf4159864f0f99 0x153c00289190da2)))))) (q (q (q (q (q (w 0x17b44248522800b 0x61448e40338bc6 0x18bc42c4005800a 0x153e5d28082867b) (w 0xcf2134c2690621 0xacc36f45ed94d2 0x1600282d50da2 0x11602281ed005d)) (q (w 0x2e6a16ac0a910cd 0x75443346df89be 0x1d360f18b648ddb 0x2b821fdc93307f5) (w 0x171c533484988b6 0x177445b87d5055a 0x77c12a489d8bc6 0x70c34342558b72))) (q (q (w 0x22f629d85a8916f 0x233616480bf06a1 0x197c30584a10dee 0x246631e8b490cb2) (w 0x4b45f988bd11f1 0x246432c48bd8826 0x24665c082c9019a 0x182c37b84910cb5)) (q (w 0x92c48ec2c71666 0x233248fc5bd0b6a 0x18f459d48cd94aa 0x12d462c496f8dee) (w 0x30dc1b44999897a 0x247c556499d93f2 0x7a410e49199232 0x269665d8446923f)))) (q (q (q (w 0x33da37ac2050de9 0xd4c02a49af98a6 0x164c48388630abe 0x25aa431c1ef0b92) (w 0x275e2cb81ef068e 0xfe423384b907f5 0x12c48843fb8b2e 0x277e22d8a509223)) (q (w 0x1acc23c871309b5 0x25407181bd0a02 0x1e414f82428d67 0xaf44f341bf837e) (w 0x298c1958c568487 0x171450549e583de 0x7b403089108b8b 0x279e25a8c0a9223))) (q (q (w 0x53a20dc2c10835 0x26943c149f1825a 0xaf44ad83b0934b 0x90447c4a0b8c4a) (w 0x28a657b89c715be 0x181251ac0050f65 0x1b4c47c4a518b8e 0x2272369c62f0c9e)) (q (w 0x19d43398b9d09ce 0x22762c9862f0c9e 0x196423e85bd0df1 0x18fc12488f31392) (w 0x22743e44a699692 0x209c40584f314d2 0x2276002879b1706 0x28d444e89191049))))) (q (q (q (q (w 0x2276002879b1016 0x33405f84911985 0x24143fe84fb123a 0x21b248cc19302ce) (w 0x1a4c4b288cd019a 0xa1c4358b491232 0x24660c983150512 0x1e6c44e867d104a)) (q (w 0x227633080051016 0xdac1ff8c85044d 0x277c434851d02d6 0xdc4248acb0fde) (w 0x138c20888c70c5a 0xa1c188403788b6 0xe4308888e844f 0x58c0b381070886))) (q (q (w 0xa14144828712ca 0x2cca3f7c3150626 0x15a2447c8cd03ba 0xa1c188856984e6) (w 0x16041af888f156a 0xfec3d6899d0f76 0x164c3f781850ee6 0x1e9c5c1864f0f72)) (q (w 0x1ce43d787b514d2 0x1e342798661000a 0xbe23f7c89d006e 0x74600981d10e66) (w 0x32ca463c0b30c25 0x24643db48cd831e 0x1fbc33087af0f1a 0xf8460a85d88fdf)))) (q (q (q (w 0x26761e0854a923b 0x1ebc33089190e95 0x22a23a5c7ef0f1a 0x2ee23f7c41108b6) (w 0x16042b3415b82b6 0x321c01848a986be 0x18845f749df8366 0x29340db8877067a)) (q (w 0x164c1124a358556 0x99c12386d494d3 0x196417281570622 0x193424542478c7e) (w 0x1f407883249513 0x3de0b580f680fb 0x18fc3c78a090f9d 0x2d243d04a098cb6))) (q (q (w 0x80c3464a8b971a 0x18ec0b384d68d1b 0x2c8c2808aa1077e 0x9ac59e865f0cb6) (w 0x135e0c984a5155a 0x2536317858d1299 0x42541c5931505 0x2d2459d401183fa)) (q (w 0x1634315884a952b 0xb9413886689097 0x8f41784271860a 0x2a5e31782d6860b) (w 0x76c3568545118d 0x21b44e7865903c6 0xacc31f850310ba 0x2a665db855c918f))))))) (q (q (q (q (q (q (w 0x1bda54eca3f1465 0x2aa65a4865f0942 0xc1c17381610cd5 0xf1467886f282c3) (w 0x1d92183c6590cb6 0x160c4ba40898112 0x24fc27b8314955f 0x18e46548b491326)) (q (w 0x111a559c4910942 0x2b441884abf899a 0x2b4631c89e30cd2 0x18ec53e4ad985fe) (w 0x2b863288cf294fb 0x239258fc591164d 0xda2472c1d503be 0x49403d44498892))) (q (q (w 0x2c8e032815305da 0xb6a593c63f0c25 0x276e313840313b6 0xc9a595c021165d) (w 0x1654670895b03d2 0x1ccc17a4b2d99ce 0xd241a08c5096af 0x714057822896cb)) (q (w 0x24d417386690b46 0x328a2d1c2710042 0x10342058aeb1792 0x1152575c613066e) (w 0x2dca074c41901d2 0x1cf222ac58d18de 0x13a4018473d8b2a 0x255e20b844f12ae)))) (q (q (q (w 0x2d2438c8bfd0ded 0x14c22f89ac8e33 0x2e0623d8612935b 0x19641e286f90a8a) (w 0x18fc15988f3171a 0x2e7615986d11737 0x163e029858f0441 0x30a247dcc3d11f5)) (q (w 0x16743094ba5817e 0x10dc1c4838a9773 0x245c08443898866 0x3240c28a710717) (w 0x2f343a68b30922f 0x302e5d28b318c72 0x1d345994c159036 0x199c2eb87251833))) (q (q (w 0x2e342db86f908f2 0x305431c894113f6 0x2e94002881b122e 0x219a48bc3010606) (w 0x1e8c2c9892515c2 0x14414874f111e 0xe8412585be982b 0x1c7c55a84af062a)) (q (w 0x206c0ea8c150e16 0x16bc09c8543000a 0xa2419a4c15878a 0x2ad404283150cc6) (w 0x20a440d8b33150a 0x1f443dd8301000a 0x250460a8c1f85fe 0x20a425c84f313f6))))) (q (q (q (q (w 0xbfc3e88301000a 0x4da60acad10f76 0xc5425684990ada 0x268c181830113f6) (w 0x1e242b6c0c9030a 0x196260ac81b182a 0x312261bc65b1a06 0xae444b8c8b1822)) (q (w 0x18e441f4c498016 0x23ec20f8bb8989b 0x21b4159865b078a 0x315e38f85be98a3) (w 0x317632986511895 0x1074637c005001d 0x328e31b8856990b 0x187465188830ab1))) (q (q (w 0x26ba651c2b30b26 0x194462e85930c3a 0x328e65187d10ca6 0x196c246861f086d) (w 0x7541314cb38c6e 0x32cc19683d116d2 0x16bc2dc87a30542 0x20ec31b857b0cb2)) (q (w 0x19b434b43d19946 0x75430285ff19d2 0x16e43d18b690542 0xd3c40385830cb2) (w 0xcb41e783c716ca 0x328c41d86370e9e 0x20fa336c3ab0752 0x19b421b4cb393f6)))) (q (q (q (w 0x187c642882907a2 0xf463f2864f107e 0xae441d8cd11a19 0xaf466c8c6a8c3f) (w 0x316c635466d81ce 0x218262dc2bb03fa 0x3c41444d789ae 0x32fe34188369977)) (q (w 0x21a2661c62d0ce5 0x24ca434c7431212 0xc84041817705a6 0xaac33f888b12ce) (w 0xfe42338bd085a7 0x17e451c84fe9117 0x180433b84c707d6 0xc7c51985e30bfa))) (q (q (w 0x18f424886568bf3 0x249e2c889269213 0x312a51cc49d0cbd 0x93c13185cb0b86) (w 0x33463a789e717da 0x18403287010981 0x20ea260c7a30e9e 0x7c5d547019362)) (q (w 0xc4c18a8163011a 0xb3c0c981030212 0x22125d5c2c9056a 0x32840428831148e) (w 0x1eec15c82e118d6 0x9ac5be8829031a 0x1f42673c9a910c2 0x339e3c48ce7139e)))))) (q (q (q (q (q (w 0x47c06c86af0d75 0x167c30982e90166 0x124412586f30b3a 0x196c32c88c70942) (w 0x3ec40d841d0c7e 0x841598ce70272 0x20a2674c86d10ba 0xbf4674cce90a06)) (q (w 0x6046744cef8626 0x14d2674c7d119de 0x196446386130b3a 0x36400180b30c7e) (w 0x2fdc03a86af0a06 0xc440c0819505f6 0x21740108ce9062a 0x206c3e882b310da))) (q (q (w 0x14d6673813901f6 0x164c4c48a630e5d 0x1e8c2608cd099d3 0x33a6674883a99a3) (w 0x18bc0ea8cd103be 0x2e0c6744cd19246 0x24bc2468c710f46 0xb1c491862f0e9e)) (q (w 0x75c3794c7199a2 0x841e1854911f6 0x26f4503865f058e 0x12745fe860b0c76) (w 0x14d4638882915aa 0x14d63dd881b19ce 0x172c1fb82d50e5d 0x3124005807700f6)))) (q (q (q (w 0x1e8c19a84c10836 0x193c15c82e10e9e 0xc34279881b1232 0x14414883f0f76) (w 0xe4437942d58eda 0x1acc21e86130b3a 0x1b540de808d020e 0x23cc32c84a10922)) (q (w 0xacc54d863f1232 0x9ac3c482d50fa2 0xc4c18a80c9019a 0x1db40c98ba51756) (w 0xb5640d883f0a6a 0x16bc60f86ed0f45 0x2504651848d1566 0x1f443dd874f13f6))) (q (q (w 0x15b43c483f107ca 0x21ac48b883b1036 0xc3433080310eda 0x1db216ac2d509e6) (w 0x12945c3883f05a6 0xb543f2874f172a 0x17e2169c83b0b26 0x1f442d7867f0536)) (q (w 0x27ec479865f107e 0xa6e16a87e50e9e 0x1f943a782ab0bf1 0x8aa19ac78905aa) (w 0x223c54a422b819a 0xf414580968723 0x1a7c36b869300ae 0x1ae4403803b081e))))) (q (q (q (q (w 0x99426884f51062 0x5dc5198bc5091e 0x1bcc43d859b0b3a 0x18e44a083910f46) (w 0x206c3a78335107e 0x12842468ba5083a 0x1e243b6829b0922 0xb543f2883b05a6)) (q (w 0x25e15982e880af 0x1f446038c5313a1 0x103c35d811f012e 0x1ae420888070076) (w 0x131c26884f71062 0x16742cf8bc5091e 0xe4437985990b36 0x19fc41f86391282))) (q (q (w 0x1074279881b00ae 0x1244250848d174a 0x1e2441d876d0536 0x15e16a87e505a6) (w 0x17243d1888f1551 0xa6c24880570b5e 0x20ec16987891036 0x28343f240578eda)) (q (w 0x2b04241428b85aa 0x27ec13b84a10922 0xa6e31c890f091e 0xa6c4188ca10f75) (w 0x1f94145867f107e 0x117c219428b85aa 0xa2c02b429b8822 0x1f4202bc2d30f12)))) (q (q (q (w 0x2de441f86bf0a06 0xb543f2874f034e 0xa2c5f5876c8517 0xb4c3c480571052) (w 0x8bc0a1825e80af 0x247a145ca33153a 0x11c5d742d383fa 0xfc615583d8866b)) (q (w 0x1682241c2d50fca 0x1ff455f893f06e2 0x5f40b184ff1086 0x243c2478c1b0dc6) (w 0x273c31c84cd0316 0x266c4148ca11062 0x120c3c482d51036 0x5f602b88070b06))) (q (q (w 0x259c643823b18d5 0xaac33f8a4d0c5e 0x235c64383188317 0x1f9415580530b2e) (w 0x20fc0be874f05aa 0xb543f2874f0316 0x8ee1558b8e82fb 0x1f941b8c2ab0635)) (q (w 0x302c41f448385aa 0x5f43b684830cfe 0xb543f280571036 0x4a4655814e80af) (w 0x15e02b87ba82fb 0x2c0a7808b1921 0x120e2328a1c85ab 0x1c6227ac74d0ded)))))))) (q (q (q (q (q (q (q (w 0x5bc46a453586a2 0xb3a2fcc14f0632 0x1a7e06b8937004a 0x18bc02389890e5d) (w 0x1aee2358ce08d67 0x1bb6643810d11b9 0xbf417d83ef11e5 0x8c01282cc87df)) (q (w 0xaf463547fd867e 0xbc2359c04d0d66 0x2c4bc48438572 0x245e217811a921f) (w 0x321a2d1c6450b45 0x14c077848311ba 0x24de52e8788923f 0x1eea49fc057197d))) (q (q (w 0x15c41b874f146a 0x259e3b680050fca 0x259c41f8ad7126d 0x1db400287e50e9e) (w 0x143f286831052 0x1db402b88371052 0x5dc4bf887692cf 0x1db402b88370e9e)) (q (w 0x21de49f89f70f76 0x1d3c43b80c9126d 0x168a43bc93f0eda 0x218c41d493785fe) (w 0x1e2442e83fb1736 0x1d3c33e82c90192 0xacc20e876d1036 0x20dc56c883f0f46)))) (q (q (q (w 0x21dc3f2896700ae 0xab442b8a6687f7 0x164c60a883f067a 0x15c41b874f1946) (w 0x1eec1fd8ccf0eda 0x1f944b382b30c7e 0x19462e43fb90ee 0x30743978bcf15f2)) (q (w 0x15c41b84b90016 0x216c24c89ee927f 0xb2416782b503c6 0x3242d885b7174a) (w 0xa8449f878912f3 0x19642d785b90f46 0x1f444b3876d1036 0x2f1c16a493f87f6))) (q (q (w 0x12e426087a303aa 0x3243c4887f058e 0x1d3c49f860b0592 0x259c02b88370eda) (w 0x28a249fc3fb0fa2 0xae43178bef1312 0xdb444588630e96 0x305441f867d006e)) (q (w 0x1f943b6893f1076 0x259c02b883710ee 0xb1a01bc3fb0fa2 0x20a21fdc2b31736) (w 0x25a417a476d9206 0x684258822f136a 0x11a4292851d111a 0x8bc58282f090c7))))) (q (q (q (q (w 0x11a43a7888d0a2a 0x145601b8057106e 0x196c6258c211899 0x1454290848d0962) (w 0x20dc234874f10c6 0x31743b6803700ae 0x8dc5ab45158f12 0x20a431cc4b136a)) (q (w 0x218c3fc8489147e 0x1fe602b88370e9e 0x1db402b883707fe 0x149a43bc5150f12) (w 0x218c3fc84b10366 0x1db4234851510ee 0x1e2401b8057106e 0x20fc2198cba8a2b))) (q (q (w 0x3ec43184df090e 0x20dc283850b006e 0x20fa3fcc51500ae 0x20dc414800f0cfa) (w 0x218e01b80fb00ae 0x4cc2588cf90105 0x225c179888d1896 0x11a43dd82b91252)) (q (w 0x317428a87f910c6 0xdc02b88370e9e 0x335c449872e8a2b 0xdc02b883708d2) (w 0x20c02681128ff3 0xbcc11780bb111a 0x1cbc3f882c105e2 0x12dc1e88727103a)))) (q (q (q (w 0x15c41b874f08d2 0x14543b6830d006e 0x17042fe41138f12 0x19f415685dd0b26) (w 0x15c41b887f1076 0x220c50843d19896 0x2b7c65945158b26 0x312c3dd8057106e)) (q (w 0x20dc24684b70962 0x187c4ba472f80ae 0x20dc41d81df0b72 0x156230fc03700ae) (w 0x148428f85f50be6 0x72c11c8733111a 0xbc417988930a76 0xae430f8ca30ff2))) (q (q (w 0x15c41b84690e9e 0x44c3d1872f006e 0x1ccc17941138f76 0x1cca28fc013057e) (w 0x16a417882f50582 0x193c33986750a3e 0x1e24089876c8a3f 0x12344e58c1c8227)) (q (w 0x13041508155121e 0x44c0d48b830f46 0xdc02b88370c9e 0x7bc5f68cc48be7) (w 0xdc3a787a30982 0x299c5ef85fc8983 0x19c22fac67d12a6 0x12cc26f86190066)))))) (q (q (q (q (q (w 0x17042e38c4b0dbe 0x20dc33e864f0e9e 0x7c4422403380ae 0x186c5f480e505f2) (w 0x139c092885902ea 0xcc2fa807f00ee 0x20ec2c984c1048a 0x6a43a7864f0be6)) (q (w 0x15c41b80370226 0x199c2698cfc8067 0x170411e88cb0ba2 0x224c41884131546) (w 0x1fe41a687ef0866 0x18e409c881b0e9e 0x10e45788bd5083a 0xb543d1846914da))) (q (q (w 0xcc41f8cbb0972 0x20dc01b81a901f6 0x20ea072c11300ae 0xb543d180e511ee) (w 0xcc41f8cbb0972 0x15c41b81130352 0x1f42019c03701f6 0x17b2072c03315b2)) (q (w 0x1d3c2348ca30972 0x15c41b80370352 0x31c29a41138f76 0x20a416ac2c901ae) (w 0x1f44159881b0226 0x44e072883f0066 0x6cc5778aed07a1 0x11a4651867d067a)))) (q (q (q (w 0x1eec3c48a151052 0x15c41b874f0226 0xcc3e882b3006e 0x1f4438080e5107e) (w 0x76c62840e58066 0x2dc432c80d7058e 0x46a089c63f0566 0x20dc01b81a90d66)) (q (w 0x44c403846d00ae 0x285441f87890f76 0x20dc40d8829001e 0xacc01b80fb00ae) (w 0x2b4a007c0330fa2 0x11a402987bb135a 0xdc02b8837001e 0x76c2a28aea867b))) (q (q (w 0x32842d8883110ba 0x206c2c187bb0cb2 0x1f4431f82b3006e 0xcf4403800f0066) (w 0x39448387a2801f 0x20fa007c00f1076 0x1eec00786b315b2 0x3e01987d1006e)) (q (w 0xda019cc3d0a69 0x3c3f286830a22 0x1ce2007c057106e 0x1234406403797b2) (w 0x3960668afa80af 0xcf64a480250a95 0x1fa21e8c347086d 0xaac23a44c1892a))))) (q (q (q (q (w 0x14d63278cc28a23 0x3a2c2c585001d 0x15841b545ed908e 0x17a62b085e886d7) (w 0x3a1b6c56106d9 0x14f400745378a6e 0x177e2ef800e8a7b 0x3a2b7c56f001d)) (q (w 0x15c400745758aea 0x15ce2b9800e8ae3 0x1cfa105c5610415 0x162c00745f38ac2) (w 0x161e2c3800e8b17 0x3a2fac633001d 0x18c4007458d8b1a 0x18ae315800e8c3f))) (q (q (w 0x3a102c205001d 0x176c007453f8a7e 0x179e2f3800e8bb7 0x3a2f0c5e1001d) (w 0x81c007436786ce 0x7fe0ff800e840f 0x3a101c203001d 0x2574007463192ee)) (q (w 0x1ace51d800e8c67 0x3a2f2c5e5001d 0x2b1400746df9586 0x1cbe521800e8e03) (w 0x3a399ca87001d 0x2d54007473993f2 0x1d3e47e800e8e7f 0x3a3b6c997001d)))) (q (q (q (w 0x293c007478996c2 0x1eee524800e8f47 0x3a3e8c94b001d 0x245400747e594be) (w 0x1fbe40a800e8fd3 0x3a3f8c821001d 0x323400747f998ee 0x2056627800e900f)) (q (w 0x3a40dcbf9001d 0x2894007481d9856 0x20a663d800e9043 0x3a418c851001d) (w 0x227c007483798ca 0x826104800e9077 0x3a16ec2dd001d 0x2f9c00745898b12))) (q (q (w 0x21165b9800e907f 0x3a2bcc579001d 0x326c007484797ae 0x21664ac800e90a3) (w 0x3a431c5611349 0x212c00746f58dea 0x21de4a6800e9097 0x3a22ac455001d)) (q (w 0x1a34007458f8b1e 0x15862b08696801f 0x12ac06a865d0599 0xe4631c8390859b) (w 0x16342fa82050ae9 0x165c1fe8b4e8d1b 0x27ec24687788d2f 0x227e01b80050e6a))))))) (q (q (q (q (q (q (w 0xca41958bf30e81 0xe9c1d88a2f0e2e 0x20621d9c0370766 0x197c16380e50c7a) (w 0x2e945c1892f0cb6 0x1de439a4819971a 0x232e01b848d000a 0x232c44f88f30765)) (q (w 0x227e0648b088767 0x13ea465c45d089d 0x30c2268c4d11522 0x2a404148fd869e) (w 0x98c11782ed05d6 0x4940a2892d07aa 0xdc1e483d300c2 0x2cac17d82268153))) (q (q (w 0xb1c0eb82c91536 0x11f467d42278566 0x18fc32c88f30492 0x89e466822685db) (w 0x197a1e4c4a50cbd 0xdc46a43d58956 0x20e01b8082919b 0x223242fc03710bd)) (q (w 0xdc051488d806e 0x93e01b824e8147 0x114235fc0370d7d 0xdc1d34451806e) (w 0xa4e01b8292874f 0x2382194c0370651 0xdc1d848d5806e 0xcae01b832a8763)))) (q (q (q (w 0x1e4a192c0370649 0xdc3814793806e 0x238601b892c8e07 0x1faa487c03714ad) (w 0xdc4a947eb806e 0x24b601b8ae4922b 0x1eea49fc0371465 0xdc58a47bb806e)) (q (w 0x253601b8b5c9297 0x201a03dc03700f5 0xdc5f14807806e 0x20a601b882892a7) (w 0x283a4acc037190d 0xdc16e495d806e 0x1de601b877885bb 0x1d424b3c037198d))) (q (q (w 0xdc4334751806e 0x25a601b8b0690cf 0x282a4bbc03715fd 0xdc4f2497f806e) (w 0x153e01b854e932f 0x32024cdc03719a9 0xdc5b249a5806e 0x272e01b8a9c937b)) (q (w 0x277a4f2c0371645 0xdc43449df806e 0xa2e01b828a90d3 0x17e20c5c0370315) (w 0xdc37645f9806e 0xde01b891e8ddb 0x247e208861f0c51 0x5424fcc5f505bd))))) (q (q (q (q (w 0x14b20a8c2bf0472 0x20a505c9bf01ae 0x283e5358a0d81d6 0x23322c7c2050b1d) (w 0x287618c82f3024a 0x2334512c0eb11b5 0x28be2ef86729453 0x127e159849f0f6d)) (q (w 0x5ee17e817b0625 0x2e22519c62f1785 0x46251ac9ad06d6 0x11ac5964a3b92b2) (w 0x290e2c68572947f 0x3a2524c5df0ce1 0x22ac21b4a4f86ce 0x2742455c34715c6))) (q (q (w 0x316462985c7097a 0x297629d832a94af 0x297e1b684110869 0x1762533c3470d76) (w 0x92c1674a8784ee 0x2a0406487ed062a 0x1fb644788130f0a 0x12d42198c5f08e5)) (q (w 0x266a45ec413117a 0x28442ab841503d2 0x164c2e0853914b2 0x12d41e888bc94b3) (w 0x1fb452c8a570826 0x227411387cd0572 0x204c317823b0fc2 0xf463b487b70f3e)))) (q (q (q (w 0x56c4a6803911ad 0x7ec3f083090556 0x1e144f18c1b0492 0x1bdc59e847908fa) (w 0x27ec4a08b490b7a 0x1b841e888390c72 0x1e7c4098593111e 0x11521e8c7690f6e)) (q (w 0x2e0c41a47ed8556 0x2a5a1e8c79f07a2 0x159c0fb88bd8572 0x196442986070f9a) (w 0x1f3415982d4929b 0x36c50d4a57904a 0x184424f8af7105a 0x200c42e82c70f9a))) (q (q (w 0x11dc34e8cfa893f 0x157c1968c5318ea 0x28441af894d0b5e 0xcc4128a35105a) (w 0x164c24f81d503ba 0x95441a80fb1026 0x1edc3cf88030b02 0x1a7c019449f87a2)) (q (w 0xce409846b104a 0x20d24a6c5b91871 0xdb4019894d12ce 0x1edc31783d10f3e) (w 0x75c6114033893e 0x214c057847d03ba 0x23cc436885d1692 0x204c57b87cd0492)))))) (q (q (q (q (q (w 0x11940778c9e9437 0xf443db849f0066 0x127e0778a1a8067 0x81416d862510ed) (w 0x286e01987b70c5e 0x1bd4414805306d1 0x286c075849f152b 0xf443db879f0066)) (q (w 0x23dc41f88348067 0x14c403449f86d2 0x127e077849f0b16 0x23341698bb10031) (w 0x1ff449d48078b2a 0x1bdc22b86eb0ffb 0x17544a086110b7a 0x2c442228a010ba6))) (q (q (w 0x16041af8a7909a6 0x23dc41a88071006 0x3ac077882d093e 0x127e40980db01ce) (w 0x175430887fd08ad 0x1ff61af8b11088a 0x33f43fe8b6b01c1 0x1bac67d86b709aa)) (q (w 0x2d244a085bd0dee 0x1e123fec4d30b02 0x23343fe84ab07b2 0x204c416865b14f2) (w 0x200c3db863901f6 0x1ec45c48a56900f 0xc4409836b100e 0x62403c7b71072)))) (q (q (q (w 0x23642c982ab066a 0x1edc41c8031093e 0x12ac09187849437 0x196c26387fd02ea) (w 0x27fc104882d14f2 0x3ec4098077033e 0xaf4401849f0c72 0x201c3fc41238f6e)) (q (w 0xc424f8a1b0246 0x48e2a187b71072 0x20920bac9310221 0x5d435d87851122) (w 0x814029803706da 0xc3431c812311b6 0xcc41c8031093e 0xde3cf87b707a2))) (q (q (w 0x20e401b88f71069 0x892019c79f0066 0x26940884037809a 0x5d62ca89808247) (w 0x212a0cfc5911155 0x23aa104c53f03fe 0x12ac5c843d18b22 0x1e7e2fa8be4893f)) (q (w 0xc4c1358163026d 0x40c0198245062a 0x2a043c280c91026 0x22d4225848a826f) (w 0xc94219812b08e6 0x187431186250a76 0x1564531899918a6 0x28444eb85c912d6))))) (q (q (q (q (w 0x112e01981ef0b26 0x4dc002882501f6 0x279c09381be900f 0x266462c808b02a6) (w 0x18460e82590b4e 0x106c00c41278066 0x21720dfc0330016 0x6fc3e6841b973a)) (q (w 0x204c5af8127037f 0xa8440388350272 0x1441281370066 0x6fa093c30d01f6) (w 0x201c41a812703da 0x1441281370272 0xc34019881301f6 0x4de15e83ac824f))) (q (q (w 0x1d320dfc32f0f99 0x1e1416482c70186 0xf144098b8d0dee 0x2cf431f865b0cb2) (w 0x9721d6c7cd0f0a 0x87403388079306 0x164c508804d12d6 0xeb2425c2a1120e)) (q (w 0xcc42588350566 0x1da432c85af037e 0xeb63e6863f024e 0xfea448c59716dd) (w 0xa0410541138226 0x189429d85ff18d6 0x17343b685590802 0x201a1fdc5930542)))) (q (q (q (w 0xd52455c3ab00ca 0x874455803107f6 0x164c023804d12d6 0x200c0898835120e) (w 0xa841d681391122 0x6fc18680331026 0x49c3b486590b5e 0x2bda0dfc7cd0c7e)) (q (w 0x643db83ad81ce 0x6fc01981e703da 0xc3409387690062 0x7dc4db882c87f7) (w 0xae454b8721108a 0xfec44888030f6e 0xc401982a1037e 0x20d418681270ed2))) (q (q (w 0x7bc2c9887887f7 0x972401c03307f6 0x64005823300ce 0x241c0198047009a) (w 0x49c3b482a1037e 0x7bc2c9896b0b92 0x96a416c03307f6 0x20b43f283ad0be6)) (q (w 0x1da401882a1037e 0x17240f7830d024e 0xc6401803307f6 0xcc01887990fc1) (w 0x4e4409841a824f 0x20d20dfc1270ed2 0x33c41281bf0896 0x49e093876910da))))))))) (q (q (q (q (q (q (q (q (w 0x272c2e585c318d1 0x27c20dfc0330516 0x172c2e18c591332 0x5f400c43fb8066) (w 0xbbc41283fb183a 0x2c3f0829d037e 0xc409387cd0066 0x1f8453080328033)) (q (w 0x341c13141278062 0x1f8414e89410b5e 0x20e20bec0330062 0x1da4064817d0cfe) (w 0x643c281b10132 0x1f84019829d0636 0x5a447740318062 0x1854494417d82d6))) (q (q (w 0x5f40dd80831782 0x49c3db82b90062 0x311a018c0330032 0x344061885d167a) (w 0x196416485b70b62 0x1e1440982b30c7e 0x49e01887cd0032 0xb24064884b0ed1)) (q (w 0xacc41a81ef0b92 0xc43e68033024e 0x87a00cc0190f0a 0x26c050825d1306) (w 0x8044c588dc8063 0x944149403392b2 0x24fc4708c128143 0xa4c12c41278336)))) (q (q (q (w 0x15dc43a855c8363 0xa3a0dfc62506a6 0x1bc035815b0626 0x10d2037c1071526) (w 0x1dba0adc3870702 0x1bca128cb87172a 0x10f4309428f89ea 0x128465489928527)) (q (w 0x2cba1c0c9fb0922 0x2a845d580cd128e 0x7ec0c983150512 0x21ac1358ca91542) (w 0x2fc20fdc193062a 0xa845af8c1d0b86 0xfb42508500870f 0x112e3a8843287f7))) (q (q (w 0x132227acba51831 0x132628084fb012a 0x1d4642e828f10a5 0x1f3c0ea85930b89) (w 0x1e3c4b784f51666 0x2a845d285990ea2 0x13d624884a10326 0x15ac083843f09b5)) (q (w 0x1764035808d037a 0x1b6c39481c3051a 0x27044478b330e2a 0x25bc34883a310b6) (w 0x21ac13584a10922 0x2eac0668ba5062a 0x1bca1d1c1931542 0x206431e83bf111e))))) (q (q (q (q (w 0x197c32d850116ee 0x2a8418a886b0746 0x128459c43a38326 0x158a21fcaa116ee) (w 0x297a26dc3dd07c2 0x1b6e1a3888b08ce 0x19f4499888d0e85 0x31bc405471587f2)) (q (w 0x23242aa8b6e8e87 0x207c3a187d90556 0x2bcc1ca836d0e2a 0x11b4533805307f2) (w 0xaac4ee47158b26 0x1b9c33687ae8e87 0x1df411081e903e2 0x1f644ee82851352))) (q (q (w 0x1da62c980530e86 0x214c1a385af13a1 0x1afc24e87c51016 0x12340bb81870efa) (w 0xf7c1ed8ab909fe 0x1f6440f87610032 0x643b48761109e 0x21a43ec4769903e)) (q (w 0x1b6c40580051162 0x207c3b487150ec2 0x16040fb87fb06c6 0xf841ee84db0ad6) (w 0x205c2be84da8ad7 0x181c547456b8ad6 0x1a6401f47698ad6 0x30f41be80210d16)))) (q (q (q (w 0x202c16382c90da2 0xfa4407862d1092 0xf6c1b587fb0b02 0x183c03683df07ba) (w 0x1da440f85330c1a 0x1c543b0403f8ad6 0x205c01f860f0da2 0x299a34cc56b0a56)) (q (w 0x1b6c40546d188d6 0x14ac40b803f0d32 0x220c1e8403f8ad6 0x1b6e5f987c48d33) (w 0x205c30785290d31 0x13e234cc56b0a56 0xf6c34c880b093a 0x1a6601f801907be))) (q (q (w 0x202c38ac411086d 0xf6c27c848d093a 0x203c1bb832d07be 0x1a643fd858107d2) (w 0x15ac306803f0032 0xfe1ef83dd07b6 0x136a09fc13f0591 0x1a66220856b8c1a)) (q (w 0x13e43b4c48d0871 0x1e161ef83db08be 0xf7c1ed884d09f1 0x1ede24e8ab88f33) (w 0x1f123e6c5831371 0xaac35f872f0db2 0x1e62397c03f0b1a 0x1e1440784410806)))))) (q (q (q (q (q (w 0x1cbc3ec884f0ec2 0x202c1ee813f0efa 0xf6c27c881f0f6e 0x1cbe550817707be) (w 0x1bd4525844d0f8d 0x1f143d7880f040a 0xf7430882b30882 0x1cbc01f85df07be)) (q (w 0xf6c1bb444d903e 0x1136226832d07ba 0x14dc397c8770f5d 0xfc2268583102e) (w 0x19da226c363103e 0x19f42ef87d112f6 0xfc2c68363103e 0x1136226801906de))) (q (q (w 0x15d23c2c1ef0ed9 0x202a2bac61f06ce 0x3437347999632 0x2ae23e2c017002a) (w 0x14d436347d1891a 0x2fec30d82f30bc6 0x19fc49f8a310c9e 0x6229ac6bf035e)) (q (w 0x6bc00c446788ce 0x1a063408018835f 0x62234c4690031 0x142c00c46838d06) (w 0x6b60d680188a17 0x620d4c1a90031 0x19f400c44b98972 0x12ee25d80188cfb)))) (q (q (q (w 0x6225bc4b70031 0x141c00c43f587ea 0x138e27180188a0f 0x6226fc4df0031) (w 0x139c00c44e189c2 0x1396272801889cf 0x62282c5050031 0xfe400c45098a12)) (q (w 0x143e287801887f3 0x621ffc3ff0031 0x144c00c45198a32 0x11b623680188a27) (w 0x62230c4610031 0x146c00c446388c6 0x116e22d80188a37 0x62286c50d0031))) (q (q (w 0x12c400c41b5836a 0x145e28b80188963 0x62259c4b30031 0x68c00c44dd89ba) (w 0x6860d080188347 0x620cec19d0031 0x6cc00c41b7836e 0x149e29380188367)) (q (w 0x6228ec51d0031 0x148c00c45218a42 0x6629280188a47 0x1002277c4f309dd) (w 0x13cc239440189e6 0x12fe27984be88e7 0x11ba0ddc4f30375 0x13cc342446f89e6))))) (q (q (q (q (w 0x14962c9892489e7 0x293a342c07913bd 0x165c3a146bf88ca 0x1d0e1d489ae8d8f) (w 0x5823ecc30d158d 0x191413841618c8a 0xe4c1e3800c84e3 0x7fc2ba47e1872a)) (q (w 0x138c4b045758a7e 0xf741ed87cc9007 0xf7c2b583e89027 0x20662c0880f0ad7) (w 0x1a62412c3f90c09 0x15aa34cc3df07ba 0x29428e456b8b02 0xd8c40f482d8a42))) (q (q (w 0x15ae2b58739106b 0x1eba34cc5830d31 0x1a641b1881f0dea 0xda42b588170d33) (w 0x116c233880f0ff6 0xddc20188ac8ad7 0xf7c1ee83db0882 0x21262b585831073)) (q (w 0x212e1fa84b70a39 0x12c43e28acb1069 0x2124461861f1226 0xe64039807100da) (w 0x15ac425839f073a 0x20d2424c7fb102e 0x12c43e285db0cee 0x212c42483f90a3a)))) (q (q (q (w 0x14ac26d48498ad6 0x2124426c57d09b7 0x12c43e24849902e 0xd1c2c8851d12a2) (w 0x21242b5884b07f2 0x213e25884329093 0x18b440c48698826 0x21a43e28acb0c56)) (q (w 0x15ac4258363103e 0x10c22b5c8490ff6 0x131240cc47f090e 0x20643e284b71172) (w 0x119c1a3859112a2 0x212622687fa898b 0x1aca262c56b098a 0x207c27384db122a))) (q (q (w 0x131440b83f906c6 0x20e43fd44db8ad6 0x1fea26dc80f09b6 0x136c23384490d32) (w 0x15ac2628817101e 0x112427188348893 0x26f41c644498ad6 0x119c26e83670f46)) (q (w 0x84c2b944db87f2 0x13843e246998c06 0x1a642f085db0106 0x31b41c683950682) (w 0x1a661fc84670ad6 0x5b43e284b70a4d 0x1441c280831032 0x10ca0b6c4670ad6))))))) (q (q (q (q (q (q (w 0xe5c4de847f090e 0x119c2b585e102da 0xe5a1c2c69907f2 0xa64270816d137a) (w 0x15ac1c28603122a 0x5b634c83f908ce 0x180c48a84e71069 0x1fec1fc816d0bb6)) (q (w 0x11242bd85830afa 0x5b62b584c5102e 0xe161b1867d103d 0x1104407416d82da) (w 0x123421b84030822 0xf7c1ee83db09f2 0x2ae40b6444982da 0x1ebc20186da890f))) (q (q (w 0x1ae4407844110ba 0xf7c1ee8487091a 0xfc31981d50a6e 0x207a220c44d0ff6) (w 0xf7c1f08441178a 0x2f14397881e8883 0xf8601f83df07c2 0xd9c3d189fd1379)) (q (w 0x213422e890d0c3e 0x11241f08441102e 0x11ac3e88892889b 0x20445a448782da) (w 0x1d845c3877d0256 0x14f437389bd090e 0xf7c1ee803f0a7e 0x113440783e10c4a)))) (q (q (q (w 0x206224834902da 0x160c224832d06ed 0x110440b80810ff6 0x202a040c3dd07b6) (w 0xe140b6c0810f6e 0xf7c0408798870b 0x1fc43e243df87ba 0x113c20b84190652)) (q (w 0xd8c40f85e509c6 0x18c40ff816d08c2 0xf7c461861f06ce 0xe64039807100da) (w 0x21242c3839f073a 0x1c6051851c80db 0x205c04088131015 0x18dc32c407380da))) (q (q (w 0xe1440e85af0e7e 0x1ce03987fb106a 0x1ce039816d07f1 0xf6c03987cd0ff5) (w 0x205c040880b07ba 0x1e4201fc03f00da 0x20ea036c755000a 0xfd42934073840a)) (q (w 0x28e01f89648103 0x1d720b6c03f1381 0xfc34941ff807e 0xe1601f86f686c7) (w 0x1d21ccc03f0d41 0xfc3514075807e 0xe7e01f86a6873b 0x1bf21edc03f0d55))))) (q (q (q (q (w 0xfc37d43dd807e 0xf8601f869087bf 0x1be220bc03f0d11 0xfc3794441807e) (w 0x113601f88ae8893 0x2cba243c03f1509 0xfc59d44c5807e 0x126e01f849a89c3)) (q (w 0x2f222b5c03f1709 0xfc5e64587807e 0x18c601f8bf68bcb 0x32ba278c03f09e1) (w 0xfc1f24633807e 0x1a2601f86e287cb 0x14b2348c03f0d69 0xfc5cf452d807e))) (q (q (w 0x1a6601f86d48d27 0x2d0a350c03f14e1 0xfc55a46a3807e 0x1aae01f8b288d4f) (w 0x216a35ac03f19f9 0xfc67d46d5807e 0x128e01f84a28db7 0x91a371c03f1231)) (q (w 0xfc37f4247807e 0x1bce01f8b9c8dcf 0x1c62183c03f060d 0xfc55446f7807e) (w 0x1bee01f88fa8df3 0xfba37ec03f1755 0xfc11343ef807e 0xe4601f8390844f)))) (q (q (q (w 0xbb237fc03f1661 0xfc2b642ed807e 0x1c6601f89788adb 0x282a397c03f186d) (w 0xfc16a475d807e 0x1d8601f87fc85ab 0x44a20dc03f0835 0xfc1474113807e)) (q (w 0xe0601f8380851f 0x1d423bec03f12dd 0x139c33b403f807e 0xe123a8c67d049e) (w 0x54a19dc33b0dd6 0x2922034c069128a 0x162c26d47998c56 0x104430f83671196))) (q (q (w 0x12dc2588bf089b7 0xd1c35c89510f5f 0x104c25888408f6f 0x1f365088c628f8b) (w 0x194e32886530fa9 0x1b023e8c2650105 0x2a4434c46c183fa 0xc44189809104da)) (q (w 0x166c22447f18c72 0x11e432c87fb878a 0x279442f47fd8c72 0x225c405c0850faa) (w 0xc0c3d987c90732 0x1e0433582ff0602 0x16fc23b84990e3a 0x25041e2859b0ff6)))))) (q (q (q (q (q (w 0x18e4122848d0ffa 0x202a3fec9fb0a86 0x1104243889708ee 0x30643c087b30f92) (w 0x2e9438c82ff0dfe 0x25042d885b70fe2 0x209c00389fb091a 0x32923f8c2450ffa)) (q (w 0x2c0a781550252 0x1ce2fa80728ffb 0xadc30980b30591 0x217a405c74d0a8a) (w 0x219c3c0480f8c9e 0x1f2416486370186 0x231c52a880b0d1e 0x16c42db83a30efa))) (q (q (w 0x163441381db03c6 0x204e2d781d50b26 0x135c3b2803718d5 0x193c15c88670f02) (w 0xaf45e040378542 0x894023804d0e6a 0x2d240bc62f18b6 0x25c30980b5887a)) (q (w 0x234083859f0b3a 0x2fc34c828f037a 0xbec17e84910942 0x21ac32d82c9062a) (w 0x205c3b28193170e 0xdc3e482b30c7e 0x9142d781d51026 0xde3d986610542)))) (q (q (q (w 0x10f631684e30ce9 0x86a409c5971049 0xd7c4db81f71626 0x172c2e187d49033) (w 0x207e1fc8394903b 0x1132412c5970bf9 0x19a4548859b04da 0x18e418983110122)) (q (w 0x1f744a0865b078a 0x272437948358c72 0x1ba379c2b3058e 0x6f45a2810713b2) (w 0x2a6c34c86d7011a 0x3340ed8b750e9a 0xb241638315017e 0x15f429586f30326))) (q (q (w 0x193439f48398566 0x217401b88529093 0x27d433a40378f36 0x172442e81d50b26) (w 0xdc26f879b104e 0x20ac32688491072 0x20e417f88349073 0x20a41ac477061a)) (q (w 0x18020d1c1a3036e 0x118428e4839849e 0x21362ef88309093 0x2c0242dc4e70ce9) (w 0x7dc10e487585fa 0x1e6626f879890f3 0x15642fe828113d9 0x155c1e385fa9117))))) (q (q (q (q (w 0x22ae0d68082911b 0x164c3cd82a1102d 0xe74413868b03ae 0x208a456c1d50d42) (w 0x1ffc4a988271032 0x2244310857b0b26 0xa1404a8c6b102e 0x22b40428189062a)) (q (w 0xbfc17d882b0f66 0x217401081d502f6 0x206643680c3172e 0x1ecc456826705c5) (w 0x2e5c42e80210566 0xb9a171c86d0186 0x4ec171882b0c8a 0x206418883130122))) (q (q (w 0x1f240bd82b310da 0xb8e113876482f7 0x14c3d980eb0221 0x89c18a876502ee) (w 0xa843cd8915050a 0x18945358a6e9033 0x18bc1718bc101d6 0x1ecc17f81d51056)) (q (w 0x1e6c40c831110ba 0xa841568299122a 0x20aa171c593050a 0x1f5408085dd0fb6) (w 0xcb41f583c706fe 0x17242928a830bfa 0x164c113879b106a 0x206615982c90ffe)))) (q (q (q (w 0x5841f286930b45 0x1eca0b0c2b305fe 0x5844158817902e 0x21740ea88190eca) (w 0xacc3ff85810592 0x5863c082e30b26 0x205e42e81d5102d 0x1cd410080e70245)) (q (w 0x1ecc48083350446 0xb8c2c9876500a6 0x20aa091c1610f02 0x1724409803707ca) (w 0x58409182270f36 0x1f5201bc78105c6 0xfcc0c9850109ea 0x2074302881307d6))) (q (q (w 0x26c43cd82a1106a 0x20aa091c5970f92 0x48c3b28007102e 0x26c43cd82a10b2e) (w 0x2c9a091c7c9104e 0x1f2415986ad0166 0x44c5c683a282c3 0xb8e01b88270cc2)) (q (w 0x58417189371055 0x840ed81230ffe 0x14ac164885d1362 0x1f241598037104e) (w 0x1604585403782f6 0x1cc1a2879a8247 0x1ecc33485d10fe2 0x28ba039c63f05fe)))))))) (q (q (q (q (q (q (q (w 0x1ecc31588770c3a 0x1622039c0731056 0x1a3a0b0c7f901ce 0x99c0e286a70042) (w 0xc4c42e886d174a 0x5ee15982e50622 0xde3e4803700e5 0x1ce15d82bd0e2d)) (q (w 0xf0c16382d5051d 0x281c32f892f0c76 0xb8e61e8bfd0cb6 0x1bdc172cb4b0f49) (w 0xb244368a550fa6 0x2ee401f43458d3e 0x1f4c159863f10a6 0x1bda01fc7a51696))) (q (q (w 0xd1420f803f06a2 0x12ac253878b0352 0x30f434f82e3091a 0xfe002876f17fa) (w 0xd621a2c1dd06a1 0xfa1acc6f7187a 0xb3a01fc2e3093a 0x2022012c0250046)) (q (w 0x1aec23c847b07d2 0x1ba4419836d082e 0x150c415833f146a 0xad416443f38782) (w 0x941f984230df6 0x3c404143f38782 0xb8a078c0e719b2 0x76436a4417893a)))) (q (q (q (w 0x101c20480d30842 0x2472069c4250856 0x8143c441d984ea 0x12ac21544078b1a) (w 0x125c25483dc8813 0x8406284250d2a 0x1544567860d0a5e 0x160c199854b1592)) (q (w 0x165c1fc8396818b 0x108e18a87e68843 0x59413a85a11239 0x28044db85631276) (w 0xd7c2958333154a 0x125e25c878a884b 0x12a631a8a1f1295 0x132227ac5d10245))) (q (q (w 0x28d431d883306f2 0x94432f865b04d6 0x63425288611352 0x16742cd812284a3) (w 0xde44eb880886f3 0xe8c3d2863b0cb2 0xde432c452f8dc6 0x70c5a245518c76)) (q (w 0x2dd4454802111be 0x182c30382c70592 0xfac23a458986be 0x19641f985af06ee) (w 0xd7c2a885890cb6 0x14bc3b786bb1012 0xfce142883306da 0x1e941218593132d))))) (q (q (q (q (w 0x18a43b7853b0dc6 0x1e2c31a8411146a 0x15a4051425184a2 0x20241af855107de) (w 0x1dbc0ca81810d76 0xfcc29783150622 0x6fa1f9c83306da 0x1cc1d181f10c76)) (q (w 0xfcc51a82510ede 0xb5a039c30d09e6 0x6fe2fa8205106e 0x275c3b786e30f49) (w 0x9462c088090da2 0x2ac2039c1bf00e6 0x1dbc1d185310b36 0x9441f98659146a))) (q (q (w 0x1854310830d09e6 0x188442280730c6e 0xf641f1407380e6 0x14c3dd425192da) (w 0x20ac3b7846b07b3 0xb3c06a80c90f7a 0x25d44a485831012 0x7542b5883c87e7)) (q (w 0x165c0298225120e 0x196223ac7a50542 0x275c305883d0e32 0x14064882b0592) (w 0x11d63d284750ede 0x14be0ef85b907e5 0x161a23ac24508e9 0x18f4164854b0186)))) (q (q (q (w 0x196430586070c76 0x11d440445698b06 0x11d61f981db0ad2 0x16c459e8b6b051d) (w 0x16262b585698b6e 0x11d629787a508ea 0x2dfa297c52f0b11 0xf5406183c10b0e)) (q (w 0x18f4164854b0cbe 0x196430586070c76 0x15f43f687bc87ab 0xfcc0ed81e307aa) (w 0x11d43f343f38a5e 0x11b429343f387e6 0x2fc223ac3f90352 0x18411b87171642))) (q (q (w 0x2c4c2826304b6 0x4a405487168a5f 0xa2c0a540a98016 0x2a45f840a18142) (w 0x94c05040a9825a 0x14ba050c0a905ea 0x2572050c0a1053a 0xf4c5f8848108fe)) (q (w 0x28605489cb0142 0x4a409381ed0e2d 0x2c5a589cb0286 0x7b40d840a18142) (w 0x8dc17b871700c2 0x2c05083ab076a 0x2a61fa83548143 0x2aba093c2050f3d)))))) (q (q (q (q (q (w 0x1df20a5c1df0b72 0x16c41638b69162e 0x1a0c18d41b192ea 0xc82145c2ab04a7) (w 0x13e214ec683036a 0x11ac08d42f78126 0x166c2eb447f80a6 0xbde17b84fa8903)) (q (w 0x2f120bac1f102e9 0x166c32c452f899a 0x16761fc85fa8b0f 0x27da371c46d1235) (w 0x149a374c1af0d06 0x11c237bc46707f2 0x11c6291852107f2 0xd8a1eac56907a9))) (q (q (w 0x20a2b4c289050e 0x15a4318479f8366 0x217443a81d70d1e 0xca620a83288c63) (w 0x15ac0f181db07a9 0x1eee1b6816087ab 0x1aee02989ad0d76 0x6fc0fe835f13b5)) (q (w 0x68404147f18c32 0x1b5240cc1b3102f 0xb3c40ecb4903ba 0xf0c1df8376906b) (w 0x7c41a98a98906f 0x6c440584e0915b 0x160c25086590b62 0x1a1c42e48af8cb6)))) (q (q (q (w 0x191417f817a9163 0x22e648280a282f7 0x111216ec2dd08a9 0x230e1af88a90c1a) (w 0x20f23bcc8ad0ef1 0x288a464c9b7195a 0xcc18c48cb8dda 0x84c18c40339452)) (q (w 0x8044ac88cb0232 0x256418c41198066 0x46407588cd0427 0x2b32019c0330402) (w 0x181c2b2411986be 0x83e10788da9197 0x256408848ef8066 0x237451d48fb91ba))) (q (q (w 0x7b447b87949233 0x62c40488051237 0x2624382491d8066 0xcc1088137123a) (w 0x1243768318923b 0xcc10c891d0c32 0x247607388fa8ddb 0x249601981e90dd9)) (q (w 0x249438281f10dd9 0x1bb601987ff123a 0x24960da84690235 0x24c641788f70f39) (w 0x7b41b58b89195a 0x24ce16e803303e2 0x76656681d91621 0x95641e82550f49))))) (q (q (q (q (w 0x7c40c581ed1266 0x1bb449282dd0066 0x249465682dc9267 0x79c0f48930924b) (w 0x1bb401989250e62 0x247416e836b1712 0x62c12a49259266 0xb7401981e703d2)) (q (w 0x9540c5871684ab 0x1bb448e8933124a 0x208c656829c84ab 0x23ec0c580ef1056) (w 0x86416e86ed04aa 0xc6210cc5970066 0x256447d80eb119a 0x84a10cc21911ae))) (q (q (w 0x84e019820d0402 0x1074363846f0515 0xa7212ac2130432 0x1bb61098a25119a) (w 0xe3a1d7c3af1011 0x25621c7c3af195a 0xdc42f7811b0506 0x84c51288cd0446)) (q (w 0xebe01981cb04aa 0xe3c4198cd30f05 0xcc0ea86c70316 0x246406d821305ba) (w 0x46c0d382190dda 0x285c396418b84aa 0x69c0c581f10e62 0x246407380330236)))) (q (q (q (w 0xebc10c86ed04aa 0x62c07788fa8317 0x23bc08583188317 0xce019818b042e) (w 0x7f41698a251229 0x84e63787fe8317 0x332430b81310f99 0xaf402688b505b2)) (q (w 0xcc3eb821301ce 0x1c1415e8c6b1012 0x83c02680470316 0x62c023870501ce) (w 0x1f0c1d686848263 0x754100885d0106 0x5a448a82250446 0x15ec09888b50222))) (q (q (w 0x15f440280e7057a 0x23fc404420f8b02 0x39c1078213042f 0x160401987d7057a) (w 0x3ac4c68110841f 0x1c1419a8285122a 0x20140c58131041e 0x15ec2c0857d0fae)) (q (w 0x29ac3bd420f8066 0x245414c89a901d6 0x62c3828335050a 0x1e52109c0330fae) (w 0x202210cc2a11706 0xf0c57b8b7f190a 0x1f0c01282b50162 0x26c432082c71292))))))) (q (q (q (w 0x28f212ac1df184a 0x79c10e42dd808e 0x1e5416e870503fa 0x2014075821904aa) (w 0xcc3eb820f0426 0x43c02480068433 0x2f7412688090c32 0x217415d87c318d6)) (q (w 0x88c5de81d50e0a 0x24540418201043a 0x1f5c07d82130432 0x23dc40440498066) (w 0xaec0f38c6b0f2a 0x2ef40988705100a 0x20c100821d0446 0x31ac4044213922a))) (q (q (w 0x11a438280070576 0x44408a80470262 0x12410980eb0342 0x12601987d701f6) (w 0x7b4402894d0f29 0x894485870503e2 0x126024804d055a 0xf0c5bf82b7058d)) (q (w 0x252445d841d0046 0x2a5c4048007184a 0x70415d81e70f2a 0x75401987d701f6) (w 0x2a5c15882c68047 0x8c382891b1012 0x164c44381d50422 0x238092)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,5704785945),(3,1026937271796375576),(5,102815948365981),(6,128657491853445),(7,9408947487359381135462),(8,824253850504642696),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(14,2415992837),(17,60453043232240497385594952),(18,565253),(19,8560226109437932511365),(20,574470677118448055489593131141),(24,4787228092525588892457806144503953),(25,12953510041),(26,1107991623756079261),(27,1153038065322328129),(29,40134322102277),(31,139646433140801),(33,972865490711093381),(34,882800644452352133),(36,70125077059520830200668232),(42,900803498022609028),(43,1031443076219478109),(51,108312365498509),(52,66498779337630495162974340),(54,864785696656367660),(55,50512408248384140502506881560728371204),(56,633891799004123791236437123168),(57,76775239113682045968851009),(58,222654191878160),(61,923333042776555660),(62,63475874371180876157657220),(64,9445723876418326364256),(65,11678236816),(67,88860106493802453114667042),(68,954846692409614360),(69,990887036516016261),(71,29319845709387882234544132),(75,67074169061402),(79,127554490237073),(80,9371815286988483043454),(81,4648863265240255807504),(84,7822360849539354624096),(90,3505286743602889973783),(91,1044961021390299300),(98,486444290798067741),(105,2150192940044019953062291205103645),(114,55528692850693),(116,9076770979995400216723),(118,116561655931021),(120,7748456765357869441171),(123,963858841145106578),(124,963870386419859607),(137,454916343821983772),(140,3837386685926860963862),(144,824255500577439880),(145,495452590436966473),(147,12550856806),(152,70126147047254792164417608),(155,1107986124788408467),(159,51130646405149),(160,7969961814379738636420),(164,14831755328),(165,6778593325),(168,1017916331868324003),(171,549474892626935839),(173,959382183378231495),(175,12953501724),(176,1031424930250555494),(182,3800475185030400983044),(186,125909249630341),(189,69823350923289),(190,102816619438239),(197,1044961019913592985),(203,6107603012),(206,88521357631584),(207,1031445275242733732),(208,88521357598816),(209,106114550341728),(212,88521223381088),(214,88521223315552),(215,106113677893728),(216,3837377684225365975076),(217,88520954880096),(218,106113677860960),(219,106113677795424),(221,5940563246247708852321),(222,53332622581777),(223,15369429094),(230,128654404575399),(231,9224480046622017118371),(232,75566239552129320743100572),(236,2555846084784310705146827488018448),(245,1058471818326024355),(249,1031419433027993733),(253,572010483352444953),(255,269902968419044799595709349892),(257,11745419366),(258,12282290278),(259,100616522457190),(260,17114095718),(261,819750800901554279),(263,900820541056557159),(267,7379521886082231681096),(275,35738087694361),(276,32038231518424479794610180),(277,3020103685),(285,2089153),(289,135254360121491),(291,292768064599375888),(292,3959791642),(294,102816619552918),(295,11879686302),(296,619028357213393083474770182301),(297,12953452640),(298,4056935052123268156212280763621421),(304,31435797993682746101833796),(308,35738289037351),(312,69822948196399),(325,1581152),(327,32947139699608022293979154),(329,4501446958981254103063),(331,8560190076241860485272),(333,120960709206169),(334,106114684493920),(337,8707732492637753811089),(339,905318643394617489),(340,1044945627421900945),(343,12953321617),(358,59379332448285),(361,1044961019913699491),(362,5704663085),(366,1044931882184286341),(369,753749),(370,76774906955182486582181932),(374,27380899885),(375,792728652911124544),(378,12550750362),(379,53332622934033),(386,1126029112009703587),(387,36876074884939264656195628),(401,1810491),(402,108312768168068),(403,109412279795844),(404,117112149655684),(405,124805442584708),(407,1351739),(410,1044961019443748997),(411,468429893161000965),(413,32039855012065095822385156),(414,3984965150914137309189),(418,218256078315538),(424,218256078159876),(426,954875284611965060),(427,1026932878649892996),(428,696365),(429,1026937276964839556),(432,179226167279687),(433,217706389553168),(434,12027664489611946131464),(435,118210990497894),(436,14362935495),(437,13423403111),(438,14362927207),(440,2097345),(442,4058752127208773902383),(444,490951190168395849),(448,572010483352477741),(449,990909030104375495),(450,217710416576588),(451,76774833105157995984101502),(452,77379960309448088193933488),(453,292751569643012113),(456,69825498292249),(460,213858098855952),(462,215507366297616),(463,220455168622608),(465,4649056944766667202585),(466,26642513949),(467,112710814679172),(470,1148520721598849171),(472,120407396073604),(473,729663412841750553),(475,9224480051020600803506),(477,3099282703358974140420),(484,7248551965),(485,1153052362061488304),(486,8412688192243150037129),(488,1031448573777617060),(490,57181383000093),(492,972888032712794214),(493,224853215133712),(494,224307486343244),(495,216061149134924),(496,220459195646028),(497,824256599485014168),(498,69825498456123),(499,7248388125),(500,463922444504809545),(503,3911146628528636125200),(504,12953297049),(505,139646433271837),(506,14027432032),(508,14027399264),(509,53331481927712),(511,14026940512),(512,941364485729419361),(515,135255702298726),(516,46733807820820),(519,982961267046057394157905920004),(523,794709),(525,454916342882205721),(528,972888033585070176),(529,1144019866924482592),(530,38085000704554443385512009),(532,6778749005),(542,1153061709118365792),(543,14610298741269008359456),(544,32040076413534074370097180),(548,4021867644610805334060),(549,8117540287062253871261),(550,3911115109377417396240),(552,8191327264458147430550),(554,12282364006),(555,38387305910397901178519568),(557,119311441764448),(560,119311441666144),(561,119311441272928),(563,119311307448416),(564,119311307055200),(566,119310501748832),(567,977398781112287329),(568,633892403614634591978979000416),(569,977398780306587745),(570,9445723868168767873120),(575,117111478550681),(576,1648378493828644910),(577,7933005275836261277832),(579,1783495275789672464),(583,572024230268117079),(585,125357748953229),(587,9371941402068545962012),(589,1837526928593756245),(591,59379332390932),(593,2150175606465544301824016914726916),(596,118209782366352),(600,121510733455456),(601,121510732996704),(603,121510330736736),(604,121510330343520),(605,121509793472608),(607,995415378645057633),(608,6107602964),(609,50583239426073),(610,1697253593662961614852),(612,262472608174219037550970257440),(616,572024229395660831),(619,53330676260889),(620,12913288357932669026334),(621,968391031362732128),(622,122610245099616),(623,140202699612256),(624,217711490449505),(625,140202699579488),(626,122609976205408),(627,140202699120736),(631,1004422578033639521),(632,29015916919841163728584720),(633,141304291393633),(634,1076416942367760457),(638,3579091739247529959453),(641,6510256187),(642,122610379268192),(643,141302211256416),(644,122610378874976),(645,141302211223648),(646,122610110439520),(647,122609573568608),(648,1153051262348558529),(649,141302076940384),(650,15772459058),(651,141302076547168),(652,119311038685280),(653,141301808111712),(654,9445732885817342951520),(655,9445881518896750887068),(656,9445732885817342558304),(657,9445732885816805687392),(658,15369535661),(659,9445723876418527690848),(662,3726688208735562776580),(663,69826371133527),(666,140200686084253),(667,15369789542),(670,15772442726),(671,15235047526),(679,9445881521099733450896),(680,58830785011785),(688,1144045712696500327),(692,1783461189855322142),(693,6778290205),(694,69823350677529),(695,9076870068534930620518),(696,9076870068534930358374),(697,1071984267951915110),(698,1044953324540158054),(699,120960574849203),(700,1130534360635875430),(703,463926292661215268),(706,15638241382),(707,8188190827),(708,59930162069533),(709,15638012006),(710,1908838),(711,905324141422518374),(718,9445804952208547586144),(720,499958389490360388),(721,38385682434769485039968277),(722,1153061709118619883),(724,131403183644834),(738,1058473471150235812),(742,8560320691627646886052),(747,1648378493627318318),(748,1648386740300103726),(749,16040943718),(751,17114718310),(752,16040452198),(754,217711490408545),(755,140203772993638),(756,1144045712696524903),(758,100617126215782),(761,100067035111527),(762,16577388646),(764,990898031632294039),(783,16577650790),(789,17114783846),(792,3578961116714045161476),(793,1783461189653897245),(800,57181383196717),(801,69825498669118),(809,1130520068394278996),(814,7248511027),(817,1130529415317070011),(822,1148518520830763155),(827,140754603065566),(828,137455530893482),(830,17249067104),(832,141304358510688),(833,17248559200),(834,139648782508177),(835,3689546993468761587716),(836,2361467000100271407120),(837,216056316706820),(838,124258102992998),(839,218255339962372),(840,1842025578270933025),(841,29016618026728600356749336),(842,224852409729028),(843,110514207752337),(844,220701673461628944),(845,3252489),(846,3350793),(847,696325),(848,454888853145362448),(849,29017724844893168734535704),(850,14757800630218742456338),(851,1783461189653897241),(852,2147688453),(853,38387305887873854989656080),(854,25388696716618210033680388),(855,3252501),(857,9445881498006969516134),(858,4685905389770114441244),(859,3350807),(860,1031445275377049801),(861,1031441426146582681),(862,3350811),(863,9076766468696171503718),(864,8449433042358728163491),(865,6174646317),(866,3252517),(869,3252519),(871,3350823),(872,1031441426146336871),(873,77380661137087606228795546),(874,3911115109376611991556),(876,1941563),(877,224307687669805),(878,3350833),(879,1071984266945257574),(881,110511657263200),(882,3350847),(883,3911115112128210075664),(884,12953296992),(885,3252549),(888,3252551),(889,55531780136985),(890,140201021595750),(891,9445723874768790487136),(892,1783484832576913453),(893,477428294846005252),(894,53330676228116),(895,572012684523020306),(896,1071967224515027046),(897,56523665410635824920395908),(898,900808995714924616),(899,774708206148550700),(904,14462814860124271362078),(906,120960709206212),(907,1144003375592931454),(908,59930161946649),(909,1026909785281298532),(912,118209782366361),(915,137451504246947),(918,729668911339962396),(919,224308560142381),(920,963859390498111574),(921,1062975419899781222),(922,954852191243370580),(923,864780198695960640),(924,140203102093414),(925,129205167079597),(926,1062975419631042693),(927,140754603163750),(928,100066430959748),(929,8634121187518869840077),(930,60452784982333112796184708),(931,729666712316706840),(932,65893984305373307922112576),(933,1148517972080861209),(934,218259836411922),(935,1044935729870864486),(936,1148548758742868064),(942,30529029805966681960906773),(944,21103583768891741186421643085634445336),(945,224852409786389),(948,118761551593565),(950,129757741351014),(956,8707894648066150776978),(958,217710416633932),(959,1053962173263609884),(962,129757741424742),(964,1108014716520022118),(969,990909028560691332),(971,425883413369146834369548369936),(972,9445881521097921052768),(975,783714856452956256),(977,129207046316134),(981,1153061708849963223),(983,9371999953267587006560),(984,118210050842777),(987,628943666104088004931225632864),(989,8449572665492921065608),(992,837758600931737658),(994,8449595192838920413280),(995,1148520721598955670),(998,8560320698775345209508),(1000,10604380207),(1002,1053962173800874068),(1004,106114483224661),(1005,69823350923296),(1008,579426064126848921316006887557),(1010,15369347174),(1012,102815948365926),(1013,986391133604241540),(1014,12953509990),(1015,129205167038566),(1016,8449559145896603213897),(1017,959369535303106707),(1018,172883715272957970601425180759861584084996),(1019,16577421466),(1020,12282151014),(1021,4095668131704727093292),(1022,66498742340560106271514708),(1025,77076990962255236231798880),(1027,584378427566128469632441680012),(1029,1787996129591074853),(1030,1031445275444158665),(1031,9408681751339114668176),(1032,1841990940970098692),(1033,1153051260469248096),(1034,1148555356886458470),(1035,783714856117338208),(1036,95668317397088),(1037,9224403478281526370406),(1038,3320756231580894380050),(1039,8560262138234951237728),(1040,140754603040870),(1042,1153052362329890992),(1044,100615918256230),(1046,9445732885817342435424),(1048,1153052362329661542),(1050,3320756231580692938770),(1051,490949539156009030),(1052,9445804952206936744094),(1053,1108016365586137190),(1055,125907370434662),(1056,8449599696438547857609),(1057,137451504328874),(1058,12282380390),(1059,1108016365787439206),(1060,77379443800615123703898208),(1061,9445732883618118344800),(1062,1153061708178497638),(1063,986407079945846880),(1064,100617260548198),(1065,884795),(1066,8560230599291517042833),(1067,1941626),(1068,1108014716520284262),(1069,9445881521099733459040),(1070,483364),(1071,9224214310602019152016),(1072,53330676531229),(1073,64684910749630317694517270),(1074,8707655931444088512657),(1075,75566571431390861570900125),(1076,120411020501088),(1077,53330676531225),(1078,483348),(1079,9445732870418139185210),(1080,127554490146961),(1081,53332018495508),(1082,53330676506655),(1083,140202900643942),(1084,127555161325607),(1085,140750441783456),(1086,7674638256168252833925),(1087,6778404909),(1088,7084391995851949506624),(1089,1351730),(1090,53332622442525),(1091,128106527227976),(1092,1941725),(1093,633902075611568393511297671332),(1094,77380034168492423705805005),(1095,26642587673),(1096,110512731095193),(1097,120960776315027),(1098,9076798002144061595846),(1099,129205167120557),(1100,9445777926758532939921),(1101,9076798002144061595798),(1102,1148534464755277849),(1103,53328260309014),(1104,129757741858980),(1105,8744738593318530015318),(1106,436900846606229533),(1107,9076770979996407218326),(1108,463924643527991334),(1109,783714856452989024),(1110,1062975420906512517),(1111,67076988084297),(1112,3689614551311462842372),(1113,1153052362061512897),(1114,959364587500781715),(1115,3689546994568474542084),(1116,38083487868848175239561232),(1117,56631627382820),(1118,140200283398310),(1119,140200283398314),(1120,7859218299540953260168),(1121,463918595274227734),(1122,11878793260),(1123,55531847245848),(1124,628942455480663468583181426726),(1125,554003234286264358),(1126,12953460894),(1127,124809067012292),(1128,120960977666261),(1129,8560316167684839506052),(1130,70125667436400930001584260),(1132,12282257558),(1133,12282282134),(1134,12282355862),(1135,47833453600787),(1136,106114751766686),(1137,1153061709118554295),(1138,1044909887119163429),(1139,135252212474006),(1140,8560081979953923776648),(1141,8560320698775009566884),(1142,14698373267),(1144,6510256148),(1145,753723),(1146,122605680648274),(1147,8523653165),(1148,1148520721598988442),(1150,71334482607099954548801669),(1151,140200014921878),(1152,1044961019913592968),(1153,696349),(1154,34636696854548),(1155,15369347208),(1156,7248552027),(1157,127555161317512),(1158,124809335472341),(1159,120409074065540),(1160,959377233159626885),(1161,120960776331477),(1162,1450142),(1163,8154420255612885737608),(1167,9224389968582357172326),(1168,130306423800013),(1169,7859155249146438557843),(1171,1062975421309165769),(1172,1126002723462176941),(1173,1044931881579372553),(1174,108314177724548),(1175,753715),(1178,571991241496346666),(1180,5704810521),(1181,468414498119122961),(1182,51682885672982),(1183,106114550341789),(1184,1040492),(1185,9408947493956786544818),(1188,59380540940324),(1189,968374537145401488),(1190,6913040429),(1191,8560248627436069265541),(1192,129208187396292),(1194,842269349196890252),(1195,74357018553099709329178777),(1196,106114550341785),(1197,1044961022799683717),(1199,8449599696438547857613),(1201,1044961022799298693),(1203,74357387487973486938742937),(1204,110513200857246),(1205,1044961020786090148),(1208,6899884017770002833554),(1209,884835),(1210,59380608049188),(1211,110512596877470),(1214,486445941139406884),(1215,70126147132839679772483746),(1217,128655344099495),(1218,8707786537483153735837),(1219,752158319288533062),(1220,16510279843),(1223,7859155249146639884435),(1224,5704736797),(1226,55531042054169),(1229,108312969625746),(1230,3984965149814424313933),(1231,7969961829224420925593),(1232,1112518865903722669),(1233,35738288889881),(1234,95668317429913),(1235,50583374045204),(1236,53330676416541),(1237,25389102585522427514757138),(1238,968391031363395737),(1241,60480052568134),(1242,981896881503576211),(1243,463926292795432998),(1245,67077457846357),(1246,1053962173867958469),(1247,5704810515),(1249,138000991666342),(1250,46731391868936),(1251,117658147291287),(1252,3959660569),(1254,8188076061),(1255,6510043165),(1257,55531041865733),(1258,17181450413),(1259,125908377215149),(1264,990887036314656913),(1265,8523595838),(1266,9261256429632709042333),(1267,986405428933140620),(1268,121510263521344),(1269,842269898952695948),(1270,1144045712361414830),(1271,753684),(1273,9076798002144061104275),(1275,17181450400),(1276,824256599484973158),(1277,1040476),(1280,47834460635158),(1281,1810468),(1282,67626139820100),(1284,125356809224284),(1286,824254399589310608),(1287,6752292043634789974149),(1288,129208187396260),(1289,15772459172),(1290,5704663069),(1292,8523710556),(1294,9224241334399142199453),(1295,135252212596911),(1296,140754603131115),(1297,1581216),(1299,59379802611780),(1301,1148555360443678815),(1302,1076417492459208742),(1305,1153061708312830135),(1306,968391030155190375),(1307,792728653180010605),(1308,7248552021),(1311,8449626716386238865554),(1312,95118897062021),(1313,130855172620390),(1314,5704736793),(1315,29319956398876568391630864),(1317,1148548761762881719),(1318,140200685994144),(1320,9445777926760882086064),(1321,495453140528439334),(1322,26642636804),(1324,9076856556085908562098),(1325,8191345281055680061594),(1326,125909316288644),(1328,12953428128),(1329,1044961021926809733),(1330,102816619536547),(1332,125905893884040),(1333,783712657094131845),(1334,138003475005653),(1337,1053962173263740972),(1338,32946327961800136819097604),(1339,1053962173263904832),(1340,824215362966577225),(1341,463926291855884326),(1342,7181475932),(1343,128657491853494),(1345,1153047412648313005),(1347,1648386740300103743),(1348,9408839397670125191322),(1349,15302230123),(1350,69825297129531),(1352,69827175915551),(1353,3172993119559591542788),(1354,9408803348528047005798),(1355,140200014921894),(1356,8707894648066151055524),(1357,35738087579673),(1359,32946327961800137959948292),(1362,463922444504834121),(1363,67074370527258),(1365,118757994471569),(1366,53330676416537),(1367,59380406493220),(1371,328780366661976081),(1373,549484237871685667),(1374,1157550457016320096),(1382,3837386685926659637270),(1384,69825834000446),(1386,8188076117),(1387,8523522077),(1389,3984965149814021595204),(1390,1153061709118529719),(1392,1130529414847176891),(1395,1058448727910678691),(1396,1071986469256953937),(1402,38387305919409498479984711),(1403,140200283398294),(1404,137451504115859),(1406,8707854107422362206348),(1409,959382182841319577),(1410,120960776315059),(1414,959382182840967301),(1415,69826371108955),(1416,4058752127208035762198),(1421,486445941139406916),(1422,9076770979996407218271),(1423,1062975420436652196),(1426,53332153114644),(1433,26642513945),(1434,84122706968609),(1435,7121235915811802808407),(1438,745501),(1439,794715),(1440,135804183290052),(1442,207187025617633284),(1443,1107986125325230224),(1444,876589),(1446,3355762723),(1448,1153052360450842800),(1449,8117549279966917795987),(1452,75566940577960761782386870),(1453,9076798001594171465926),(1457,11216075287318893994000),(1459,108308875485220),(1460,57181383196708),(1461,237587),(1462,1053962173263970376),(1466,468430992672432175),(1467,14610258206123582955552),(1468,8523620437),(1469,118757927362696),(1470,6510256157),(1472,549493036850831410),(1473,827437),(1475,6509797401),(1477,6980149293),(1478,876645),(1479,17114341552),(1480,59379802611732),(1481,882795696650027141),(1482,8523620381),(1483,116558433329173),(1484,109413689352324),(1488,968374537145335961),(1489,9224335909991316914327),(1490,204819),(1491,114905475432540),(1492,12282150951),(1494,9445777915215808602288),(1496,125907571703941),(1497,572024229798092847),(1498,1031438677367636101),(1499,124809335447748),(1501,127554959843461),(1503,77076917049169904617586839),(1504,1107986125593714832),(1506,8523726942),(1509,3837359656632179630088),(1511,990894732896002188),(1512,8449581680390435315910),(1513,436899746289295377),(1517,1044931881580241029),(1518,135252481073327),(1520,8191322751510859112615),(1522,135252481073318),(1524,1112518865903722660),(1525,6510256153),(1526,842260552030036108),(1527,140200014921903),(1528,1144042962843959422),(1529,1148542163887808695),(1530,968374536876777616),(1533,1148555360443310255),(1534,745557),(1535,140204578537530),(1536,1031449123533430937),(1537,8707908163813036957892),(1538,1062977070777917636),(1539,8191345281055680061597),(1540,83015275585544),(1542,6778789965),(1543,1126020315916681373),(1544,120409074057373),(1547,14832640085),(1548,218259836313618),(1549,69827176415279),(1550,1062946280693801093),(1554,6778363924),(1555,486444290798067732),(1556,163859),(1558,2416156697),(1559,990909028023509125),(1561,53199119402182096639008866),(1562,1026937273474383893),(1565,1941631),(1566,696339),(1567,8191327264458348740791),(1568,972894631258988677),(1569,120960574849107),(1570,486444290798067748),(1577,1053968221517553861),(1578,138003005079611),(1579,14610312257018176045100),(1581,9408663733091710558361),(1584,9408825884121054503059),(1587,3837341646082565283910),(1589,1148518522240049296),(1591,116556756066369),(1593,118757524684933),(1594,79792941346134117385961476),(1596,619044377030187124733630783666),(1598,1053967671761666148),(1599,423386199232077855),(1601,1053962173263577112),(1604,8707894651364685750405),(1605,140200283185299),(1607,77078245480485829310210199),(1609,1031443076219551877),(1610,941309501624598596),(1611,8781713156152967176329),(1612,968391030155247769),(1614,87971199107081),(1619,125357748199527),(1621,8154420250116200046739),(1622,6752080344761731047497),(1624,61662116706883505384259608),(1626,7379400247656378327068),(1627,9261296970277639069883),(1628,125356808290333),(1630,972878135094829192),(1632,1107986125593714835),(1636,100615918370960),(1637,824245053740466309),(1638,887268507200036900),(1643,1031445275444158597),(1645,3837386685926861209608),(1646,4361243006675767665451540748443677),(1647,8449581680389965529224),(1649,64684910884738306515877910),(1650,1026937273742819425),(1653,51683154124870),(1654,51133398310982),(1658,9076816018191502762162),(1668,896319142197739652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0a109c20f1715 0x29ac57b877b1322 0x28d407787ff0433 0x18dc56a867c8633) (w 0x24f4263867b0cee 0x804317821901b6 0x292c32589828433 0x7fa1c7c62f0cf6)) (q (w 0x131c221840d0816 0x76c2d7825d071e 0xcb45b4854b0b42 0x3ac041805b005e) (w 0x1e5400d852b01b6 0x11a21c7c8010ba2 0x2bdc08b87c3118e 0x3ec10c87ff071e))) (q (q (w 0x7dc29585650ba2 0x80410783191002 0x84c3ca82a10436 0x168c4364213808e) (w 0x86615982ff10ba 0x19044a480b1153d 0xc660ef8c2510fe 0xf542d78c1d0ef5)) (q (w 0xc643ca82a11282 0x84c4048007083a 0x164c10780fb0036 0xcc3eb8049110e) (w 0x86440442138046 0xa845328c5b0f86 0xcc3eb894d0f2a 0x316c1568c6a8433)))) (q (q (q (w 0x86438243198576 0x12444380230426 0x12615d8c6a8047 0x1dea090c2910241) (w 0x85a109c0d50cda 0x39c15e841d18de 0x1a1210cc0330fae 0x5a416c8cc90c5e)) (q (w 0x8643ff88b50222 0x5a601180e7057a 0x95440288870261 0x8c0b480e7041e) (w 0x1f0a0b4c0330fae 0x84e1d6821310da 0x150c4438131120d 0x1ffc1098809000e))) (q (q (w 0x4c601987d701f6 0x4be097824d0105 0x84e32282ff154d 0x1f0c4c78685025d) (w 0xcc3eb86610426 0xaf407388b5023a 0x39c15e8131042e 0x8e01181690f2a)) (q (w 0x4c607382bd11fd 0x39c09886850221 0x1a541764169809a 0x21b442e802103ae) (w 0x186416c42178156 0x1f4c097c12f017a 0x5a463580e7042e 0xaf40974217857a))))) (q (q (q (q (w 0x26dc2998686825f 0x20cc5d482199152 0x354068882b146a 0x3c212ac0e70156) (w 0xaf45d084190402 0x1a1c21286ac8523 0x20cc1c7c2190386 0x954010878b0522)) (q (w 0x4bc3e9886d10ba 0x39c0b48c6b042e 0x83c07d80ab057a 0x841c741698046) (w 0xd7c436885d11be 0xddc1f5887c842f 0xcb44d28083049e 0x184017812117da))) (q (q (w 0x299438b804703da 0x3ec3d282170fa6 0x20f210bc35f0f16 0x1844234887f00e6) (w 0x36c50084451056 0x111a12ac1110236 0x93414480db148e 0x6a418a831304ca)) (q (w 0x20aa148c177134a 0x36c0878a01086a 0x7f45f2861911b2 0x11c1bd8717065a) (w 0x1f4c14882550072 0xa4613a8b4484ab 0x2a94500816501c1 0x75c34586ad0d62)))) (q (q (q (w 0x21b442e88df0042 0x3ec1af821704aa 0x332c38b42178f16 0x20cc077863511ce) (w 0xb6210bc78b042e 0x20ac06a82c90562 0x95651a80ef0c6a 0x23245be80731055)) (q (w 0x236c66481f70342 0x18445a640738d0a 0x2b3422281a1968a 0xc4c135807301b6) (w 0x2dac1af8177062a 0x111413a81a080e7 0x4420d0cacd1622 0x11c03981a101b6))) (q (q (w 0x1ce5b5835f0036 0x68430880d10591 0x1c5c46c80db088a 0x20cc1af8b6b00e6) (w 0x682039c21704aa 0x184420682c901a2 0x1e7a088c35f088a 0x11c10d811b0402)) (q (w 0x68648a83190e62 0x11c02680490e61 0x68623481a08093 0x27340d9850b0235) (w 0x18bc2e8867b1466 0x2a5c0fb85650c9e 0x183c1598c6b0f96 0x85e02482b10c16)))))) (q (q (q (q (q (w 0x1242348b7b0341 0x19ec26388848343 0x86c0fb85650ba2 0x273414286370c0e) (w 0x7540d089a9031a 0xb2406a8823058e 0x5a4024862f041e 0x5a410782170cc2)) (q (w 0x118c40141a18cc2 0x2df44e787c8842f 0x28d40778af7042e 0x20aa0d0c36b0342) (w 0x208a10bcb7d19ba 0x31cc398425598de 0x7a41e6438f91b2 0x8e430b861903a6))) (q (q (w 0x8e60fe82bb17ba 0x1f6c109813b10d9 0x8e402680828277 0xb4a109c1770236) (w 0xc0c350882f0b26 0xc4c1428289050e 0x29943ce8213062a 0x84e09d87cb04aa)) (q (w 0x2f7410d899b1681 0xc5404182850402 0x11c08d81770d0a 0xe3c07582130e62) (w 0x20cc09d87cb04aa 0x45c04e812e8427 0x95410980e7131e 0x276419813b0f96)))) (q (q (q (w 0x4be57b8b951065 0x248c53588d90e61 0x4bc3c14213849a 0x13440b412f8426) (w 0x4bc2348117022a 0x2743ef412f849a 0x2e54234409d8066 0x1f7c4198255013a)) (q (w 0x245c017409d8066 0x1cc403081ed0116 0x43c5c5879d0016 0x1f2c0978923021a) (w 0x11a440083e50b06 0x3ec2a1800708d6 0x1e0c01987df1066 0x279c451410f813a))) (q (q (w 0x31040f68c1d04b2 0x3ac398824f00c2 0x84e09789230016 0xf9433582710d45) (w 0x8e615982ff0c8a 0x1f2c1098b8b0f39 0x3ec2a180070472 0x1e0c01987df1066)) (q (w 0x2002109c10f013a 0x84c2c1857d07b2 0x164c531410f821e 0x20c2c9809e8427) (w 0x7f40f4853b02a2 0x4bc07582130e62 0x95411c87cb1246 0x2743c1810f105e))))) (q (q (q (q (w 0xcc3ef80fb1066 0x2ec40538bb4813b 0x11c1568a68813f 0xb4453540a783e2) (w 0x189419a896304f6 0x1f7c0d087830b26 0x31ac1b4883f0066 0x1cc2053c0a7013a)) (q (w 0x1984053810f82d2 0x26241b4883f013a 0x1cc2053c09d0c5e 0xd2c496812f9982) (w 0x18bc02985951202 0x5d43984213813a 0x1a5c6358625057a 0x584480836d0426))) (q (q (w 0x27405380530b2a 0x88413d8a0e814f 0x2df40ea8783044a 0x1a5c411846d058e) (w 0x1cc41b68b0d0726 0x189c15e82bb10ee 0x14c04e86250562 0x9561b682048427)) (q (w 0x84c6358a970d2e 0xac443f4213813a 0x9ee053882f04e3 0x9ec3ce82a105b9) (w 0x9ee15e82bb0e62 0x27463580771529 0xb1c2bf83ba8697 0x1f7c07d81a1184a)))) (q (q (q (w 0x20bc400809d0066 0x8940ea838f814e 0x13403b801b122a 0x134156890a875f) (w 0x4ba1ddc09d18d6 0xeec1d7809d0c5e 0xd2c04e8c6b0f3a 0x445dd810e825f)) (q (w 0x1dc026834b025e 0x1984109827b18d6 0x164507410f813a 0x6843988783005e) (w 0x7f410a821102d2 0x198401987df0402 0x77c1c7402f813a 0x16342cb801b00b3))) (q (q (w 0x4be08780a7105e 0x84e04e82bb152d 0x4dc109812f0e61 0x43c2c68597005e) (w 0xc62017c09d0c5e 0x114507412f83ce 0x1cc43c1812100c2 0x1f7c0b481a10092)) (q (w 0x4bc04e86610066 0x4dc3984213813a 0x4bc109821103da 0x16342cb802f0f3a) (w 0xbe04e862f021e 0x83c2958a370a95 0x20bc15085ed1122 0xbc015832d014e))))))) (q (q (q (q (q (q (w 0xc943ce809d0092 0x201a087c02f1336 0x4be1d583cf00be 0x241ab88c106b5) (w 0x84c197812e8427 0x31ac3e5804d053e 0x43c15e83ad026e 0x29c04e862f0f3a)) (q (w 0x4c404e410f805e 0x4bc4cd8968825f 0x2746358077005e 0x29c02c882e8263) (w 0x6c102810f0262 0x9c4017812f064a 0x16608780a7105e 0x17c42fb86210ce5))) (q (q (w 0x88410d862f05ae 0x16409b80491336 0x2624017809d0c5e 0x118a017c09d0c5e) (w 0x117c3ee80d511e2 0x29ac3bb8047022e 0x3bc46e803301de 0x12412187368093)) (q (w 0x18d407788e70066 0x140c3ba4049805e 0x140c3e04059914a 0x85a02cc05914d6) (w 0x1cd453587810342 0xdac5f084c700b2 0x1ec431a824311ce 0x28d446d82010e42)))) (q (q (q (w 0x12401780ef0ff2 0x5040ba8ce480b3 0x14c2418465134a 0x236c10087210c4a) (w 0xbc07787f9146a 0x6843c0405980b2 0x239c39a882b14d6 0x1c10086350486)) (q (w 0xd744cf846501f6 0x12451a85430ace 0x15f429588db03ee 0x189c02c80ef0ff2) (w 0x13ea04ec02f0e42 0x332424d804d166a 0x26fc0ed84ed0d2a 0x18d41218073066e))) (q (q (w 0x2f8426380fb000e 0x27419985a10afe 0xd744cf84650046 0x159439086270ace) (w 0x7dc0248a350a86 0x1fe42be852b11b6 0x12602c802f01de 0x45427281b31991)) (q (w 0x189c024846308a6 0xbc31a80ef0e42 0x14c236881e805f 0x1661ef87108093) (w 0x1ce31386191781 0x333204ec6cf07b9 0xcb464a40a783aa 0x236c0078a0c81df))))) (q (q (q (q (w 0xbc21d8c6b0c4a 0x2242007c2050bea 0xff4013410f8542 0x1262cb8048804f) (w 0x25dc041802711a5 0x16b2013c597122a 0x116c489412f8a7a 0x5060b7848a8263)) (q (w 0x7d410d896900a9 0x6dc0b580090026 0x4e46d832101ee 0x2f9407bc3e30fed) (w 0x16dc14741a18572 0x116c45341b38b62 0x68c19041b781e6 0x2efc57b41f58d06))) (q (q (w 0x85601987548427 0x85e2228609060d 0x1cfa138cc170f35 0x14ec1e8427b8cfa) (w 0xc662c58574853f 0x14cc3fd85810ac9 0x1e84343876d0386 0x16bc0ea88af0922)) (q (w 0x1a2197c65b0cb2 0x1c1c04b8415023a 0x1a1c45681c1038a 0x33419781130f42) (w 0x1dc432d848d017e 0x217415982c90192 0x1e3c31f86590b5e 0x124454583dc80d3)))) (q (q (q (w 0xb2432d87630942 0x196a197c2c703b6 0x119c37987a100ae 0x15e3ca878f0c7e) (w 0x12340cf832f0f41 0x15c16381d50cb6 0xacc31f80690f2a 0x22dc10c40578f1e)) (q (w 0x17b2197c8df00d3 0xd2e2be800f055a 0x2dec42e81d512d1 0xd5e3c7805308d6) (w 0x22bc08985890cb1 0x1e521adc78f0c7e 0xcba1abc35b06ae 0xb241af82c70042))) (q (q (w 0x1aec3ca8369107e 0xbc21d83570f42 0x1e3c15980570eaa 0x30f406b806880af) (w 0xda441f82c710da 0x10ec3c782b30f2a 0x15c3cd806d005e 0x27c50740698f42)) (q (w 0x19b411087070402 0x2df442e877103aa 0x24041b6896708da 0x1a4029859502c2) (w 0x1e94317878f0f42 0xbc21d879118de 0x1a602b879b00da 0x191c1ee833904c1)))))) (q (q (q (q (q (w 0x14ac34a86130c92 0x7540ed858f187a 0x274c029834b058e 0x1b401782b3080a) (w 0x160c21286f482c3 0x1a40b0879506d2 0x1b43d2802f0876 0x1e3c02b879b18de)) (q (w 0x1a609380578f22 0xd7c09188df0521 0x76c034852b136e 0xbc16482c70042) (w 0x26dc148812280d3 0xadc19b812702c3 0x15c034860f056a 0x9a034c02f0b06))) (q (q (w 0xae46358bef00ee 0x1e54029854300ae 0xbc21d836d00d2 0x1c1c2cb894e804f) (w 0xbc21d836d03fa 0x2d9a130c0531182 0x886110839303aa 0xad415b802514e9)) (q (w 0xa461638b6912ea 0x11ac13085970441 0xdb401387a5000e 0x10ec07d87910afa) (w 0x1e540298543005e 0x9e02b812700d2 0x20c38381e902a1 0x21c446d80eb01ce)))) (q (q (q (w 0x15c5f2861712c6 0x1e842c980270f42 0x164c3d04069804e 0x256c3834151804e) (w 0x31bc3cd4221931e 0x22a4294822104c3 0x49c0178cad1032 0x7dc02b80270f42)) (q (w 0x544034820103fa 0x1aec13042218f22 0x1e843c882210f2a 0xab419a4221804e) (w 0x1e941d68c6b0e0e 0x1a40fe81510442 0x15c15c80270f42 0x1c1c0f88bda804f))) (q (q (w 0x5bc05d894b122a 0x2bdc0e682f90426 0x193c15c8a9717de 0x1e943178a590b26) (w 0x1b43cd80570572 0x104c3e64069804e 0x1a429d81e917e6 0x1b43cd80570b26)) (q (w 0x2d32034c7a5004e 0x5465d28b45056a 0x18d46038c79086d 0x199c3ce84c70822) (w 0xae424887fb091e 0x1dc431c879b0a86 0x25044fd848d0ada 0x15c013875500da))))) (q (q (q (q (w 0x11220b7c79100d2 0x1e5463c837908ee 0x150c2198467086e 0x2ccc1bc8c5683fb) (w 0x2fa449381d50f2a 0x150c40d81fd0c2e 0x25041e285af0b26 0x12340b781310f3a)) (q (w 0x1e6c034875513f6 0x15c15c802700da 0x301452c8c5282df 0x7f62c986190826) (w 0x5bc30e8ae10aad 0xae44a085af03fa 0x1b403485930f36 0x7e2034c057004e))) (q (q (w 0x5be2b1856704ea 0x9cc134421386c2 0x9b4188422183f2 0xfe42ff426184ee) (w 0x250437f82850b5e 0x98435385d9062a 0x1b2411085650ba2 0xa440f181db0d16)) (q (w 0x2e341b7857d0a56 0x8865d28c190e4a 0xa340468c0905bd 0xae43c886a7062a) (w 0x1b5c013875500ae 0x9b633e86b284d3 0x21ac56883f90f4a 0x9ea17cc28504d6)))) (q (q (q (w 0xc043d2827b8c9e 0x9a417c8311155a 0x306411085f5040a 0x15c3c88597174a) (w 0x1e84013806d0eaa 0xad4037422180d2 0xc5401d808d0c26 0x1a9c243852b07d2)) (q (w 0x199c60d89e30bae 0x16dc257847908f6 0x18e44a089fb0dfe 0x1b5c5c6858307aa) (w 0x2e9460c87250e16 0xbe613085d880df 0xcbe0fb8a530409 0x15945ba82730621))) (q (q (w 0x323c1b443398a56 0x9a419c86f50bbe 0x160c17c832f0f8e 0x2e9460c8725171a) (w 0x1bc3d2864f0c5e 0x1a43d082210f2a 0x1e44013875500da 0x744369402780ae)) (q (w 0x19d415c853517e6 0x293202bc62f0cfe 0x1e3c4e78771127e 0x12245fd841300ae) (w 0x19d426f84eb119a 0x18bc013867f0c9a 0x11ec14740578f36 0x184c059885d11e6)))))))) (q (q (q (q (q (q (q (w 0xacc16486590b62 0x48c3ca40698c7e 0x1e3a036c6f70f3a 0x14ac29a806980d2) (w 0x1be1dc867f0e7e 0x10f40d184b700d9 0x852036c67f0e7e 0x1dc4036c06d170e)) (q (w 0x2fec47185d100de 0x9c295867f0c5e 0x1bc327806880df 0x2b72034c52b0772) (w 0x21da037c67f0c96 0x9c03488150c3a 0x193c62a878e80d3 0x7542468a9883a3))) (q (q (w 0x1b2110c85d11e6 0x17443178bfb0a52 0x14d43b8867f11c6 0xfa43ce406d804e) (w 0x2fcc3ca84030822 0x1cfc2e3806d124e 0x9c33f8675098e 0x8843c7406d8c5e)) (q (w 0x314c2e381d100da 0x1bc53980690f42 0x15e3cd8057004e 0x1a602b89410f49) (w 0x20dc22484d319d5 0xdfa036c35f06f2 0x1e5a037c3c3077e 0xf1424881911522)))) (q (q (q (w 0x17fc1f584f909fe 0x13342e8859b0baa 0x6462d78639091e 0x1e820e8c6831025) (w 0x21745d8804b11ca 0xd44c4878f0e0e 0x6443ce86350486 0x165c0e88b870ee2)) (q (w 0x115401987550b5e 0x646013830d118a 0x22bc24687790f41 0x1dc401a878f11e6) (w 0x9c0198755170e 0x18d4121898904a6 0x7dc0094243804e 0x32b453d85430d06))) (q (q (w 0x90c3ce835f00da 0x11540c887950b02 0x1a42d78033118a 0x9c3cd830d0c72) (w 0x85202bc0570f4a 0x9c02b82c9019e 0x9e449f40698566 0x942036c31b063a)) (q (w 0xae418b893f04fa 0x1b450e81919086 0x1a43c782b91086 0x240c3b84069804e) (w 0x21b43c7406d80ae 0x1a6034806c842b 0x68c3aa889f0ee1 0x36c1008959127e))))) (q (q (q (q (w 0x16ac0e6406d804e 0x107413885f88487 0x9c16c806d00ae 0x1a4310861505ae) (w 0x25c406a8214804f 0xb6412180270ee2 0x1a4310861505ae 0x33c10a402780ae)) (q (w 0x39c05d875505ea 0x185416b82d90486 0x15c01382bd00d2 0x11b4027811a804f) (w 0x9e013878c809f 0x15e31d863d0709 0x18a2034c41f0c25 0x882036c53b057e))) (q (q (w 0x196a05dc63f10ae 0xf7210ac61308f6 0x88653e86570b6e 0x1a121c63f115d) (w 0x119c3e24251800a 0x15145c0838484a7 0x16dc16389fb1016 0x9a631c89410b62)) (q (w 0x13ba138c8c51049 0x9e6244817182e2 0xafe32882bf0609 0x10dc21c841108e5) (w 0x64415c8a1c860b 0xa7e0f4829e8323 0x22aa054c3f90151 0x774163432f833a)))) (q (q (q (w 0x1be432c83510c16 0x160c19980d28697 0x7e2069c5bb0b66 0x9dc1ba41f984e6) (w 0x11140b283e886af 0x2d14366840d00ea 0xd7c2b1827502de 0x6040ca839c86b7)) (q (w 0x1c9424385d88303 0xe3e2658b0e86eb 0xe4e3b2845b0ecd 0x11321d7c45b1129) (w 0xfa4223840b01be 0x24c08343b986be 0x32e2049c03d06fa 0x9f42b843bb9392))) (q (q (w 0x13f211fc5a9047e 0xa9401343c3894a 0x304253852c854b 0xf464b580268183) (w 0xf6660d82f70739 0xc261ee86e50611 0x621f1c4a10d85 0x19f428e43fd9032)) (q (w 0xf9c1ee440d87f2 0x1a4c1ed8b3d0db6 0xf9e18882891692 0x9a20cc4cf18fd) (w 0x1441141ef83de 0x54193441f8ece 0x15ca21ec017001a 0x1e242ed861f06d2)))))) (q (q (q (q (q (w 0x120e2c989a088c7 0x9a1fec3f907f9 0x172401344899132 0x13ae23c84408937) (w 0x17fa09dc13b0471 0x210211cc2ad07fe 0x1adc36d44ed88ce 0x33b418180b901c2)) (q (w 0xd7c4f183e9088e 0xe4c1b4883f0ec2 0x13b43af843308b6 0x1234044841d03fa) (w 0x23dc3b586390cb6 0x1d6415c89410b5e 0x1d7a276c7570276 0x13f64eb87850aa2))) (q (q (w 0xdac3b383931639 0x120c3c284fd0cce 0x1dac22487fb13ae 0x16bc0138639083a) (w 0x2242c48941078a 0x18e432d84991282 0xc04568439389da 0x19aa180c6391766)) (q (w 0x146447e44fd8d46 0x1943a381551882 0xae40058c1116a6 0xbfc3ab87591962) (w 0xc041c9875309fa 0x196c4a0848d0b5e 0x13b401386390112 0x1cbc34883148727)))) (q (q (q (w 0xe0618086390702 0x13dc355859b1789 0x12841888315032a 0xc3c27b866a832b) (w 0x23f4052885e89db 0x1941d389e502aa 0xae46088cb116a6 0xbfc3ab87590016)) (q (w 0x9c0ca84ed0626 0x1d4c24685af0702 0x273459f865b1282 0x22631c83930112) (w 0x26ca1c9c5c71119 0x11841b644ed86be 0x16c0f94397872e 0xbcc09987eb0106))) (q (q (w 0x99c34c41338c9e 0x99e26e852083e7 0x19ea27ec0890eb5 0x1f5a0b8c94302e2) (w 0x11d60a4877708ea 0x112e01384b90895 0x9a27fc02f0f51 0x8bc013425984b2)) (q (w 0x142e3ec8026845f 0xbb40eb81dd1021 0x23a28cc2c710da 0x21cc24e89c5003e) (w 0xacc28c401f819e 0x92423e8440811f 0x214c32d85b50b7a 0x185401a45198c7e))))) (q (q (q (q (w 0xad441a40358322 0x16f41a880568323 0xa8615080268a6b 0x9a0f3c1e7004d) (w 0x172c01341ed83da 0x15ce2e180268a7b 0x9a131c263004d 0x17c013425b84b6)) (q (w 0x18e031802680bf 0x9a032c065004d 0x974013425f84be 0x906122824084bb) (w 0x9a119c233004d 0x9142e7406180c2 0x8d611a80268aeb 0x9a11bc237004d))) (q (q (w 0x8b40134295852a 0x95e12b8026845b 0x9a118c231004d 0x174013405b80b6) (w 0x15fe42f802680bb 0x9a2c4c907004d 0x261401345a19252 0x16ae4f080268b47)) (q (w 0x9a2d9c897004d 0x9142d4424f849e 0x16ee4f580268b53 0x9a177c2ef004d) (w 0x299401345c390ca 0x172e38180268b93 0x9a2e7c8e1004d 0x26d401345d994c2)))) (q (q (q (w 0x17be3a480268bdb 0x9a151c2a3004d 0x9140e645f190f6 0x17de4ea8026839b) (w 0x9a2fcca41004d 0x30cc01346418e4e 0x7ae0f580268c8f 0x9a014c029004d)) (q (w 0x1ec013400b8016 0x19263f2802680f7 0x9a153c2a7004d 0x219c01345cd8b9a) (w 0x19b660e80268cd7 0x9a342c9d7004d 0x171401345258a4a 0x1a4665580268b8b))) (q (q (w 0x9a349c955004d 0x9143a54045808a 0x1a8e54180268d43 0x2822008c011004d) (w 0x91428f46b3848a 0x22e04580268a3f 0x9a35bc831004d 0x1fa401346c38fde)) (q (w 0x1b3639d80268d8f 0x9a369c785004d 0xe1c01340318062 0x1bb6122889c870f) (w 0x9a379c80f004d 0x1d4401346f9909a 0x1c0e5a980268dff 0x9a382c911004d))))))) (q (q (q (q (q (q (w 0x20e401347079912 0x1c9e3fe80268e23 0x4a050c0a1004d 0x43c0134013848a) (w 0x4860908026821f 0x9a11fc245047d 0x120c013424585ba 0x9e099802685bb)) (q (w 0x4ce1e783d30861 0x1d1a1e7cc110e05 0x5400683b38766 0x1ecc002875687a7) (w 0x8d42d644318f52 0x4942e542358a82 0x170c645866d05e2 0x5c1e9448385e6))) (q (q (w 0xce40a8856487a7 0xf5439286ad05f2 0xad40588a550df6 0xb3c16385b7004a) (w 0x14ac4a689491176 0x1592058c57d171a 0xf56543833983f2 0xc4c5ba809116c5)) (q (w 0x1b241ea85418622 0x295434586d70e4a 0x78c295857d056e 0x14ac2a045c383b6) (w 0x18e441945418afa 0x2ce05986a48b97 0x1ffa352c59f012d 0x1002356c75f000a)))) (q (q (q (w 0x173424d86a30062 0x155a018c2a103de 0xbc3da45579336 0xb362dc82cc8df7) (w 0x31e2381c49b1805 0x2b8416087f3026a 0x1cbe4f685fe826b 0x15a398c12b0299)) (q (w 0x30642f2c5e5181a 0x16cc60883d28e77 0x1cee5d2873a8e93 0x2fc41b685c70e65) (w 0x2f4412987b712a2 0x119c1fc8591068e 0x1d2e3d784388e67 0x17fc34182850845))) (q (q (w 0xfe43a585db0bf6 0x125c21c442388ce 0x15cc5f8474b8192 0x1d2c16781df0a7a) (w 0x1ccc41e84670846 0x101e2fa84068847 0x108e21189bd0f7a 0x7441ea85410fcd)) (q (w 0xa8439586d70d92 0x1d8c347868b0ae6 0x78c0ef8ba50212 0x26f445d859903b6) (w 0xe541c68039065a 0xfe41b6857d0a56 0x108c399883d08ce 0xe5412a821e8847))))) (q (q (q (q (w 0x7540ef80390542 0x9563de82cf0212 0x1e2c20d8c0f0fa5 0x9540648a6d160a) (w 0x1ccc41e846707f2 0x159a12ac4230962 0xa84377836110f2 0x76c0f181df0d16)) (q (w 0x14ac5d2829103aa 0x95421d84db0afa 0xdbc399883d0b2e 0xcb43a54255883a) (w 0x2341bf810906c3 0xc4c135828d012a 0x1b5c0ef8583062a 0xb3a1cacba50e9a))) (q (q (w 0x1f9a1b0cb6906c2 0xd841ca84238516 0xd8612a88090b06 0x2f3c4f383870649) (w 0x1e2c20d87d30016 0x183c38c854a870f 0x77c1c380c90592 0x124c2178b6903aa)) (q (w 0x20242c18543065a 0x241401e8698870f 0x1ea1cac26b0212 0xcbc1e9822f00ca) (w 0xb943668c11033a 0x12e42bb841b0fa6 0x3ec1ca80c90f16 0x160c18a83131716)))) (q (q (q (w 0x9541b083871012 0x1a0c0a585f680f7 0x954404807b0fce 0x6bc34185f080f7) (w 0x68c117825a86c3 0xb3c3e981d50be2 0xd843c580c910da 0x20f424d8683054a)) (q (w 0x18412f436180f6 0xcbc57c822f0766 0x12e400582e50cc6 0x1db40a88218870f) (w 0x2e9424d885d03aa 0x1f4a366c31304d6 0x4c441986cd070e 0xe54064878b0972))) (q (q (w 0xc5414283130076 0x3ec24d83610fce 0x1ec41e82551012 0x20cc461881a86c3) (w 0x7f425c81310cc6 0x54406482b90f16 0xe1e0b189050f7a 0x181c2e588a91035)) (q (w 0x196409886630826 0x171c2e087af07a6 0xe1c3de81510b5e 0x1f4c189803b0146) (w 0xc541138289050e 0x20f412a880901f6 0x29a212ac36100f6 0xb3c0ea81090072)))))) (q (q (q (q (q (w 0x164c14b81f486c3 0xaac1b043878556 0x9543f3807b107a 0x324374878a80f7) (w 0x1ee12a87e700f6 0x108a12ac3f514a1 0x1ec4158361800a 0xd4429a84e080f7)) (q (w 0x10fa1a5c34b1692 0x1002211cb4906a2 0x126c1a6888b10aa 0x1a1429281ef0d46) (w 0x20f406685930846 0x1cec37e84f3050a 0x20ac186831510d6 0x10fe03d8ba5003e))) (q (q (w 0x96c20085610bfd 0x19241a68a130546 0xaac29281ef0936 0xd443be42a38b26) (w 0x20241fd82a31692 0xa3c2d8883d0d0a 0x214c479885d0942 0x2cfc1a580a10fa6)) (q (w 0x2e9421f87e70d52 0x2e1c00f878b1056 0x754509407b80f6 0x1ebc3c580c9059e) (w 0x5260a4882b0972 0x140c284971055 0x52603d814906a3 0x1a0c03d817713ed)))) (q (q (q (w 0xdec07f81d8887f 0x20fc2c0835f0aa2 0x63c404883306d2 0xcb409880ff82fe) (w 0x7645db855a83b3 0xd8441587330292 0x7663de859300f6 0x116c21b832d01fd)) (q (w 0x7640f483290866 0x1ccc0a4859314c6 0x1e2c3de83611056 0x1f9a07fc07b030a) (w 0x1ccc3de80ff070e 0x3fe07d83611056 0x106c3e98b8305c9 0x1f9c0c283510f16))) (q (q (w 0x20f403d8177087e 0x21743e940ff81fe 0x2e0c2f280a10e9a 0x1e2c0c987e7174a) (w 0x28603d80ff030e 0xc720a4c6850545 0x23c3e987bd006a 0x5dc5f5882b0292)) (q (w 0x61c3c581930fce 0x28441e807b01fe 0xa3c26187f4806b 0x295426883df07b2) (w 0xbdc344407b870a 0x190c265838f04ee 0x1a1a03dc4d100f6 0x1e2a050c1c70a5a))))) (q (q (q (q (w 0xa940da8b79171e 0x36c46e877281ff 0x1d4c06781770206 0x68a0a4c50b01fe) (w 0x3fc3a98149003e 0x3fe1ac850b02ee 0x1032034c16d00d1 0x280465a84c708da)) (q (w 0x1c8406d8783127a 0x1e2c002875315ee 0x1ddc15c841d18de 0x1dcc24e848d01fe) (w 0x31c06b80688293 0x125425382b30592 0x19540a4877500d3 0x18ec02c414985c6))) (q (q (w 0x19645fe8165094e 0x32d45528a010cbe 0x107463781490ef6 0x206402780ff0eee) (w 0x18bc5ee802f18d6 0x214c3ba87730572 0x5246378a390f16 0x1ddc0028753083a)) (q (w 0x18bc42d404f81fe 0x526150881280b3 0x139c29e83f50e21 0x208433b864d0efe) (w 0x59633e85df0e7e 0x7e00f817705dd 0x105c1ac81650f15 0x107407f877718de)))) (q (q (q (w 0x1afc46a404f809e 0x3fe2c580530632 0x11e439485d70ccd 0x27ec18186ab00ea) (w 0x199a03ac6390602 0x1ad44fd863908f2 0x5ec3ba86c70702 0x1e2c027802f0ea6)) (q (w 0x1dcc36f85d10412 0x1ad20b2c58d0eee 0x13c247866709a6 0x5ec3a941878c72) (w 0x79c363858f0eea 0x59421d8369030e 0x1dcc34686df0ba2 0x1ddc2c682090f16))) (q (q (w 0x5ec09d41658a7e 0x61e24d876c8277 0x8720dac5f50ee5 0x754102858d0542) (w 0x1c1c19441d98ee6 0x123433185af0c52 0xac4305892f0cb2 0x13c3c08537058e)) (q (w 0x21743ba81b502ca 0x17941fa420983b2 0xd3c0318a5507ae 0x104c194877f0036) (w 0x24bc246804f0f02 0x18e30586590b5e 0xe2423386f509e5 0x160c3bd82a10706))))))))) (q (q (q (q (q (q (q (q (w 0x10cc21b832d16d2 0x123436185af00c6 0x182c49787730cb2 0x5940278781058e) (w 0x1e1c0ec885d0eea 0x10542ab40638412 0x198c31485850eda 0x1e1c24685af0a6e)) (q (w 0x1e045c1892f0cb2 0x21743ba81b5009e 0x6d6163860b0562 0x1f3417688ed0ee9) (w 0x1cb4055869503aa 0x13c3c0858512b6 0x7740ef87870a6e 0x18c0b281b503ae))) (q (q (w 0x16f41ab844c80c7 0x196c32f86070c7a 0x223c1f341659692 0x218a0dac2870ad2) (w 0x5743a98a350da2 0x1dcc0da817f02b2 0x13c0318781061e 0x18bc28f41598eee)) (q (w 0x1dd43b9878b0cfa 0x76617e830302bb 0xafc3a188d1002d 0x335c449872d0a76) (w 0x12343a9877508d2 0xf6c0b2888f05da 0xa1c14485930ad2 0x18c189831503b2)))) (q (q (q (w 0x59602787770f02 0x13c40ecc88f06c5 0x7a446887cc8413 0x335c449872d0a76) (w 0x9de2c9804f0f02 0x12c449785150efd 0x11a413b848d096e 0xa8e02787810ea6)) (q (w 0x1a9c24382fb02b9 0xc44151888f031e 0x5663bb816502b2 0xdb43bf84b70d71) (w 0x119c1fc8bd112a2 0x16043bd834704a6 0x1e0403181590af6 0x3342114159809e))) (q (q (w 0x64c18983150dfa 0x1b443a9815d974a 0x1e0403185810ef6 0x5960ac8777009e) (w 0x16a42f5853b124d 0x22fc179851f02e2 0x1dd415c862f0c9e 0xe0405d87730f16)) (q (w 0x13c3c083470d72 0x2c42151c1590eee 0x5c43e385d101b6 0x18bc45f82f3039a) (w 0x1e0c65a87730572 0xe043c5864f00c6 0x1dd438a81718eee 0x59402787810176))))) (q (q (q (q (w 0x91a15fc1590546 0x1dd449d82b307de 0x117c3c18171196a 0x594027878104ee) (w 0x1dec1c083a30ea6 0x18c0ac8b490546 0x5c615f832d0eee 0x72c4cd81690ee5)) (q (w 0x17742d68a1312a2 0x164c32585390b82 0x1e2c1d1875302e2 0x18c5a482a30702) (w 0x6020b8c1590eee 0xf7c188831506ae 0x181c16385bd0496 0x2cfc32d892f0cbe))) (q (q (w 0x12343bb80631692 0x5660ac816502e2 0x33b422083bd18cd 0x1e0c65a821682cb) (w 0x150c09a80db01e6 0x1dec2c0804f0f02 0x22a46308782826b 0x843c586870386)) (q (w 0x1dd4436885d0276 0xcac23b80ab026a 0xd4c29486230a76 0xdac16e855918a6) (w 0x164c50985250ef6 0x150c03186850936 0x7bc3bb804f0f02 0x1a6209ac77302b2)))) (q (q (q (w 0x32d4222415982fe 0x278c23c87fa82e3 0x6064a086390cd2 0xc040e5c6a70715) (w 0x1d3436b8541090e 0xb245c685c3056e 0x4d43c38777059e 0x1240b8421780c6)) (q (w 0x85c3a980e1005e 0x15040b7830306ba 0x1b5c27086b10d92 0x78c3a6868b0b86) (w 0x182c30882b5056e 0xb241678b8d0ee6 0x1e1c031852b0afa 0x1e0a070c777026a))) (q (q (w 0xcb41f4843908b6 0x184c16288bb0522 0x196c246847908f6 0x15f402787810c7a) (w 0x4d43c380630a56 0x76c1ea421781c2 0x1c8c05882478a82 0xf7c4fd86cf0dba)) (q (w 0x13c2db844107ba 0x2e34031852b0afa 0x85c09a87870eee 0x197c1e0844084ef) (w 0x13c10b82770a96 0x2e34031852b0afa 0x1e0a10bc1350f0e 0x10e41b7845f02e2)))))) (q (q (q (q (q (w 0xcb419d8609015a 0xcf42a586590e9a 0x15f402787810a9a 0x2e3407080630a56) (w 0xa42070c1350f0e 0x195445781719016 0x15f4027848d01c2 0x303459f85e500c6)) (q (w 0x4d43c3873b0ea6 0x24bc12382c681c3 0x1b7439180e113f6 0x303436583dd07be) (w 0x2e3410b85e5167e 0x18c295857d0eee 0x96a031c1350f0e 0xcc03140e18b5e))) (q (q (w 0x2e94115834a826b 0x2cfc09a8753042f 0x117421a41358ee6 0x126c58f422b868e) (w 0x7bc0278781026a 0x4d40f74247826a 0x1a9436284e084ef 0x18fc00180af03ca)) (q (w 0xf820f2c02110a6 0x8642b280b30b36 0x5b434386130386 0x2cfc01083c503ca) (w 0x217442988f30566 0x1dd431f804f10da 0x4d42a186d30b02 0x4d424d82470ef6)))) (q (q (q (w 0x26c33f872e809f 0x164c03384890ab2 0x8bc15282630a4a 0x13c152827704b6) (w 0x4d424d813500c6 0x1a0c1b88062809f 0x18a027c04f00c6 0x18b43d540678476)) (q (w 0x196440585e48137 0x9a2059c85d0c7e 0x19c3c581358566 0x1e1a0b6c04f0f0e) (w 0x17fa027c04f1706 0x29461d82630422 0x8040dd85e90132 0x16cc51181a102fa))) (q (q (w 0x1dcc14581270066 0x19c3c5816d0eea 0x13e031804f054a 0x15f41ff85df0c05) (w 0x15f42ef40638af6 0x2660d7804e80cf 0x1dba052c0c9009d 0x1ef4019816d806a)) (q (w 0x4540268a0c82fb 0x202208ac8190236 0x13c08981a90dc6 0x1eec4b341a187e6) (w 0xbc21d846d00a6 0x5a43f88778835f 0x20ac2d784690866 0x196c24680690cb2))))) (q (q (q (q (w 0x10ec4048369107e 0x68441e863f005e 0x285402740698f7a 0x1aec371882b0352) (w 0xacc0d0883d00d2 0x337c41e40698f7a 0x3541f9836d1056 0x6a45ee804f0bea)) (q (w 0x11b402986e3022a 0x1f4c3de802f0876 0x12e402740d580d2 0x36c21981110343) (w 0x4545ee824d0c32 0x446093802f08d2 0x83c088803f1055 0x202403487d3024e))) (q (q (w 0x1ef401987e701aa 0x5bc676809c807f 0x49c107835f0aa2 0xacc32c87d3078a) (w 0x27bc305860f056a 0x1ef401788090592 0x32f438b403f807e 0x6bc480861702ea)) (q (w 0x14c23687bd0b2a 0x6a43714069807e 0x20f41f980d5809e 0xfe0b6803f00d2) (w 0x1f4c38285c90e2d 0xfcc02788c71706 0x14c35d88c1107a 0x1ef401a876f007e)))) (q (q (q (w 0x10c217804480d3 0x1c5c0d2805d0b56 0x18dc2e489230afe 0x90c4578b830fa6) (w 0xfc3de80691012 0x1c5a021c0350ede 0x1ef42c9818b14c6 0x10c41e883f02d2)) (q (w 0xbc034843b06d2 0x10e3de80350ede 0x18ec1fd826b0991 0x6344d48861094a) (w 0x2024021804f139a 0xd43b7802f00d2 0xfc0be87e70f7a 0xd420b882a806b))) (q (q (w 0x187c07f4035807e 0x10e0f488e8807f 0xd1c51f84151605 0x3fe194843280d3) (w 0x8a2088c1a9009d 0x255c3f041698b3e 0x1e8c30f8367007e 0xfe23280530b2e)) (q (w 0xd20b6c1df0599 0xfe4136417d8f32 0x31606980c48353 0x2502069c4110455) (w 0x11320d7c6ab0b7a 0xcec2a541898312 0x79634883ce8377 0x962108c1ed0d25))))))) (q (q (q (q (q (q (w 0xb22114c24f03da 0x1f7a115c0cf0cba 0xdc3ee4247883e 0x9b635687d684d3) (w 0x541e983270091 0x209a13bc017001a 0x202151c7e304a2 0x180a038c3f500e2)) (q (w 0x15b402742bf87f2 0xd6c06e8092859b 0xd7c4db858302c2 0x58626e884881bb) (w 0xb961ff81ad0a4d 0xbb606481a10261 0x13a17bc4b712bd 0xae467a42fd896a))) (q (q (w 0x16f42da8074861f 0x1fec4a0431995a2 0xcf642b876c8677 0x213a0aac155009d) (w 0x23e21a7c41308d2 0xa720e6c8bd039a 0x18844e1429d8556 0x8ee11d803486a3)) (q (w 0xfc40278b950539 0x18fc3e7435b8476 0xd8e271803486c3 0x143411786790ce9) (w 0xecc045832f0a36 0x2c225864f1916 0x2e0422043678972 0x196c32c85b70a8a)))) (q (q (q (w 0x76c0ff4387971a 0x1f0c37987ac8713 0x1bfc33e81a900c6 0x152c2c1857d00ce) (w 0xe2432f84410782 0x181c31c863d006a 0x1416380e5070e 0x2e0c5d281390836)) (q (w 0x170c37c4063971a 0x2e345c186610cfa 0x19e30586590b5e 0xc044f181cb090d) (w 0x7fc23c8067006a 0x2e940f182c51832 0x24bc15a8b8d1706 0x2a4a033c60b0cb2))) (q (q (w 0x234148810701ba 0x1a9c24083150afa 0x1460c84c50e4a 0xc0416780cd174a) (w 0x19644f186670606 0x2ffc2d283d281bb 0x177c37f860107ea 0xd4058867d0c56)) (q (w 0x110423b847901ba 0x16dc03382cf0192 0xacc49786590b5e 0x3ec305860f056a) (w 0x19e5c68b83000a 0x19c16480630149 0x9ac046869880c7 0x268c18a8109120a))))) (q (q (q (q (w 0x18e39d806280cf 0x10f43a1862305ed 0xfe42c88bd112a2 0x2c61298467068e) (w 0x2a6206ec1d90d31 0x1db410c8365065a 0x2ccc34781d50386 0x126c05f80cd0de2)) (q (w 0xd4c02a858881cb 0x37404282890a4a 0x2c418a826b02c6 0xb1a084c31301f6) (w 0x232c30786590496 0x1b6c32c41638aca 0x110c34e86090816 0x58c2c088010082))) (q (q (w 0x223c5a4837502a2 0xd439c8ce306ce 0x37454d830302ce 0x9ac0848107011a) (w 0x13c06683150626 0x2c417683690192 0x314c621404181f6 0x19d426384df0886)) (q (w 0x1eb433e862f1442 0x198c4478487006a 0xbb405888010f86 0x63c064804f0972) (w 0xae40fe410981fa 0x19643da8bf30b5e 0xd5c46581190a52 0x63c104826104e6)))) (q (q (q (w 0x4643e5858102fe 0x8242438273006a 0x63c0848581111e 0x1428c80fd02fe) (w 0xc42084c0c905da 0x4260bf8109036a 0x1ce401a83191281 0x2c417683690212)) (q (w 0x2b42084c041031e 0x75401a8b33090e 0x16fa0b1c1870e72 0xf1425781a98742) (w 0x24bc385871f0cb2 0x141638b330c16 0xe6c0d441b580c6 0x20042c0806e8353))) (q (q (w 0xf1432d86090886 0x15c257865a80df 0x1c2c0d484d900de 0xdfa037c71f0e26) (w 0xef422188010b02 0x18f402b84d90782 0x1bc32c865f0c12 0x1438986a70602)) (q (w 0x1eb202bc17f00c6 0x394037c7c30cd6 0x18f431d8441077a 0x196432f88530c6e) (w 0x32402784b9000a 0x1ba0e5c0b10936 0x196c47980e50c6e 0x32402783c5077e)))))) (q (q (q (q (q (w 0x1f43e8406f8936 0x17438687ad073e 0x103c39884af1186 0x166431d8c530cb6) (w 0x71c02784b9051e 0x7041a983290386 0x18f410a407d8d1e 0xecc0e5806f00fa)) (q (w 0x14940e081c706a6 0x75416280570d1e 0x3f40848163036a 0x5dc0c7817f0202) (w 0xbb425c83690082 0x33400280fb0162 0x106064804f017e 0x196c347847b1575))) (q (q (w 0x11242df863d0e3e 0x1be33e803480af 0xc343e482690276 0x1c2a1818080fb) (w 0x1f24322865b05fe 0x3f611b812e81cb 0x49a080c727009d 0x183c15a86cb0672)) (q (w 0x2cf409f86330ff6 0x196c18086590a86 0xbfc3e483150c72 0x196c24681010622) (w 0x1f2418a81770c72 0x13aa080c31105fe 0x65435a410989ee 0x1ffa097c6390cb6)))) (q (q (q (w 0x1ec41f4836d0092 0x2cfc23d802f024e 0x196c1e28109025e 0xc4417f87c9062a) (w 0x196404481010b6a 0x2cf40c441098c72 0xc0408085b50212 0x18e432c865b078a)) (q (w 0x4061888303062a 0x934027807301e1 0x39c59e8b3f0472 0x1cd43e481af0ba2) (w 0xcd454689e30cce 0xbc2c9845705a6 0x16bc18085b50512 0x18e432c865b078a))) (q (q (w 0x2145e040f1850a 0xae4181869905ba 0x40407880e50302 0x196418085af0cb6) (w 0x1ecc04485430c72 0x1241c0858881cb 0x6fc107836d00a6 0x3943d9802f0876)) (q (w 0x5fc10440e58112 0x196c18981811346 0x61425740f18c72 0x1c2438e83150352) (w 0x121c1cc80dd111e 0x196c1e280f10606 0x1d22078c6390cb2 0xb34080c2b90b46))))) (q (q (q (q (w 0xc54142828903de 0x16bc3d980f1031e 0x150c31c865900fa 0x196a084c0e501f6) (w 0x1eca097c6390302 0x126c0f782a10202 0x13cc0fd804f006e 0x19841868109139a)) (q (w 0xc0407280fb0c72 0x209c0318006806f 0x18c4134007806e 0x17e40088734806f) (w 0x3c09b8077009a 0xd43d9862b040a 0x3e01b8765000e 0x26dc02782a70ffd))) (q (q (w 0x9a433e863f139a 0xeb463581f70f92 0x18bc01782bd026e 0x1c01a830d0f66) (w 0x3963178988809b 0x43c0fb88a90ffd 0x1cd402381ed0436 0xa84295802f01ca)) (q (w 0x1c01a804d0f66 0x209c01b8765001e 0x3c4a68826801f 0x8143128a96801f) (w 0x1c01a800f10ee 0x21dc3d9400f8f66 0x3c29b8007006a 0xae411986c0806f)))) (q (q (q (w 0x9543ea404d83de 0x16433a891509be 0x18bc2c9867d1442 0xd403e864f0f66) (w 0x13a03ec00f000e 0x1a8c60783eb0786 0x9040c5876481cb 0x9e447c80e50dda)) (q (w 0x19d404d85e3098e 0x193c317807d1466 0x164c00380350572 0x73401a409b801e) (w 0x19bc4a140e5800e 0x1c01a82b90c5e 0x4265c387648203 0x9e15c804d004d))) (q (q (w 0x13600386ed0069 0x1d940c583350fd5 0x178c01380e5009a 0x1f5404d81010cf6) (w 0x1c01a864f0c5e 0x13ba013c00f0b26 0x1d945e087b100ee 0x16b45258237009a)) (q (w 0xed429c85c10bba 0x193c317807d001e 0x26e00380350572 0xeb40c583350e69) (w 0x120c02740e58b26 0x1d9402684d703de 0x1f401385c701ca 0x1c01a82b90c9e)))))))) (q (q (q (q (q (w 0x1d92013c09b001e 0xa841568c6b009a 0xae40038035004e 0x230c04f87fe804f) (w 0x7dc06d80e70e6a 0xdb416b898905b2 0x3c635802f0876 0x1c01a862f006e)) (q (w 0x18c4127821a8137 0x45c5bd88df05a2 0xb243ff846f06be 0x6c0f8804702ea) (w 0xac415e82bb0e6a 0xbc21d809b0c4a 0x1f2403e8037001e 0x2345e5401b804e))) (q (q (w 0x164c1e88699065a 0x2fc458409b8b02 0x150c15982c9019a 0x2a2204fc7c9001e) (w 0x100c08e81bd098e 0x166424686990faa 0x23cc05b8613012e 0x1ffc2ca863f0746)) (q (w 0x217417d81c50136 0xc5429988750626 0x1c01a809f0566 0x1f40c987c9006e) (w 0x1d94013800f03de 0x6c3b2804d0036 0x3e2f9825c800f 0x105c003c0070f65)))) (q (q (q (w 0x16c0f682628037 0x98a013c077049e 0xde02f83d7014e 0x2eb2026c3ab0e85) (w 0x30c36a405f87ea 0xb040f2407781a2 0x4bc181869880fb 0xa1c45c40978602)) (q (w 0xc544d182270512 0x26e2b681850192 0x26c0c280c900cd 0x22c108832e80cf) (w 0x2c03e871b00c2 0x5ec01a408b8f9e 0x1400384b90116 0x1c6a045c067009e))) (q (q (w 0x250403e85af0cda 0xc543e782850016 0x1c045819307ca 0xd4033804f000a) (w 0x30bc38d407d80c6 0x2c6458c0f13ce 0x41a045c64d096a 0x6f41748613016a)) (q (w 0x3740e281c7011a 0x21d4159885d0d0e 0x9ac59f80670c7e 0x2e940c9831510d6) (w 0x26e03186fd019a 0x98c2d3853d18f9 0x1c6c0f6806104b2 0x1f3c0058c8b0116))))) (q (q (q (q (w 0x64c18a82850136 0x19c0278005000e 0xd9a005c07d00c6 0x22e002800701f6) (w 0x12bc08f86bd0e1d 0xf140e282e908fa 0x23cc42980cd0d0e 0xacc54d886d10ba)) (q (w 0x2e9404587cf0c7e 0x1403e80630016 0x114a005c067009e 0x1f631a80f509ca) (w 0x153a045c2270015 0x16602c82e50c5e 0xd455e87b90c9e 0x12e418a818f090e))) (q (q (w 0x13c4478005000e 0x22c3e7800b00ce 0x14078409b8622 0x2c04d82870512) (w 0x193c02c86a08137 0x2c04d8035157a 0x1c25c808b0f9e 0x166033804f000a)) (q (w 0xd7c30381650cb5 0xbe413d8ca70246 0x201404587cf00ce 0x1c22d882f08ce) (w 0x223c3928b49000a 0x16633080590016 0xc4c333828906e9 0x1ad43538479062a)))) (q (q (q (w 0xd4180863913f6 0x19c4478b4900b2 0x2c0ae80050016 0x2944f7400b80c6) (w 0x203202cc48d0972 0x1c02c800b08ce 0x137c01a4063800a 0x7dc516820680cf)) (q (w 0xca411e8ae70b5a 0xd341a98b6d0af6 0x10e421988d10ab2 0x1640058cb7121a) (w 0x1f0c3078005000e 0x1eb416781d510da 0x182c32c85af00c6 0x10b42ae408b8592))) (q (q (w 0x23d452d409b8c46 0x31e419287eb0fe6 0x22841a986170a76 0xac402c8663086e) (w 0x200443687c30c22 0x22c04d806308b6 0xb2430586590b5e 0x1c00582cf03aa)) (w 0x1c0058041000a 0x59800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,5704785945),(3,14227767361),(5,15301353497),(6,128657491853445),(7,584362711161498060632718368812),(8,824248352610779180),(9,42539920784403614751018705198548516909),(10,128657491853459),(11,128657491853475),(12,9445732883617782431840),(13,14227873857),(14,2415992837),(15,6493690809843156615193),(17,900820541056540744),(18,565253),(19,129752103952428),(20,574470677118448055489123098668),(23,12282175574),(24,5192876284599360292310084502691884),(25,12953510041),(26,2080894),(27,39216688520812841903036016049131397164),(29,40134322102277),(31,968384433689403494),(32,8449568105260524970005),(33,8560320671284668424328),(34,882785250953961516),(36,110514207400032),(38,1044961022799683789),(39,1277980),(42,900803498022609028),(43,2211045120312310197497635331522564),(44,52781390503961),(45,79724056453164),(46,86321394720812),(47,9445777913566004117600),(48,86321126219820),(50,112710479093804),(51,122610244370528),(52,1031448573777617049),(54,9224480048271284723875),(55,17248010336),(56,77379369995618930717474912),(57,116010758906000),(58,38387305941917050518102032),(59,3911115109376612081685),(61,95043827631324189314992213101654453389828965273845764),(62,7969961829223414095968),(64,9445723876418326364256),(65,11678236816),(67,88860106493802453114667042),(68,83571407069208),(71,3959791641),(73,3837251568588969656337),(75,4685923390422379757584),(76,106113677393948),(78,162185079373900),(80,29924234791693103212412932),(81,4648863265240255807504),(84,954878033189175392),(88,125908377215072),(89,6778789947),(93,125908377174075),(96,250093812281182046009059090436),(98,3726656680789191008285),(105,125908511531209),(106,110511187034140),(112,792727003912314924),(116,9076770979995400216723),(118,116561655931021),(119,941360630995689542),(120,314466996666130155811893354512),(123,9113533846160097460376),(124,963870386419859607),(126,75566645439072126391599148),(127,990910679572824196),(132,954846690396504093),(135,110511925698604),(136,88520954478620),(137,454916343821983772),(138,972878136504164448),(140,3837386685926860963862),(144,824254950083199020),(145,495452590436966473),(147,12550856806),(152,120960709206112),(153,1067471873238515917),(154,8523653179),(157,8523358267),(160,75566055071195379098968215),(164,1153051260468592684),(165,6778593325),(168,25291384889348),(170,120957017620508),(171,549474892626935839),(172,19646852556846721954684944),(173,959382183378231495),(175,12953501724),(176,77379370009135229238321248),(178,2150192938532899581043749792825372),(180,32944925883135451675639812),(182,55531041824797),(183,10847153946333888954402),(184,119990389093255471486894152),(186,125909249630341),(190,9445858986051112845408),(195,125905088069676),(197,1044961019913592985),(200,3320756234879966019602),(203,6107603012),(206,88521357631584),(207,1031445275242733732),(208,121510329843740),(209,106114550341728),(214,88521223315552),(216,3837377684225365975076),(217,4021845121112023015442),(219,74356870965626973914816608),(221,17946728136036408525537908886224830468),(222,53332622581777),(223,15369429094),(231,9224480046622017118371),(232,1062960025931481184),(243,11074297900),(245,1058471818325942316),(246,11074052140),(247,15369281580),(249,220700573882892304),(250,106114684665952),(252,161632437461026),(257,11745419366),(258,12282290278),(261,819750800901554279),(263,900820541056557159),(264,842269346982043692),(265,807225765499196306453617508386),(267,53332354113561),(272,1837535724955205722),(276,765698807467909164),(277,59379802611737),(278,96218744381484),(279,102816082649132),(280,129204361715756),(281,102815814148140),(282,9224444023324233981996),(283,129205167022124),(285,1581182),(287,609136625364710828609026965549),(289,55531847360571),(290,1044931880841945132),(291,963886881375977558),(292,3959791642),(295,11879563308),(296,1026937271796539457),(298,9445777926760680521824),(299,130303604662316),(300,792727003912568876),(301,1062946280492531756),(302,8707655929794820931628),(303,1062946280492335148),(305,1062946280089681964),(307,77379370009135779463561312),(310,954873085051469896),(312,9445804952206466089004),(315,8634058123378512625729),(325,1581152),(328,468429892221468708),(329,4501446958981254103063),(330,11879702572),(331,8560190076241860485272),(333,120960709206169),(334,12953264224),(335,125908377215139),(336,1450028),(337,1026937276158959716),(338,12953460780),(340,1044945627421900945),(343,12953321617),(351,9445804950007443751008),(361,1044961019913699491),(362,5704663085),(366,135805525598252),(369,753749),(375,792721501052207148),(378,12550750362),(382,121510733455388),(386,8117526769117149986913),(387,36876074884939264656195628),(388,262470491963635311653557747742),(391,9076816018191502762167),(401,1810491),(402,108312768168068),(403,109412279795844),(404,117112149655684),(405,124805442584708),(407,95668317429856),(411,468429893161000965),(413,4685972949262687485996),(414,125905088233574),(418,218256078315538),(421,436898644898234372),(423,120410818682976),(424,16845824166),(426,954875284611965060),(427,468430992672546863),(428,696365),(429,1581209),(432,125356808822884),(433,122609975935072),(436,14362935495),(437,13423403111),(438,14362927207),(440,2097345),(444,490951190168395849),(448,69825498456109),(449,990909030104375495),(450,217710416576588),(451,36875964172940826229645340),(456,69825498292249),(457,9445804950009323208909),(458,22065220718420842986545172),(459,574467049787523849988632010848),(462,215507366297616),(465,4649056944766667202585),(466,26642513949),(467,112710814679172),(471,9076798001594171441248),(472,120407396073604),(475,9224480051020600803506),(476,2150190462048136690001355865268240),(477,125356808052761),(484,7248551965),(485,1153052362061488304),(486,8412688192243150037129),(488,1044961020786016300),(489,1053962173263577153),(492,118479416344720868509450270),(493,224853215133712),(494,224307486343244),(495,216061149134924),(497,6510190637),(500,463922444504809545),(503,3911146628528636125200),(508,14027399264),(510,77379443782593026330927200),(512,941364485729419361),(515,15772082278),(516,46733807820820),(523,794709),(524,436896998114189343),(528,972888033585070176),(529,29318775636109167790538756),(530,38085000704554443385512009),(532,6778749005),(536,116561118937240),(542,128657491853511),(548,4021867644610805334060),(552,8191327264458147430550),(554,12282364006),(555,38387305910397901178519568),(557,119311441764448),(560,119311441666144),(561,1058473469204021350),(563,119311307448416),(564,119311307055200),(566,119310501748832),(568,633892403614634591978979000416),(569,977398780306587745),(570,633883334198592281802164404252),(575,117111478550681),(585,125357748953229),(589,15906676780),(591,59379332390932),(593,2150175606465544301824016914726916),(596,118209782366352),(600,121510733455456),(601,121510732996704),(603,121510330736736),(605,121509793472608),(607,995415378645057633),(608,6107602964),(609,50583239426073),(616,572024229395660831),(619,53330676260889),(621,968391031362732128),(622,122610245099616),(624,217711490449505),(627,140202699120736),(630,495452590638293065),(633,141304291393633),(634,1076416942367760457),(638,105563317854232),(639,105563384627264),(641,6510256187),(642,122610379268192),(643,141302211256416),(644,122610378874976),(645,106113610194988),(647,122609573568608),(648,1153051262348558529),(649,141302076940384),(651,141302076547168),(654,9445732885817342951520),(656,9445732885817342558304),(657,9445732885816805687392),(658,15369535532),(659,9445723876418527690848),(663,69826371133527),(666,554002680570331140),(667,15369789542),(670,15906480172),(671,15235047526),(693,6778290205),(695,9076870068534930620518),(696,9076870068534930358374),(697,15906725932),(698,1067481769849749549),(699,120960574849203),(700,1130534360635875430),(706,15638241382),(707,8188190827),(708,15369044012),(709,15638012006),(710,1908838),(718,9445804952208547586144),(720,1126002723462176812),(729,129205167120428),(733,842269898281418796),(738,1058473471150161964),(742,8560320691627646812204),(743,106114751643692),(748,12953321516),(749,16040943718),(751,17114718310),(752,16040452198),(754,26575937633),(755,140203772993638),(756,1144045712696524903),(758,981896881503363116),(759,65893984305373307787018284),(760,140750441676844),(761,100067035111527),(762,16577388646),(763,17181450284),(789,17114783846),(800,137451504164908),(803,53199008586589874149933100),(804,15368765484),(809,1130520068394278996),(827,140754603065566),(832,141304358510688),(833,17248559200),(834,125908377215020),(835,3689546993468761587716),(837,216056316706820),(838,124258102992998),(839,218255339962372),(841,842269348592713772),(843,110514207752337),(844,220701673461628944),(845,3252489),(847,696325),(849,1153047412648312876),(855,3252501),(857,125356808568877),(859,1153052362329079852),(865,129205166456876),(867,102815276777516),(871,3350823),(872,1031441426146336871),(874,3911115109376611991556),(876,1941563),(882,3350847),(883,3911115112128210075664),(885,3252549),(888,3252551),(891,9445723874768790487136),(893,14362550358),(894,53330676228116),(896,1071967224515027046),(897,8560320693277451386924),(904,9445804952206936621100),(909,1026909785281298532),(912,118209782366361),(922,954852191243370580),(923,864780198695960640),(926,1062975419631042693),(928,100066430959748),(930,60452784982333112796184708),(931,729666712316706840),(934,218259836411922),(935,1044935729870864486),(942,30529029805966681960906773),(944,21103583768891741186421643085634445336),(948,118761551593565),(950,129757741351014),(956,8707894648066150776978),(958,217710416633932),(969,990909028560691332),(992,837758600931737658),(998,8560320698775345209508),(1002,1053962173800874068),(1005,69823350923296),(1014,12953509990),(1021,4095668131704727093292),(1029,1787996129591074853),(1033,1153051260469248096),(1038,3320756231580894380050),(1044,100615918256230),(1046,9445732885817342435424),(1053,1108016365586137190),(1055,125907370434662),(1058,12282380390),(1059,1108016365787439206),(1061,9445732883618118344800),(1064,100617260548198),(1065,884795),(1068,1108014716520284262),(1070,483364),(1072,53330676531229),(1076,120411020501088),(1077,53330676531225),(1078,483348),(1079,9445732870418139185210),(1087,6778404909),(1088,7084391995851949506624),(1089,1351730),(1090,53332622442525),(1092,1941725),(1096,110512731095193),(1097,120960776315027),(1101,9076798002144061595798),(1108,463924643527991334),(1110,1062975420906512517),(1111,67076988084297),(1113,1153052362061512897),(1114,959364587500781715),(1117,56631627382820),(1120,7859218299540953260168),(1122,11878793260),(1126,12953460894),(1127,124809067012292),(1128,120960977666261),(1135,47833453600787),(1138,1044909887119163429),(1141,8560320698775009566884),(1145,753723),(1147,8523653165),(1153,696349),(1156,7248552027),(1157,127555161317512),(1158,124809335472341),(1159,120409074065540),(1161,120960776331477),(1162,1450142),(1167,9224389968582357172326),(1168,130306423800013),(1173,1044931881579372553),(1174,108314177724548),(1175,753715),(1178,571991241496346666),(1180,5704810521),(1184,1040492),(1188,59380540940324),(1190,6913040429),(1192,129208187396292),(1197,1044961022799683717),(1204,110513200857246),(1209,884835),(1210,59380608049188),(1214,486445941139406884),(1215,70126147132839679772483746),(1219,752158319288533062),(1226,55531042054169),(1229,108312969625746),(1230,3984965149814424313933),(1235,50583374045204),(1236,53330676416541),(1237,25389102585522427514757138),(1238,968391031363395737),(1241,60480052568134),(1243,463926292795432998),(1245,67077457846357),(1246,1053962173867958469),(1247,5704810515),(1251,117658147291287),(1252,3959660569),(1254,8188076061),(1265,8523595838),(1268,121510263521344),(1271,753684),(1273,9076798002144061104275),(1275,17181450400),(1276,824256599484973158),(1277,1040476),(1281,1810468),(1282,67626139820100),(1288,129208187396260),(1289,15772459172),(1290,5704663069),(1292,8523710556),(1295,135252212596911),(1297,1581216),(1299,59379802611780),(1301,1148555360443678815),(1313,130855172620390),(1314,5704736793),(1322,26642636804),(1326,125909316288644),(1334,138003475005653),(1339,1053962173263904832),(1340,824215362966577225),(1342,7181475932),(1343,128657491853494),(1350,69825297129531),(1362,463922444504834121),(1365,118757994471569),(1366,53330676416537),(1367,59380406493220),(1371,328780366661976081),(1374,1157550457016320096),(1384,69825834000446),(1386,8188076117),(1387,8523522077),(1389,3984965149814021595204),(1396,1071986469256953937),(1402,38387305919409498479984711),(1406,8707854107422362206348),(1410,120960776315059),(1421,486445941139406916),(1426,53332153114644),(1433,26642513945),(1435,7121235915811802808407),(1438,745501),(1439,794715),(1443,1107986125325230224),(1444,876589),(1448,1153052360450842800),(1452,75566940577960761782386870),(1453,9076798001594171465926),(1460,57181383196708),(1461,237587),(1466,468430992672432175),(1467,14610258206123582955552),(1468,8523620437),(1470,6510256157),(1473,827437),(1475,6509797401),(1477,6980149293),(1478,876645),(1480,59379802611732),(1481,882795696650027141),(1482,8523620381),(1483,116558433329173),(1484,109413689352324),(1489,9224335909991316914327),(1490,204819),(1491,114905475432540),(1496,125907571703941),(1504,1107986125593714832),(1506,8523726942),(1513,436899746289295377),(1518,135252481073327),(1524,1112518865903722660),(1530,968374536876777616),(1536,1031449123533430937),(1538,1062977070777917636),(1542,6778789965),(1543,1126020315916681373),(1555,486444290798067732),(1556,163859),(1558,2416156697),(1562,1026937273474383893),(1565,1941631),(1566,696339),(1567,8191327264458348740791),(1570,486444290798067748),(1577,1053968221517553861),(1591,116556756066369),(1594,79792941346134117385961476),(1596,619044377030187124733630783666),(1598,1053967671761666148),(1601,1053962173263577112),(1609,1031443076219551877),(1611,8781713156152967176329),(1612,968391030155247769),(1614,87971199107081),(1619,125357748199527),(1622,6752080344761731047497),(1636,100615918370960),(1645,3837386685926861209608),(1654,51133398310982),(1668,896319142197739652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c02c83950625 0xb243058659059e 0x2c00280070082 0x18c0c7815880c7) (w 0x1964307824b16ea 0xb3c0ea833d0b02 0x2c02082c90c16 0x18e02c8005000e)) (q (w 0x5fc1ab80f10145 0x18c18a8311031e 0x183c0ea833d0b02 0xb2443682cf0c16) (w 0x2c2a180590082 0x161a020c005000e 0x5441d185650c76 0x21ac1358543012e))) (q (q (w 0x2c0ea8187155a 0x2cfc37e80cd0696 0xe8a02cc041174a 0x1fec33286590c76) (w 0x1a1c28081c30aca 0x150c02c8095037a 0x7540c38aad10d6 0x1bf4066834b0016)) (q (w 0x1045d28193167e 0x14c434784e080b3 0x61c02c86070a66 0x3341a5800b03aa) (w 0x1045d28b3f0dfa 0x183c135808680b3 0x2ddc30586590ff6 0xd2c4358aad1666)))) (q (q (q (w 0x1b240058543167e 0x16416382b50d16 0x1040c986fd019a 0x3341a58649174a) (w 0x1045d28b3f0dfa 0x14bc07140598016 0x1fec358830b020e 0x1964345806b011a)) (q (w 0x2ddc30582b5051a 0x217416386d70dc2 0x9ac00585431666 0x3341a58aad10d6) (w 0x2e940c98b3f0dfa 0x13a427940638082 0x4ac01884730916 0xc9425a88d1181e))) (q (q (w 0x314c30e86230c4a 0x15640e0834706a6 0x754343855f1422 0x126c02c857b00c6) (w 0x2c2a180fb061a 0x2e1c0278005000e 0x2cfc37e80cd0696 0xd2005c041174a)) (q (w 0xcbc02740319456 0x16611b82f48083 0xbc41f843b06d1 0x1a6600806880c7) (w 0x1a035c0070fb9 0x944003408798de 0x2360f8873c8117 0xa5a04bc49b05b9))))) (q (q (q (q (w 0x16c022409b8066 0x16e15086a2808b 0x62a04fc2ab03a1 0x194407e40a38b26) (w 0x29e15d897e814b 0xff205ac6390cd1 0x11f425140b788da 0x33626883d88187)) (q (w 0xd206ec45d1135 0x18bc01a40e38c9e 0x3c6316803481cb 0xd207ec64b0069) (w 0x18ac01a41018c9a 0x45e33f8034820f 0xd208fc5df0069 0x178c01a412f8bba))) (q (q (w 0x4fe2f38034826f 0xd20acc4e90069 0x139c01a415d8d02 0x5ee33b803482c7) (w 0xd20bfc6730069 0x19c401a41818cea 0x61633085e8806b 0x13a0c3c66109e5)) (q (w 0x4ac02741298252 0x50e0a1804e8257 0x13a092c125009d 0x5140274147828e) (w 0x4b6096804e828b 0x13a0c4c4bd009d 0x69c027406580ca 0x63e0d2804e8317)))) (q (q (q (w 0x13a0c9c1ab009d 0x174027406180c2 0x6560cd804e80bb 0x13a0ccc199009d) (w 0x12ec027419b8966 0x69e0d6804e834b 0x13a0cec19d009d 0x54c027414f829e)) (q (w 0x13e0a6804e82a7 0x17ea09cc1390371 0x1f5a0a6c06f023e 0x1f7a0d4c4670296) (w 0x47a0d5c5d10246 0x1c420d6c5d109da 0x24545a841af8ae6 0x165c02f8696836b))) (q (q (w 0x17c1cb41b9922a 0x20c48a81b900a2 0x148a0dcc59707f2 0x20a0dec1a70336) (w 0x2a943ef41c1833a 0xbca0e3c4c706c6 0x18740e941cb81c6 0x35c15a86d4839b)) (q (w 0x53a0e8c2cf058e 0x8cc39b41d3825a 0x7960d0843883b3 0x16720fdc2fd11a1) (w 0x67412741fd8b16 0x11420ffc6050a46 0x116c078836301ba 0x47c52140dd8822)))))) (q (q (q (q (q (w 0x8cc0e68640840f 0x73e29f81ce839b 0x15ba0a0c1730281 0x40407e8173887a) (w 0x602104c1070c3a 0x3f463e421581ca 0xf4c53b42198202 0x1634102821c8437)) (q (w 0x5f40838172844f 0x22ca0b9c06f0412 0x5f62cb83f90d06 0xeba119c0e502fd) (w 0xd211cc36301e2 0x1a01ac36301e2 0x2260448005800a 0x22242fe85130bfd))) (q (q (w 0x906094814e847b 0x92e0f2849302a9 0x21fc49a809103e5 0xbfc3ed831102ae) (w 0x2f72048c2b30c8a 0x3de15c820101ee 0xbc20f9c12905e5 0x45c0bf424d845e)) (q (w 0xd41b44251823e 0x2c3ef42538ade 0x3417e815284c3 0x964490857305d6) (w 0x189c0f682a104c6 0x4bc0bf400d80c2 0x43608682d882a7 0x41c08f820904a1)))) (q (q (q (w 0x16dc4ce822084a3 0x1354269845707b6 0x2e0c36187be84d3 0x1e9a139c7e3026a) (w 0x23dc0528091080e 0x2464a085af0bb6 0x9cc04884070f71 0xac442287b88123)) (q (w 0x11c3a787b8814b 0x2cfc1a580ab0e36 0x8ca139c00b0ed6 0x9cc03787b90af2) (w 0x840ea858d108e 0x47c05282c9058e 0x296005876b020e 0x1dac2bc806f0465))) (q (q (w 0x17404142738016 0x4ec09387ce84f3 0x38c0bf412784e6 0x49e09387b884e7) (w 0x97a13dc12505e5 0x31f438d823700c2 0x932142c12d0252 0x38c13d424d81c6)) (q (w 0xa1e07282d884f7 0xc6a146c1930105 0xa3e18e81950b9e 0x20a128c3cb04a1) (w 0x1f8a14bc2f3024a 0x18438d42a78d06 0x6240328154855b 0x13c12b82f48577))))) (q (q (q (q (w 0xc743f1404f825a 0x684234824a84af 0xb1604c85f08497 0x49411442cd8fc6) (w 0x8dc38d82f500c2 0x66c0d28c7d0bda 0x55409482ac85a3 0x190416882ad829e)) (q (w 0xb1a168c11101c6 0x31c24a84a70142 0x184c164865b01ae 0x2c3b5802f080a) (w 0x1f3c159863f0f72 0xc3400382a305a2 0x1e166800b0ed6 0x54a063c6410559))) (q (q (w 0x2a340338c7d01ca 0xf1c06387cf0f72 0x14842938a6d098e 0x1c0d0846903ca) (w 0xb34005876b0222 0x31a06bc2a7000f 0xb42063c46914da 0x2c3b5830d0546)) (q (w 0x684063415381ae 0x2c3b5811102a6 0x2aac5e040c781ae 0x4ec55e800682a7) (w 0x1e06b80c70f9e 0x2e4411781d501c1 0x30d42e780830986 0x62c0c981950ed6)))) (q (q (q (w 0x1f8c413849d04ae 0x140c3e740c7800e 0x45c4138007018e 0x1c4138b790fc6) (w 0x31f40928058818f 0xab417e81890b9e 0x16606387e3063e 0x1c6c2bb802d04b1)) (q (w 0xbd416081450286 0x173c041822f049a 0x190402c8193032a 0xb606387e301c6) (w 0x5a202cc35b0fc5 0xb9c174826f038a 0x2fc0a7811d10a6 0x196c1648021091a))) (q (q (w 0xacc02c876b058e 0xb402cc7cf0c7e 0x186c07c88b481af 0x5ec38d817f02b2) (w 0x8b410c8c7d0466 0x194030823104fe 0x16bc131825b0286 0x31c16381d510a6)) (q (w 0x62c01687cf0566 0x64c0ca80830b9e 0x962016c7e301ae 0x5140a185771336) (w 0x8bc12682f50582 0xb2032c0e30c82 0x1c6a016c7e3022e 0x4a40a182110b76))))))) (q (q (q (q (q (q (w 0x1f8a06bc22f05ea 0xa1417a40e1851e 0x194411b85730c82 0x74a07cc2a518fa) (w 0x1f8c15d80f905fa 0x35c04140c7818e 0x31c18b8193032a 0x164063c0e10fc6)) (q (w 0x25a4653856480b3 0x54405087fb044e 0x8405f88530f72 0xb2459f81d50942) (w 0x20c13282c70cb6 0xc5c0c981950ed6 0x1f3c15980590316 0x1f8c00380e1018e))) (q (q (w 0x8a2010c02d0c72 0xbd438d8125028e 0xaec63e82370bda 0x38c32082ad05fa) (w 0xb601080070036 0x664041829500c9 0x2c3b5802d031e 0xb601080070036)) (q (w 0x112202ccc99105d 0x89c429880506f2 0x75425082a108fe 0x1dac42e865b167e) (w 0x1f3c3dc863f0016 0x84003801b005a 0x1c00d87b900b2 0x166010800b0ed6)))) (q (q (q (w 0x754664810b0241 0xb43e787b910ba 0x1640c781990106 0xb6010800b0ed6) (w 0x14bc32d8b3f0675 0x1ee401780598c72 0x2c3b58007005a 0x861ac80078042)) (q (w 0x2644fb402d904e 0x2c140a9406582ba 0x6843b5811108d2 0x1943f1802d0016) (w 0x1f3a016c7b901ca 0x20c1448bdd07de 0x63c0cc83150626 0x1dac5a480e502ee))) (q (q (w 0xb43f187b90016 0x7dc08c4065800e 0xae414382d701b6 0x75c061409981ca) (w 0x217412488df03ba 0xacc31f815710da 0xd7c04c87cf0d66 0x19423f8805194e)) (q (w 0x1dac0178b49014a 0x1ee400387e30016 0x860108827005a 0x2f7414b8193055d) (w 0x1f3c071802d8572 0x84019876b011e 0x863dc800701ca 0x29e2032c3910ed5))))) (q (q (q (q (w 0xda4402868d0ec2 0x11a421d847f121a 0x6843b58111005e 0x1f8c151800b083a) (w 0xa2c01087b9000e 0x841c080068143 0xcc03240c38142 0x8405080c30fc6)) (q (w 0x49a003c7b9000e 0x58c05b4021823e 0x2860b1852280cb 0xd7c04c8361060d) (w 0x201459e8021041e 0x1c005876b005e 0x4f412440218f72 0x2643e786b310da))) (q (q (w 0xbc01080a5041e 0x1ee4003800b0ed6 0x5741b84021900a 0x8601080a58fc6) (w 0xd2408f87010e35 0x2304024842106da 0x11b421d8903104e 0x2c3b5802f00a6)) (q (w 0x29401087b9000e 0x11241bc84548043 0xd141d240a58542 0x2945a480b7870a) (w 0x2dac25684991282 0x2c3b5802f13f6 0x20143dc8021000e 0x17640bb803a814b)))) (q (q (q (w 0xad4167881d0d0e 0x2dac16484ad0932 0xcc3b580c913f6 0x1c40280a50fc6) (w 0xb6a01dc7b90042 0x8144148b9901d6 0x10841b683490bea 0x1dac02989ad0092)) (q (w 0x1f8c151800b08ce 0x8601d87b90042 0xcc2ec80f70345 0x1dac1dd8006814b) (w 0x30e3dc80210066 0xa0403c84a90025 0xaac341817d03ea 0xcc06182b9014a))) (q (q (w 0x4e3dc803b0042 0x942010c3bf0dcd 0x197a01dc1170b16 0xfb4163834b00ae) (w 0x1404305863b01a2 0x2cfc5b5865b13de 0x1a6202bc18d094a 0x254211826b0832)) (q (w 0xc54430860901a2 0x2dac32d89ef0a02 0x6343b587b9005e 0x4c25287e30016) (w 0xd6c3b540a5800e 0x2940098007170e 0x93413c8154800f 0x9ec041401384f6)))))) (q (q (q (q (q (w 0x30e0718640814b 0x152a063c0e30465 0xccc2c18c270eba 0x9dc097871081af) (w 0x58c03381a51112 0x1bc1fc80190a4e 0x1bc37b824a8033 0x1f5a070c1a10222)) (q (w 0x69c0aa40eb955e 0x3e613d808300ba 0x1fc032410b849a 0x1fe29e821a80cb) (w 0xd607e812f0069 0x504290882d0271 0xd410d81010962 0x374208845b1096))) (q (q (w 0x12b421440dd86c6 0x1b5403b8c288233 0x76c0f18b3d171a 0x289a03bc1190ad6) (w 0xccc0cb80d7094e 0x26fc0cb8b690366 0x35e23a85830666 0x19c0de81c10a45)) (q (w 0x15cc29e813714ee 0x165c1fc81490c06 0x35c3ad89950fae 0x1c462806b13d2) (w 0x35e035890300de 0x29208cc205040d 0x1842bb80450d26 0x18f436a80ab0e6e)))) (q (q (q (w 0x76c0f1832d0662 0x2c6c32b8a7d03aa 0x1efc071864112fa 0x7cc39b404590a6) (w 0x29632081ed0f26 0x6842d082b901f1 0xe1c42e40f981c6 0x4763df82b30c7e)) (q (w 0x107400387a901f2 0xafc3eb40d781ae 0x15ec2be8583023e 0x1dc06b40f980de) (w 0x77c62240d7800e 0x1f5a090c0070b72 0x204a06ac12101aa 0x245402f812f0aea))) (q (q (w 0xfe40328421036a 0x1f5c23680530b2e 0x1c06a84ab018a 0x290a02fc06b01ae) (w 0x160c21281ad040a 0x10ec00387d706d2 0x17e037805e818b 0x6d206ac1110495)) (q (w 0x1961fc811f00ca 0x46c28485170301 0x2f0403983cd160a 0x45403c820106a2) (w 0x17c23487a901ca 0x152c0f080c080bf 0x65c6228c2715b6 0x1ce19985830b72))))) (q (q (q (q (w 0x222453b812f0bf5 0x4560cd81a50183 0x1bdc1fc819d0369 0x12c4060411b823e) (w 0x58c23840c1896e 0x6e42ba4121833a 0x204c0978137023e 0x4540908915036a)) (q (w 0x1f7c062859707f2 0x1ac3d4805f01ae 0x1ce039806a818b 0xfe423081150a39) (w 0xd8c03987d70b2e 0x1d6c06b8007018a 0x39450f405f80be 0x17e037805e80e7))) (q (q (w 0x77c07589490235 0x35c02f85b90342 0x1aa02fc06f000e 0x17c06b800702da) (w 0x15d4060807080bf 0x101c1fc814d0532 0x25243eb857b01f2 0x77c0d4814b12ea)) (q (w 0x1c2dc805f0f52 0x20a02fc06f01ae 0x1b52038c27b049a 0x1a7c5c681d103b6) (w 0xb8c24a84a7187a 0x316003806b0183 0x462060c0c1000d 0x192011c3690046)))) (q (q (q (w 0x1dc070406580de 0x42a06bc0c5000e 0x3860d087590572 0x1bc02081370c05) (w 0x642cb83f90542 0x384089875f08ce 0x4cc2ba401980ee 0x15c423381fd0c46)) (q (w 0x814203806f0ebe 0x25342bd8583023e 0x1d5c00c80e51716 0x1c02f80c501ae) (w 0x20200cc05f0016 0xa2c00c405f896e 0x2060c780708033 0x4a062c12d05e5))) (q (q (w 0x343c940138102 0x2cc3df400d8026 0x17431280708103 0x15cc097825f0b5a) (w 0x62417e8a770bde 0x2ce46280e3001a 0x23043b4890b1335 0x11ac02985971122)) (q (w 0x1ac059808081af 0x2ce03b875b082e 0x1ac070c8c5003d 0x14042d78ae881d7) (w 0x3ae075801881f3 0x29dc2f7857304b5 0x1140ea818905fa 0xc427c404592fa)))))))) (q (q (q (q (q (q (q (w 0x163408f85ff07d6 0x1d12018c0e3020e 0x96c02e80610be6 0xb040f9410b84c6) (w 0xc408581ed0e6e 0x42e06180e301f6 0x29dc0948027074d 0xae406282f300e2)) (q (w 0x1142d7810b0b66 0xdbc5c380c301c6 0x42e32a88ae808b 0x29dc29e83f7006d) (w 0x16cc15c80c500e2 0x114246810b0f52 0x1c201bcb8701c6 0x30c028804b1102))) (q (q (w 0x165c472897c808b 0x932025c7d7008a 0x7b410587370582 0xc611282230062) (w 0x26f402e818915f9 0xae4062807114ee 0x12c2d780310b66 0x165c06180e3118a)) (q (w 0x2bf2018c7d7008a 0x29dc4de805d0a7a 0x16cc15c80c500e2 0xc424687a901c6) (w 0x2e1c46280370fae 0x38c05282248063 0xbf410d4037808a 0x1b0c3eb80370312)))) (q (q (q (w 0xc42bd857d0b06 0x2cc07d8b870102 0x1c05980eb118a 0x2c1400940318032) (w 0xc4c135830a8027 0x110c27b84cf062a 0x1b9406c80ad0df6 0x214c1c283dd0d5e)) (q (w 0x25d40f184a11212 0x196430582c90c12 0xcb43b4845f171a 0x107432f89730a96) (w 0x1845c940378792 0xcb415c874700e2 0x1b542a587570156 0x30344b981d503c6))) (q (q (w 0x24244ba81db171a 0xf2442987590186 0xae43a04037806e 0x98c02e806100e2) (w 0xd7c11340458186 0x2ac02287a7005e 0x1a6c3578c7501b2 0x7542a485e50542)) (q (w 0x24bc30382c7066e 0x16bc47989ef0cb6 0x14602e80708097 0xdc20e810b0095) (w 0x1760b386988097 0x21844428bd304d6 0x1c6252818d1352 0x2ac022404b8096))))) (q (q (q (q (w 0x6c43ac874d03aa 0x1c42d782430bca 0xa8401b804b0b6e 0x181c31d81ba806f) (w 0x19640f184a10922 0x12e20e89750cbe 0x142038c10f0f85 0x1c402282630582)) (q (w 0x23cc49782c703aa 0x14602585af0542 0x14432a81710bc9 0xdc03b804b083a) (w 0x18fc022875880a3 0x179436a880b0156 0x7540f181db167e 0x16dc2d885af0522))) (q (q (w 0x12c0288077083a 0xde00d82a1006e 0x1c2009c46b0025 0x182c16381d5001a) (w 0x214c32f8659091a 0x1eb400987a6801b 0x35c39080228027 0xac4497848d0026)) (q (w 0x342a382c710ba 0xf22006c5830542 0x129408f82a101f2 0x15f42bd800d031a) (w 0x197c2468382801b 0x16bc0ad85fe8027 0x81c2b886230026 0x15ec1508757040a)))) (q (q (q (w 0x1d7c2be811f020e 0x6c01b8583001a 0x2c0188019000e 0x2e0c003400d8062) (w 0xba006c00d0027 0x8e3d680230876 0xf22017c00b0ead 0x39401640318b72)) (q (w 0x65418e402d81c6 0x45c018831b119a 0x66003800d0032 0xea018c0330f65) (w 0xa3201bc11f0556 0x45c2fb403b832a 0x3600c800d008b 0x3dc01d40199282))) (q (q (w 0x14613f81848097 0x1c6041822f05e9 0x1aa052cb790019 0xb12052c0a50062) (w 0x1a0c009800700ee 0x18040d7807e815b 0x143c26e86670ba2 0x18d403e844f098e)) (q (w 0x4c006845b0822 0x2c1dd811c80ff 0x2ce00684fd000e 0x8bc14140c3883a) (w 0x1040fb85d101af 0x1f5c03b89b70246 0x13f400982610016 0x1c061800d0a56)))))) (q (q (q (q (q (w 0x4c150863900fe 0x244a03fc00d06d6 0x86c2e881af0a0a 0x113c26384dd0cce) (w 0x104431a805f00fa 0x1f6006801308b6 0xdf401e82690771 0x16bc2db860107d6)) (q (w 0x17442e981651432 0xd7c4db812304ea 0x98400587d700ee 0x15f41b5807f00fa) (w 0x18e4003841d0a56 0x3427e80130542 0x1042f080d6807b 0x4c00380b300ee))) (q (q (w 0x4c150841d00fb 0x1fe056803d040a 0x17c10d84b104cd 0xbcc059405f88b6) (w 0x187431282df138e 0x1fc02f83690d1a 0xf420385f5040a 0x10ca01ec0ad083a)) (q (w 0x116c2088c3f0a0e 0x37c184405f86d6 0x278c1f484470816 0x2954149407f86be) (w 0x134c13483850126 0x59450c85b700fe 0xcdc1af85d50ba6 0x2c3eb80770246)))) (q (q (q (w 0x17c06182e104c2 0x1c20e852b0afa 0x17e00684fd0c72 0x68401482410e6d) (w 0x1f405980770d8e 0x1074003845b0016 0x163400684fd0542 0x27e203ec2050026)) (q (w 0x187431280b31746 0x81403e83690d1a 0x2b420e803d00be 0x17e01787a8807b) (w 0x13f403ec00b0f51 0x2b401e805e80ff 0xe3426e89bc807b 0x732049c46716b6))) (q (q (w 0xa4079832703ce 0xd742b381f705be 0x1efc15c85b30126 0xa8403b81a1026a) (w 0x119c1fc800d0026 0x15f429586350b2e 0x13f4005800709b6 0x2740fc4093801a)) (q (w 0x159433381c309a6 0x16dc2ff85d1016a 0x22ec2a585af0b62 0x15f41b6838d065a) (w 0x3431c80070a56 0x2d603b8006813b 0x1cdc0948a6d05e5 0x1b1c05a81a10052))))) (q (q (q (q (w 0x27410280b30572 0x4c150841d0fbe 0x24c2cb846707f2 0x13f400580ad007a) (w 0x2b402f800d015a 0x1c03b80d48053 0x261c10f403d8052 0x14ac2be88bb03aa)) (q (w 0x244434843c80bf 0xd74196834100be 0x165c02980490842 0x2b40148469007a) (w 0x4c00680070542 0xf632886408053 0x8042d0861505bd 0x40c06d84310572))) (q (q (w 0x13f406781350f7e 0xbbc0bb81110082 0x2d40098007118a 0x34014808b015a) (w 0x124056806a8093 0xbf464140298052 0x4b464140498312 0x1de052802880bf)) (q (w 0x12415d805f029d 0x22e3f6815e80bf 0x1de06080770ec9 0x246009818b0bb1) (w 0x7b43a382c105e1 0x194411b803d04b6 0x191a01ec2a50ae6 0x20c11782f50286)))) (q (q (q (w 0xf402f81950326 0x15f415281350eb2 0x14ac00980770122 0xf6006808b000e) (w 0x286453e85b700f5 0xa409a86390026 0x176202fc007001a 0x5dc2ec404b8096)) (q (w 0x4c00684cb09f6 0x5c41c240778052 0x30400385b10216 0x1284248800d0c72) (w 0x18e432c80838052 0x246003800d0afa 0x14ac00083370425 0x3d400887c08003))) (q (q (w 0x98c22c803900c2 0x2e40ea835d020a 0x2fc30982cb02de 0x17c52a80ab0006) (w 0x104431a84c70002 0x1f2c36786f1019a 0x2cdc110838507be 0x4d407d804b00ee)) (q (w 0x4c295857d054a 0x195c2db85af14fa 0xf431c830d0122 0x22c003800d0052) (w 0x4d43e4400182be 0x4c00680070096 0x40af803d01f6 0xe03e80018182))))))) (q (q (q (q (q (q (w 0x14bc3d6803f0f69 0x61c00986b70ba2 0x16bc2c1800d0052 0x20c4fd4011800e) (w 0xc27e8011007b 0xe00c8001001a 0x17444d98af51789 0xa400987d704e2)) (q (w 0x16dc2d885af001a 0xf40064011800e 0x1c001857d007b 0x9c39b40038032) (w 0x1b1c4288bf501e6 0x14bc3ef80810572 0xa40068013000e 0x1adc2e885e10002))) (q (q (w 0x4014800d030e 0x1840ec40278026 0xb2c0ea826304b6 0x1ec05582b7017e) (w 0x16bc014800d000e 0x13fa01fc0130002 0xcdc01f84fd195a 0x4d404080110106)) (q (w 0x16c40068639030e 0x4c01482a10b6e 0x4013857d0a56 0x4600380030b5e) (w 0xb1c04282b11781 0x16c40068ad100ea 0x151c2fa80070b6e 0x13f401e857d000e)))) (q (q (q (w 0x3400380110016 0x2d400c80010006 0x2001c5430003 0x21640b940078c92) (w 0x14dc2c2804d023e 0x2006c001020e 0x104c1874011837e 0x662ca80008027)) (q (w 0x2013c3470001 0x164c00040298686 0xfe24d8000807b 0x2025c5390001) (w 0x157c000405f8a76 0x1d62ac800080c3 0x203bc3530001 0xd34000407b8aaa))) (q (q (w 0x2062a9800080fb 0xcfa041c5c70001 0x7c400040858006 0x2460f480008117) (w 0x2049c55b0001 0x1624000409d8b82 0x2ae4ad8000814b 0x2056c3d10001)) (q (w 0x23ac00040b39762 0x2e65f48000816b 0x205fcc050001 0x314c00040c183d6) (w 0x33664980008187 0x206ac6850001 0x29c00040d78a4a 0x3662e28000814f))))) (q (q (q (q (w 0x206fcc790001 0x234000405b80b6 0x3ae3b68000811b 0x207ac2d30001) (w 0x20ec00040f98a6e 0x43e4a880008217 0x2088c6d10001 0x67c000411382ea)) (q (w 0x4663bc8000822b 0x208dc8ad0001 0xe4c000411d8f9a 0x2ee05d80008243) (w 0x2091c29f0001 0x1b400040a38146 0x4962e6800080db 0x204bc0970001))) (q (q (w 0x10c000412783de 0x34e06980008087 0x2094c2550001 0x1a400041338e06) (w 0x4d6509800080d3 0x209cc5110001 0x2c4000406380c6 0x13602680008163)) (q (w 0x15a02cc00300b1 0x297400040038006 0x25042d780ea8003 0x57c616875680af) (w 0x57a09dc05703aa 0x4ec14e813d972a 0x1ed20a0c07f0277 0x196c246829b00b2)))) (q (q (q (w 0x18e40a087a90702 0x8f444940598276 0x1dc0e4820d0e82 0x29fc08784630bb6) (w 0x3e42c6804d0162 0x16402b834f08d2 0x56424540578282 0x7ec1d884730256)) (q (w 0x166194810105fa 0x1c09dcb3f042d 0xd41b441418eae 0x47c037800d02e6) (w 0x163405880f9009a 0xc12006c0570282 0x44006403580ee 0x340348062801b))) (q (q (w 0x247a02bc05700c7 0x2ac42383691a12 0x3e42b7800d00d2 0x38c083811f0b1a) (w 0x2d6403d85ac8157 0x27cc21a8159023a 0x247c0e7823f0586 0x8241b4845f0822)) (q (w 0x1634026856f0ae2 0x41c00680f9023e 0x15c00680ab00d2 0x80c0854007800e) (w 0x1e0318006801b 0x98a026c12701d5 0x1d5a02bc0ad01da 0x4ec3b240638276)))))) (q (q (q (q (q (w 0x654038407b86b2 0x13e096804f0326 0xd644dd85af0099 0x4f4003806b0c72) (w 0x17f436c87c8809b 0x47c08b82ab04e6 0x1342c68107000e 0x240c01d850a80e3)) (q (w 0x41c09f800c8157 0x13403883590156 0x1360148060801b 0x16bc24e8a051375) (w 0x1860498075065a 0x34003801b0f51 0x3461d809e801b 0x27e04387a880e3))) (q (q (w 0xdc038c00700e2 0x1940038430806f 0xde0068071006e 0x196003815f013d) (w 0x3e408f806f04a5 0x4841044071820e 0x1c407c811f00de 0x342c6803700ca)) (q (w 0xde01f8056801b 0x3400389030f65 0x2df408440078022 0xedc17e8114801b) (w 0x36430b861d0c4a 0x6409380b5024a 0x10dc04583288023 0x15e0918027022a)))) (q (q (q (w 0x2d1a008c0630021 0xaa419582010c2e 0x49c059821d016a 0x18e0918019054a) (w 0x1234032c0bf086d 0x9c4a089fb0b5e 0x4ec3ac40718032 0x2ec038802d013f)) (q (w 0x460088063004e 0x1874312804b076d 0xa402787d4805b 0x6406c809300ea) (w 0x14f40264029824e 0xb2025c1270032 0x185c016c625018a 0xa602586530052))) (q (q (w 0x243c2d78a190395 0x49c00c811300ea 0x13431282f2809b 0xa424684bf090a) (w 0x1d9409d804b0ca6 0x9f45a340298022 0x96c154821d0e6a 0xa9404680b901ea)) (q (w 0x214c0ea85af0032 0x1ecc01487c910ba 0x4600887650276 0x18430b861d0059) (w 0x44093804b0032 0x4420e807a8053 0xec51140298052 0x7c3ac402d81ee))))) (q (q (q (q (w 0xa94186849d11e6 0xb5200fc0290022 0x4400f8ad50c16 0x440c58a228023) (w 0x34c00640118516 0x2e1c3ab400d8022 0x3940398b46803f 0x2e1c3a382bd172a)) (q (w 0x7c15586970166 0x9c008800d06da 0x2c9200fc0070246 0x4245c38767172e) (w 0x36008800d003e 0x1a411d8b790061 0x64099400d801a 0xb22008c46b004e))) (q (q (w 0xa2a00fcb6b0322 0xf401b400d801a 0x61464b4029824e 0xfc09a807700aa) (w 0x1c09380d7014a 0xde09d875e8063 0x2f2026c3910eb1 0xc9407980150256)) (q (w 0xd421b807d125a 0x75409a83230822 0x1d9a00ac2b3058e 0xb40268015011e) (w 0xc401b8cad01ea 0xcc01e82ab0136 0x2e54003813d001a 0x1d9409d8028802b)))) (q (q (q (w 0x3401980150556 0x79c03a4015827a 0xd407f402d80be 0x565bc80148063) (w 0x2bc1244033808a 0x2cfc09d834b0eb2 0x27bc068834a806f 0x57c2528b3f16d6)) (q (w 0x26c01d40338066 0x3401e82ab0642 0x360198015022e 0x85409c84c7174d) (w 0x273432f86370b5e 0xcc0068117094a 0x24408e400d802a 0xce0c18ab6802b))) (q (q (w 0x7a006c00d0515 0x13d4063401f8192 0x2c3eb403b8c1e 0x3403f4045801a) (w 0xcb401c8cda809b 0xe600380d7014a 0x17f420080790309 0xa8406a807d026a)) (q (w 0xfc02d80d7024e 0x4ec027c007007a 0x15600684fd030e 0x98466d892b1151) (w 0x1d41928529036e 0xa84016832d00ee 0xfc06b8097024e 0x2c4022858106d6))))))))) (q (q (q (q (q (q (w 0x1860068007007a 0xd7c676801f02c9 0x16f4246813104c2 0x10744a089fb1692) (w 0x2c4022858100c2 0x154026800d000e 0x38200fc00d09fa 0x8bc02040458276)) (q (w 0x49c15082ef04b6 0xd6443687bf007e 0x224067804515ae 0x3427e801f00d6) (w 0x4ac033848a803f 0x188c00082fd00b2 0x1d403b80c30c3a 0x35c06a80d9005a))) (q (q (w 0xfc00f803d024e 0x35c1968938805b 0x343ad802d00d6 0x7fc0b1824e808b) (w 0xfc00c83f91026 0x6ac2fe404d80de 0x14a45c3806f0472 0x35403a836b0fae)) (q (w 0x11401f875b003e 0x1c1508127007a 0x32c2044055801a 0x35c196805500d6) (w 0x11600680450eb6 0x114006813b0eb5 0x245402080a080ab 0xfac30280618532)))) (q (q (q (w 0x1bc032832d06ee 0x8e43ef835f0b02 0x68405887d706d6 0x10da031c00d000e) (w 0x104c05386290102 0x20c04e821b0202 0x7c072803d00c6 0x1543d4800d0342)) (q (w 0xec3df4063801a 0x1c06489c90592 0x1f7c3d48063001a 0x2c41b587d70472) (w 0x1d6c00f805500de 0x18201dc007001a 0x104238406180de 0x86c09b806702c2))) (q (q (w 0x18140948603013a 0x7c03783f900c2 0x29144374041801a 0x27a4020826d038e) (w 0x7c037806b0eb6 0xec01e8007001a 0xac4143404180aa 0x148c0b58a150f52)) (q (w 0x1bc035891502c6 0x344f483f9003e 0x18142d7822a80c3 0x7c037875b00c2) (w 0xfe400c806b0956 0x9d41ce4061801a 0xdcc0bc85630ace 0x116406d81050206))))) (q (q (q (q (w 0x16d4201860d07be 0x10ac26084270b7a 0x127c07883630066 0xdac2c089a7048e) (w 0x32c255806104da 0xec03580550082 0x1c3ad801f008a 0x160401c4033801a)) (q (w 0x3bc02d4039800e 0x3543af403b81ae 0xb401984d70006 0x11600580328083) (w 0x16043b3835f0075 0x2c4037875f01ba 0x1140168041003e 0x15a016c00d000e))) (q (q (w 0x9e013810f0092 0xd43c9805901bd 0x3c4071806d086e 0x4d201ac411003e) (w 0x1234024892f1106 0x21b40ee80368077 0x4a01bc09f10ba 0x244017811d01ca)) (q (w 0xd4239803100be 0xf4013803b006e 0xcc022802d003e 0x18ec14480208027) (w 0x2cfc18a85010792 0x6342528003139a 0xcc01680130007 0xb1c46f89aa8027)))) (q (q (q (w 0x2d240b2892f13de 0x8e42c0876706be 0x2c058836b0ebe 0xb420e8033003e) (w 0x14d2005c0070026 0x196c4f7865f01a2 0x12b405b401396d6 0x2dac59e8b490026)) (q (w 0x320a005c02d0016 0x17ec0cd81a5025e 0xfc1fc804d0032 0xa2009c01f00de) (w 0x1ac1ac80130542 0xcc005801b000a 0x2c0358903001a 0x2e07d8005801a))) (q (q (w 0x1f7c2668a790f51 0x1f5c4fd848d0536 0x3400380050222 0x4c1c0804e8027) (w 0x13fa009c00d030e 0x6600680050876 0x4340738c9d06f5 0x3fc08c832d125a)) (q (w 0x12342d780650236 0x2643df88f310a6 0xd7c3d480e50146 0x1f5c2c080190fbe) (w 0x1c00680050222 0x8d200cc013007a 0xc94061812f01fa 0x33407481fb086a)))))) (q (q (q (q (w 0xfc078841108be 0x1c002801106d6 0x8637d8004803f 0xe400280110045) (w 0x46009801f0042 0x254135805d1109 0x63443083150a02 0x4600c8011094a)) (q (w 0x10d400080150649 0x117c06680e903f6 0x1a41b580f10822 0x12000c007000a) (w 0x77400e40158046 0x2e005837b18ea 0x1a6c00580250109 0x841af877d0dd6))) (q (q (w 0x400a858107c6 0x2d24034841d007a 0x440098005000e 0x600c80110006) (w 0x4d408e80c3119d 0x14000834f08d2 0x280c2194003807a 0x754048808b0652)) (q (w 0x1400084690006 0x4006806a8003 0x87a005c4170007 0x49c023802b001e) (w 0x10a007c005000e 0xed41aa818500a6 0x400380050752 0x9741d580508023)))) (q (q (q (w 0x400380ed06aa 0x12c0608016800f 0x17fc0378011000e 0x3c19280a900b6) (w 0x49c15080d70016 0x1e000803f007a 0x35c05182450649 0x1c002803d0542)) (q (w 0xe1ac8002800f 0x25c16c4007800e 0x3600687a88017 0x39c15e80030015) (w 0x160028007001a 0x16a005c001010d 0x1bc00080d70152 0x6c00380090016))) (q (w 0x18001000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h26 h27 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h95 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475552 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4106,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z948 84),Z2059,(R u120 Z2909 120)⟩,⟨(R u71 Z331 71),(R u71 Z1174 71),(R u101 Z2307 101),Z3300⟩,⟨Z557,Z1562,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨Z768,Z1845,(R u60 Z2655 60),Z3971⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u84 Z1020 84) u92 92),Z2126,(R u121 Z2941 121)⟩,⟨(R u71 Z367 71),(R u120 (R u84 Z1221 84) 120),(R u62 Z2343 62),Z3382⟩,⟨(R Z625 u5 5),(R (R Z1657 u92 92) u95 95),Z2484,Z3817⟩,⟨Z791,(R u37 Z1885 37),(R u37 Z2712 37),Z4011⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1072 u69 69),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3116 57)⟩,⟨Z444,(R u121 Z1280 121),(R Z2378 u126 126),Z3472⟩,⟨(R (R Z673 u30 30) u142 142),Z1749,(R u121 Z2532 121),Z3916⟩,⟨Z811,(R u37 Z1910 37),(R u120 Z2780 120),Z4052⟩⟩,⟨⟨Z290,(R Z1127 u94 94),Z2254,Z3211⟩,⟨(R (R Z514 u3 3) u27 27),Z1447,Z2412,Z3609⟩,⟨(R u7 Z720 7),(R (R Z1787 u3 3) u33 33),Z2594,Z3949⟩,⟨Z883,(R u37 (R u7 Z1974 7) 37),(R u120 Z2839 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4113,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨(R u7 Z337 7),Z1196,(R u101 Z2317 101),Z3318⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1574 u27 27),Z2465,Z3742⟩,⟨Z772,Z1855,(R u84 Z2677 84),Z3975⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1046 u5 5),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨Z386,(R u84 Z1225 84),Z2347,Z3388⟩,⟨Z631,(R u101 (R u65 Z1703 65) 101),Z2488,Z3824⟩,⟨Z797,(R u101 Z1891 101),(R u101 Z2742 101),(R Z4035 u27 27)⟩⟩,⟨⟨Z182,Z1083,Z2201,(R u57 Z3124 57)⟩,⟨(R u26 Z452 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2383,Z3500⟩,⟨Z693,Z1753,Z2560,Z3924⟩,⟨(R u65 Z840 65),(R u101 Z1933 101),(R u120 Z2792 120),Z4056⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1135 7),Z2262,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z523,(R (R Z1472 u30 30) u157 157),Z2420,Z3632⟩,⟨(R u71 Z733 71),Z1813,(R (R Z2619 u59 59) u179 179),Z3953⟩,⟨(R u84 Z894 84),(R u101 (R u71 Z2000 71) 101),Z2858,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1000 84),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨(R u7 Z342 7),(R u84 Z1209 84),(R u62 Z2332 62),Z3324⟩,⟨(R (R Z593 u74 74) u92 92),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2472,Z3752⟩,⟨Z776,Z1867,(R u120 Z2685 120),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1053,(R Z2164 u122 122),(R u121 Z3039 121)⟩,⟨(R u1 Z395 1),Z1235,Z2356,Z3424⟩,⟨Z638,Z1724,(R u57 Z2499 57),Z3868⟩,⟨Z801,(R u101 Z1898 101),(R u62 Z2758 62),(R Z4040 u27 27)⟩⟩,⟨⟨(R u84 Z186 84),Z1103,Z2218,(R u121 Z3149 121)⟩,⟨(R u26 Z457 26),Z1381,Z2392,Z3524⟩,⟨(R Z702 u94 94),Z1757,(R (R Z2567 u58 58) u178 178),Z3938⟩,⟨(R u65 Z856 65),(R u101 Z1938 101),Z2806,Z4060⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1145 7),(R Z2273 u124 124),Z3258⟩,⟨Z531,(R (R Z1495 u94 94) u95 95),Z2432,Z3645⟩,⟨(R u71 Z746 71),Z1819,Z2642,Z3961⟩,⟨(R u84 Z906 84),(R Z2034 u56 56),(R u120 Z2892 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4121,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1009 84),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨(R u71 Z362 71),(R u120 (R u84 Z1215 84) 120),(R u62 Z2339 62),Z3352⟩,⟨(R Z597 u92 92),(R (R (R Z1653 u92 92) u94 94) u95 95),Z2479,Z3757⟩,⟨Z785,(R u37 Z1873 37),Z2700,Z4007⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1060,(R (R Z2169 u74 74) u122 122),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u1 Z402 1),(R u121 Z1274 121),Z2368,Z3443⟩,⟨Z652,Z1729,(R u121 Z2519 121),(R Z3906 u27 27)⟩,⟨Z805,Z1905,(R u62 Z2771 62),(R Z4044 u27 27)⟩⟩,⟨⟨Z284,(R Z1123 u94 94),Z2222,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z462,(R (R Z1390 u92 92) u95 95),Z2406,Z3548⟩,⟨(R u7 Z710 7),Z1762,(R Z2589 u122 122),Z3944⟩,⟨Z871,Z1958,(R Z2830 u56 56),Z4068⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1158 71),(R u37 Z2278 37),(R Z3262 u95 95)⟩,⟨Z544,(R Z1499 u95 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z759,(R (R Z1840 u44 44) u164 164),Z2646,Z3967⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u120 Z2054 120),(R u120 Z2904 120),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4107,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z950 84),Z2064,(R u120 Z2910 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1177 u95 95),(R u101 Z2310 101),(R u120 Z3310 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1563,Z2462,Z3697⟩,⟨Z769,Z1846,(R u60 Z2661 60),Z3972⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1021 84) u92 92),Z2135,(R u121 Z2942 121)⟩,⟨(R u71 Z368 71),Z1222,Z2344,Z3384⟩,⟨Z626,(R (R Z1658 u92 92) u94 94),Z2485,Z3820⟩,⟨Z794,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2716 37),Z4012⟩⟩,⟨⟨Z178,(R Z1075 u69 69),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u26 Z446 26),(R Z1282 u90 90),(R Z2380 u126 126),Z3488⟩,⟨Z680,Z1750,Z2541,Z3919⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),(R u120 Z2783 120),Z4053⟩⟩,⟨⟨Z292,(R Z1128 u94 94),Z2256,Z3227⟩,⟨(R (R Z519 u3 3) u27 27),(R (R Z1468 u30 30) u157 157),Z2414,Z3610⟩,⟨(R u7 Z722 7),(R (R Z1788 u3 3) u33 33),(R (R Z2615 u59 59) u179 179),Z3950⟩,⟨(R u26 Z884 26),(R u101 (R u71 Z1988 71) 101),(R u120 Z2841 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨(R u7 Z339 7),(R (R Z1204 u20 20) u56 56),Z2325,Z3319⟩,⟨Z577,(R Z1579 u27 27),Z2467,Z3745⟩,⟨Z773,Z1858,(R u120 Z2679 120),Z3979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1049 u5 5),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z387,(R u120 (R u84 Z1226 84) 120),(R u62 Z2348 62),Z3390⟩,⟨Z632,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3825⟩,⟨Z798,(R u101 Z1892 101),(R u101 Z2746 101),(R Z4037 u27 27)⟩⟩,⟨⟨(R u84 Z183 84),Z1089,Z2203,(R u121 Z3142 121)⟩,⟨Z453,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2385,Z3501⟩,⟨(R (R Z699 u74 74) u94 94),Z1754,(R (R Z2562 u58 58) u178 178),Z3926⟩,⟨(R u65 Z843 65),(R u101 Z1934 101),(R u120 Z2795 120),Z4057⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1137 7),Z2264,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z525,Z1490,Z2424,Z3635⟩,⟨(R u71 Z736 71),Z1814,(R (R Z2620 u59 59) u179 179),Z3954⟩,⟨Z897,Z2011,(R u120 Z2887 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1002 84),(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u7 Z343 7),Z1210,Z2333,Z3325⟩,⟨(R Z594 u74 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2475,Z3753⟩,⟨Z777,Z1868,(R u120 (R u84 Z2686 84) 120),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,(R (R Z2166 u74 74) u122 122),(R u121 Z3040 121)⟩,⟨(R u1 Z396 1),(R u57 (R u26 Z1242 26) 57),Z2359,Z3425⟩,⟨Z641,Z1726,(R u57 Z2503 57),Z3896⟩,⟨Z802,(R u101 Z1899 101),Z2760,(R Z4041 u27 27)⟩⟩,⟨⟨(R u84 Z187 84),Z1108,Z2219,(R u121 Z3150 121)⟩,⟨Z458,Z1387,Z2394,Z3525⟩,⟨(R (R Z703 u74 74) u94 94),Z1758,Z2573,Z3939⟩,⟨Z859,(R u101 Z1939 101),Z2817,Z4064⟩⟩,⟨⟨(R u7 Z316 7),(R u7 Z1146 7),(R Z2274 u124 124),(R Z3259 u95 95)⟩,⟨Z535,(R (R Z1496 u94 94) u95 95),Z2435,Z3661⟩,⟨(R u71 Z749 71),Z1822,Z2643,(R Z3963 u27 27)⟩,⟨Z909,(R u120 Z2049 120),(R u120 Z2899 120),Z4090⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,(R (R u84 Z1017 84) u92 92),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨(R u71 Z364 71),(R u120 Z1217 120),Z2340,Z3353⟩,⟨(R (R Z598 u74 74) u92 92),(R (R (R Z1654 u92 92) u94 94) u95 95),Z2480,Z3773⟩,⟨Z787,(R u37 Z1875 37),(R u37 Z2703 37),Z4008⟩⟩,⟨⟨⟨Z156,Z4153,Z156,Z156⟩,Z1064,Z2170,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u65 Z424 65),(R u121 Z1276 121),Z2370,Z3445⟩,⟨Z653,(R Z1734 u33 33),(R u121 Z2523 121),Z3908⟩,⟨Z806,(R u37 Z1906 37),Z2772,(R Z4045 u27 27)⟩⟩,⟨⟨Z285,(R Z1124 u94 94),Z2250,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z493,(R Z1391 u92 92),Z2408,Z3550⟩,⟨(R u7 Z713 7),Z1763,(R Z2591 u122 122),Z3945⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1962 7) 37),(R u120 Z2833 120),Z4069⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1161 71),(R u37 Z2281 37),(R Z3263 u95 95)⟩,⟨Z546,Z1555,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨Z761,(R (R Z1842 u44 44) u164 164),Z2647,Z3968⟩,⟨(R u84 Z944 84),Z2055,(R u120 Z2906 120),Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4108,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z952 84),(R u57 Z2067 57),(R u120 Z2911 120)⟩,⟨Z334,Z1182,(R u101 Z2311 101),(R (R Z3313 u124 124) u126 126)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1568,Z2463,Z3701⟩,⟨Z770,Z1848,(R u120 Z2674 120),Z3973⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1022 84) u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨(R u71 Z369 71),(R u120 Z1223 120),(R u62 Z2345 62),Z3385⟩,⟨Z628,(R u101 (R u65 Z1692 65) 101),Z2486,Z3821⟩,⟨Z795,(R u101 Z1889 101),(R u101 Z2729 101),Z4016⟩⟩,⟨⟨(R u84 Z179 84),Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z447,(R u26 Z1296 26),(R Z2381 u126 126),Z3491⟩,⟨Z682,Z1751,Z2548,Z3920⟩,⟨(R u1 Z817 1),(R u37 Z1913 37),Z2786,Z4054⟩⟩,⟨⟨Z293,Z1129,Z2258,Z3231⟩,⟨Z520,(R (R Z1469 u30 30) u157 157),Z2415,Z3612⟩,⟨(R u7 Z723 7),(R (R Z1791 u3 3) u33 33),(R (R Z2616 u59 59) u179 179),Z3951⟩,⟨(R Z887 u20 20),(R u101 (R u71 Z1997 71) 101),Z2843,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z997 84),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨(R u7 Z340 7),(R (R Z1205 u20 20) u56 56),Z2329,Z3321⟩,⟨Z579,Z1606,Z2468,Z3746⟩,⟨Z774,Z1865,(R u120 (R u84 Z2680 84) 120),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1050,Z2145,(R u121 Z3037 121)⟩,⟨(R u1 Z389 1),(R u120 (R u84 Z1227 84) 120),(R u62 Z2349 62),Z3412⟩,⟨Z635,Z1712,(R u57 Z2493 57),Z3854⟩,⟨Z799,(R u101 Z1895 101),Z2748,(R Z4038 u27 27)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1097 u30 30) u150 150),Z2214,(R u121 Z3143 121)⟩,⟨(R u26 Z454 26),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2388,Z3505⟩,⟨(R Z700 u74 74),Z1755,(R (R Z2563 u58 58) u178 178),Z3928⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),Z2798,Z4058⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1139 7),Z2267,Z3239⟩,⟨Z526,Z1493,Z2427,Z3641⟩,⟨(R u71 Z740 71),Z1817,Z2639,Z3955⟩,⟨(R u84 Z902 84),Z2022,(R u120 Z2888 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1006 84),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨(R u7 Z344 7),(R u120 Z1212 120),(R u62 Z2335 62),Z3327⟩,⟨(R (R Z595 u74 74) u92 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2476,Z3754⟩,⟨Z778,Z1869,(R u84 Z2689 84),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,(R (R Z2167 u74 74) u122 122),(R u121 Z3041 121)⟩,⟨(R u1 Z398 1),(R u57 (R u26 Z1244 26) 57),Z2362,Z3427⟩,⟨Z644,Z1727,(R Z2511 u33 33),Z3898⟩,⟨Z803,(R u101 Z1901 101),(R u62 Z2762 62),(R Z4042 u27 27)⟩⟩,⟨⟨Z189,Z1109,Z2220,(R u62 Z3166 62)⟩,⟨(R u26 Z459 26),(R (R Z1388 u92 92) u95 95),Z2401,Z3545⟩,⟨(R (R Z704 u74 74) u94 94),Z1760,Z2586,Z3941⟩,⟨Z864,(R u101 Z1940 101),Z2824,Z4066⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1148 7),(R Z2275 u124 124),(R Z3260 u95 95)⟩,⟨Z538,(R (R Z1497 u94 94) u95 95),Z2437,Z3663⟩,⟨(R Z754 u95 95),Z1831,Z2644,Z3964⟩,⟨(R Z915 u90 90),(R u120 Z2051 120),(R u120 Z2902 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4123,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u84 Z1018 84) u92 92),Z2117,(R u121 Z2939 121)⟩,⟨(R u71 Z365 71),(R u84 Z1219 84),(R u62 Z2341 62),Z3359⟩,⟨Z599,(R (R (R Z1655 u92 92) u94 94) u95 95),Z2482,Z3810⟩,⟨Z788,(R u37 Z1879 37),(R u37 Z2706 37),Z4009⟩⟩,⟨⟨⟨Z159,Z4157,Z159,Z159⟩,Z1067,Z2183,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z436 u74 74),(R u121 Z1277 121),Z2373,Z3449⟩,⟨Z659,(R Z1735 u33 33),(R u121 Z2525 121),Z3910⟩,⟨Z808,(R u37 Z1907 37),(R u62 Z2773 62),(R Z4049 u27 27)⟩⟩,⟨⟨Z287,Z1125,Z2251,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z497,(R (R Z1392 u92 92) u95 95),Z2409,Z3551⟩,⟨(R u7 Z714 7),Z1765,(R Z2592 u122 122),Z3947⟩,⟨(R u26 Z881 26),(R u37 (R u7 Z1971 7) 37),(R u120 Z2834 120),Z4070⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1167 71),(R u37 Z2285 37),(R u120 Z3298 120)⟩,⟨Z547,Z1556,(R (R Z2459 u64 64) u176 176),Z3670⟩,⟨Z762,(R (R Z1843 u44 44) u164 164),(R u60 Z2649 60),Z3969⟩,⟨(R u84 Z945 84),(R u120 Z2056 120),(R u120 Z2907 120),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4109,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨(R u7 Z336 7),Z1184,(R u101 Z2313 101),Z3317⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1569,Z2464,Z3703⟩,⟨Z771,Z1849,Z2676,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u71 Z370 71),(R u120 Z1224 120),(R u62 Z2346 62),Z3386⟩,⟨Z629,(R u101 (R u65 Z1698 65) 101),Z2487,Z3823⟩,⟨Z796,(R u101 Z1890 101),(R u101 Z2736 101),(R Z4034 u27 27)⟩⟩,⟨⟨(R u84 Z181 84),Z1080,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3123 57)⟩,⟨(R u26 Z450 26),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2382,Z3495⟩,⟨Z687,Z1752,Z2554,Z3922⟩,⟨(R u1 Z821 1),(R u101 Z1932 101),(R u120 Z2791 120),Z4055⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1132 7),Z2260,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z522,(R (R Z1470 u30 30) u157 157),Z2418,Z3613⟩,⟨(R u7 Z725 7),Z1799,(R (R Z2618 u59 59) u179 179),Z3952⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z1999 71) 101),Z2850,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z999 84),(R Z2086 u33 33),(R u57 Z2927 57)⟩,⟨(R u7 Z341 7),(R Z1206 u56 56),Z2330,Z3322⟩,⟨Z581,Z1614,Z2470,Z3749⟩,⟨Z775,Z1866,(R u84 Z2683 84),Z4001⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4141,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1051,Z2154,(R u121 Z3038 121)⟩,⟨(R u1 Z392 1),(R u120 Z1228 120),Z2351,Z3415⟩,⟨Z637,Z1723,(R u57 Z2497 57),Z3866⟩,⟨Z800,(R u101 Z1896 101),Z2753,(R Z4039 u27 27)⟩⟩,⟨⟨Z185,(R (R Z1102 u30 30) u150 150),Z2217,(R u121 Z3144 121)⟩,⟨(R u26 Z456 26),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2389,Z3506⟩,⟨(R (R Z701 u74 74) u94 94),Z1756,(R (R Z2565 u58 58) u178 178),Z3930⟩,⟨(R u65 Z851 65),(R u101 Z1937 101),(R Z2804 u126 126),Z4059⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1143 7),(R Z2270 u124 124),Z3245⟩,⟨Z529,(R (R Z1494 u94 94) u95 95),Z2430,Z3644⟩,⟨(R u71 Z742 71),Z1818,Z2641,Z3959⟩,⟨(R u84 Z903 84),Z2029,(R u120 Z2890 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4120,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1008 84),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨(R Z360 u136 136),(R u84 Z1213 84),Z2336,Z3328⟩,⟨(R (R Z596 u74 74) u92 92),Z1652,Z2477,Z3756⟩,⟨Z780,Z1870,(R u120 (R u84 Z2692 84) 120),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,(R (R Z2168 u74 74) u122 122),Z3105⟩,⟨(R u1 Z401 1),(R u57 (R u26 Z1245 26) 57),Z2366,Z3430⟩,⟨(R Z647 u69 69),Z1728,(R u121 Z2516 121),Z3902⟩,⟨Z804,(R u101 (R Z1904 u69 69) 101),(R u62 Z2770 62),(R Z4043 u27 27)⟩⟩,⟨⟨(R Z272 u5 5),Z1112,Z2221,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u26 Z460 26),(R (R Z1389 u92 92) u95 95),Z2404,Z3547⟩,⟨(R u7 Z707 7),Z1761,(R Z2588 u122 122),(R Z3943 u27 27)⟩,⟨(R u26 Z869 26),Z1957,(R Z2829 u56 56),Z4067⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1149 7),Z2276,(R Z3261 u95 95)⟩,⟨Z541,(R Z1498 u94 94),Z2439,Z3665⟩,⟨Z758,(R (R Z1839 u44 44) u164 164),Z2645,Z3965⟩,⟨Z917,(R u120 Z2053 120),(R u120 Z2903 120),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1019 84),Z2124,(R u121 Z2940 121)⟩,⟨(R u71 Z366 71),(R u84 Z1220 84),Z2342,Z3375⟩,⟨(R Z621 u5 5),(R (R Z1656 u94 94) u95 95),Z2483,Z3813⟩,⟨Z790,(R u37 Z1880 37),(R u37 Z2710 37),Z4010⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4161,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1070 u69 69),Z2188,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u26 Z443 26),(R u121 Z1279 121),(R Z2376 u126 126),Z3469⟩,⟨Z665,(R Z1737 u33 33),(R u121 Z2529 121),Z3914⟩,⟨Z809,(R u37 Z1908 37),(R Z2776 u56 56),Z4050⟩⟩,⟨⟨Z289,(R Z1126 u94 94),Z2253,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z500,(R Z1393 u95 95),Z2411,Z3608⟩,⟨(R u7 Z716 7),Z1773,(R Z2593 u122 122),Z3948⟩,⟨(R u26 Z882 26),(R u37 (R u7 Z1973 7) 37),(R u120 Z2837 120),Z4071⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1171 71),(R u101 Z2304 101),(R u120 Z3299 120)⟩,⟨Z551,Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z764,(R (R Z1844 u44 44) u164 164),Z2650,Z3970⟩,⟨(R u84 Z947 84),(R u120 Z2057 120),(R u120 Z2908 120),Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
