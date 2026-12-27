import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (lf 11208532131) (lf 40136939708425) (lf 131407143526599)) (node (node (lf 3288604689) (lf 3408225) (lf 3288604689) (lf 3288604689)) (lf 7315234829) (lf 14698569875) (lf 15906480301)) (node (node (lf 118208171548823) (lf 138550008840236) (lf 118208171548823) (lf 118208171548823)) (lf 30239992635415) (lf 8255168603) (lf 7986667575)) (node (lf 8117288054694580748428) (lf 106115691405471) (lf 1144037465621479582) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3326269) (lf 10000343173) (lf 10000343173)) (lf 15369347237) (lf 8560262142083443753096) (lf 15638257865)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 990909030104334484) (lf 16040911023)) (node (node (lf 31338296188937) (lf 139650191573046) (lf 31338296188937) (lf 31338296188937)) (lf 855784546461073558) (lf 53332555767885) (lf 8389615707)) (node (lf 12819112095) (lf 9371806279240076607646) (lf 123709622460577) (lf 3293443))) (node (node (node (lf 84122371432581) (lf 3195211) (lf 84122371432581) (lf 84122371432581)) (lf 1035927981531652258) (lf 14832738501) (lf 7449960547)) (node (node (lf 15944596496389) (lf 3187075) (lf 15944596496389) (lf 15944596496389)) (lf 11879702701) (lf 999917328870719638) (lf 1153052362330144944)) (node (node (lf 972865490711134344) (lf 138551887888456) (lf 972865490711134344) (lf 972865490711134344)) (lf 1126002723126591642) (lf 123709890928845) (lf 8389501021)) (node (lf 53330676293661) (lf 55531042054213) (lf 15772475619) (lf 3326223))) (node (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (lf 102815948431523) (lf 123709085524113) (lf 68726792429613)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 136903762026649) (lf 2056419)) (node (lf 837756402579759250) (lf 35738356244535) (lf 53332690034719) (lf 141304358887647)) (node (lf 106113677893777) (lf 1026937276964864197) (lf 1062977070778040516) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (lf 12013854883) (lf 12101532526851584983048) (lf 1044962122311188646)) (node (node (lf 9731940489) (lf 3539297) (lf 9731940489) (lf 9731940489)) (lf 792728653582860428) (lf 1531274456545771588) (lf 139104127393965)) (node (node (lf 118209782145171) (lf 1638472) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730989123407855638) (lf 16846135515) (lf 206716307161144)) (node (lf 990879889489035404) (lf 140200686117047) (lf 53332690051105) (lf 17249050817))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (lf 30239724199971) (lf 1925325) (lf 16712016101)) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 12618104422856248672326) (lf 1144045712696983726)) (node (node (lf 10330428900450345598984) (lf 125356808634426) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524816023577) (lf 68725987057693) (lf 8523833403)) (node (lf 14966579355) (lf 4362543137) (lf 9445746397716005191840) (lf 3449251))) (node (node (node (lf 13490004101) (lf 3342667) (lf 13490004101) (lf 13490004101)) (lf 11879637129) (lf 14832738445) (lf 16040960235)) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1450159) (lf 119311441764505) (lf 1153051262549885104)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389140539) (lf 123709890863261) (lf 140754468946140)) (node (lf 53330676293649) (lf 55531042021381) (lf 1876069) (lf 3195157))) (node (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167055019) (lf 1728595) (lf 13429788191944845393964)) (node (node (lf 47830836387863) (lf 136349643374616) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 136903761928345) (lf 1859763)) (node (lf 1286173) (lf 69823350956087) (lf 69825364451415) (lf 1153061709118554302)) (node (lf 123705863905425) (lf 1026937276964839556) (lf 1062975421309026468) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 114912455614601) (lf 66527500755045)) (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 119311307530437) (lf 69826438324271)) (node (node (lf 963870386419851410) (lf 1867876) (lf 963870386419851410) (lf 963870386419851410)) (lf 105015642841255) (lf 14967070875) (lf 140754200363224)) (node (lf 6375612447) (lf 105015911309471) (lf 1585320401457348640) (lf 9482770506747171569856))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (lf 1324114368627269666) (lf 5436448837) (lf 16712016101)) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 122610110882003) (lf 17248936169)) (node (node (lf 88520954929289) (lf 117660629778496) (lf 88520954929289) (lf 88520954929289)) (lf 105015911276715) (lf 105180088500219139439820828) (lf 16980598971)) (node (lf 8191210140627843104918) (lf 106115624206496) (lf 1859683) (lf 3211529))) (node (node (node (lf 13490135177) (lf 3277139) (lf 13490135177) (lf 13490135177)) (lf 1044931881714614408) (lf 53331750395921) (lf 16040943787)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 136903762043081) (lf 974899)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 4362444829) (lf 139103053717661) (lf 69827243663455)) (node (lf 106113677910173) (lf 125907840344261) (lf 13134568226422340206660) (lf 3211543))) (node (node (node (lf 1302673) (lf 3195229) (lf 1302673) (lf 1302673)) (lf 1053944579064430763) (lf 6107619411) (lf 139104127639781)) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 9150562459341049888920) (lf 8121147495)) (node (lf 6241361941) (lf 34638576148511) (lf 140202833862875) (lf 141304359002361)) (node (lf 8265006124671624741008) (lf 179227241021511) (lf 61029942616135) (lf 3326241)))) (node (node (node (node (lf 4630618117) (lf 3195197) (lf 4630618117) (lf 4630618117)) (lf 10773348923200854310916) (lf 7969930299079227113608) (lf 15638257893)) (node (node (lf 14027071633) (lf 3457383) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 119311307415701) (lf 16040943847)) (node (node (lf 31338296188951) (lf 2080894) (lf 31338296188951) (lf 31338296188951)) (lf 104465887019174) (lf 68725987057755) (lf 140754200363224)) (node (lf 6375858207) (lf 140200551833775) (lf 123710025212065) (lf 3227907))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 40133852209157) (lf 40133852209157)) (lf 12282355879) (lf 7315628109) (lf 1908937)) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622125) (lf 999917878962176198) (lf 15906513073)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (lf 855786745484361882) (lf 123709890977949) (lf 16846250171)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 7181492323) (lf 3211535))) (node (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 15101206733) (lf 68726792478821)) (node (node (lf 117108525670533) (lf 3539327) (lf 117108525670533) (lf 117108525670533)) (lf 1581233) (lf 136904298930389) (lf 811091)) (node (node (lf 102815008776339) (lf 138553766936676) (lf 102815008776339) (lf 102815008776339)) (lf 1423172670513840156) (lf 9298167940976811278492) (lf 14093884496544902529086)) (node (lf 123708011454623) (lf 125907571875973) (lf 13134568226422339960868) (lf 3375385))) (node (node (node (lf 1187857) (lf 3211615) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 14698586323) (lf 15906676941)) (node (node (lf 87421443301523) (lf 109962706092076) (lf 87421443301523) (lf 87421443301523)) (lf 34638441930791) (lf 6376104027) (lf 8523800663)) (node (lf 121506840682651) (lf 69823216672815) (lf 140202699612375) (lf 17249067257)) (node (lf 6644080675) (lf 15436677319) (lf 108203214782563847118798886) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (lf 11476967587) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 5436088337) (lf 3440993) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 1744981) (lf 139104127590605)) (node (node (lf 118209782161559) (lf 1490998) (lf 118209782161559) (lf 118209782161559)) (lf 34638307581975) (lf 104576584825608357357961242) (lf 2039929)) (node (lf 990879889489084564) (lf 140200686117051) (lf 1144037465621446814) (lf 17249050873))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (lf 15369281669) (lf 876635) (lf 1908967)) (node (node (lf 3422724115) (lf 3211631) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 990910679573102740) (lf 17114718383)) (node (node (lf 10330320810210796666888) (lf 105565599039546) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953558553) (lf 68725987057749) (lf 8389615675)) (node (lf 14966595743) (lf 1581121) (lf 141302345441441) (lf 3326211))) (node (node (node (lf 9731907717) (lf 3244363) (lf 9731907717) (lf 9731907717)) (lf 11879637157) (lf 15906480325) (lf 8255299691)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783085) (lf 123709622509781) (lf 1071986469257216176)) (node (node (lf 972865490711117960) (lf 139651399532616) (lf 972865490711117960) (lf 972865490711117960)) (lf 9224227823600260169882) (lf 139103322218709) (lf 1711436586065690716)) (node (lf 35736342700049) (lf 46734143692805) (lf 15504007331) (lf 3440913))) (node (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 14027399313) (lf 59930162339885)) (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 136904298930377) (lf 2056403)) (node (lf 981871590655615122) (lf 69823350956091) (lf 69825498701911) (lf 141304358887615)) (node (lf 123705863938193) (lf 954875284611965060) (lf 1062977070778040484) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (lf 15235080355) (lf 12101532530700077023240) (lf 1071984270166769830)) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907620) (lf 1531274456545771540) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 1736788) (lf 118209782210711) (lf 118209782210711)) (lf 93696104703966975552176150) (lf 14832853147) (lf 1693419988264484920)) (node (lf 1302559) (lf 140200686117039) (lf 53332689952801) (lf 17249018081))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 1925339) (lf 15638241481)) (node (node (lf 82814444134824463330082835) (lf 3342703) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 12618104422856248672278) (lf 17248936173)) (node (node (lf 10330428900450345582600) (lf 138550948364346) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1531963) (lf 68725718556749) (lf 17114833147)) (node (lf 12819095703) (lf 11806208975238511067168) (lf 9445746397716005126304) (lf 3514795))) (node (node (node (lf 10268844169) (lf 3178833) (lf 10268844169) (lf 10268844169)) (lf 15637815461) (lf 8707854109071898083468) (lf 15906726115)) (node (node (lf 10182981046450943836164) (lf 3441021) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12953460909) (lf 123709622509769) (lf 1007735)) (node (node (lf 10404369013426501156891) (lf 138552693194836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3959791645) (lf 139103322218653) (lf 139105000063196)) (node (lf 87045020344130017658339344) (lf 11953868503918762827780) (lf 57731139264581) (lf 3227925))) (node (node (node (lf 253969) (lf 3539287) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 5839167571) (lf 15906726117)) (node (node (lf 47832447000599) (lf 138548666662936) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 9150593986187843240136) (lf 1728691)) (node (lf 2214830107) (lf 69823350956079) (lf 69825364418591) (lf 1153061709118423230)) (node (lf 123708011454617) (lf 1630279) (lf 1062977070777794724) (lf 3440927)))) (node (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 128107668906183) (lf 57731273498697)) (node (node (lf 11879456905) (lf 3506533) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 121510330785989) (lf 69826438291503)) (node (node (lf 1253401) (lf 1884262) (lf 1253401) (lf 1253401)) (lf 100617327796375) (lf 9224371956933029675162) (lf 17181909224)) (node (lf 2080595991) (lf 140200551866551) (lf 1585320401457250336) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419427) (lf 6241787981) (lf 15638241481)) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 122610110881943) (lf 17248936113)) (node (node (lf 119307817394327) (lf 125357211287616) (lf 119307817394327) (lf 119307817394327)) (lf 105015911276699) (lf 105181121517887267174711324) (lf 17114816747)) (node (lf 1318945) (lf 140750441922736) (lf 6913040483) (lf 3326217))) (node (node (node (lf 900803498022609028) (lf 3342675) (lf 900803498022609028) (lf 900803498022609028)) (lf 127554490237064) (lf 53331750363153) (lf 15772442795)) (node (node (lf 86321931657349) (lf 3408255) (lf 86321931657349) (lf 86321931657349)) (lf 12953460909) (lf 119311441666201) (lf 1007715)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 8389140525) (lf 139103053652125) (lf 69827243663423)) (node (lf 123705863954589) (lf 112713432342661) (lf 13134568226422340206628) (lf 3227927))) (node (node (node (lf 1433745) (lf 3244381) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 5839151123) (lf 130307900350637)) (node (node (lf 10256632915856673923090) (lf 1409068) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 837769598262853778) (lf 9150593986187843141784) (lf 8121147479)) (node (lf 85837127537679366701088780) (lf 69823216705591) (lf 140202833862871) (lf 17249067261)) (node (lf 1335331) (lf 179227241136199) (lf 61029808365639) (lf 3178789)))) (node (node (node (node (lf 2483200005) (lf 3244349) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 14027202705) (lf 3506535) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 990910679573217476) (lf 17114718443)) (node (node (lf 31337759301641) (lf 105565330604086) (lf 31337759301641) (lf 31337759301641)) (lf 104465887019158) (lf 53332555816989) (lf 2056315)) (node (lf 86441664369572614550798358) (lf 140200551833759) (lf 141302345490641) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (lf 15503581351) (lf 14027432133) (lf 16712016073)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 999917878962176150) (lf 17248886993)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1126004372998078634) (lf 139103053766869) (lf 16846119099)) (node (lf 35736342732825) (lf 140750441808032) (lf 15504023779) (lf 3244303))) (node (node (node (lf 95118293082253) (lf 3473749) (lf 95118293082253) (lf 95118293082253)) (lf 10994736874783114616866) (lf 123709085556881) (lf 59930565189677)) (node (node (lf 702645114753925252) (lf 85772107743256) (lf 702645114753925252) (lf 702645114753925252)) (lf 1450129) (lf 123709622493337) (lf 811059)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 1423205656265441308) (lf 1826911) (lf 14093884496544902398014)) (node (lf 88521223381137) (lf 125908377247941) (lf 130307497681093) (lf 3408153))) (node (node (node (lf 2214731785) (lf 3318163) (lf 2214731785) (lf 2214731785)) (lf 7315267629) (lf 14295916691) (lf 15906676909)) (node (node (lf 100615582834835) (lf 116559775957036) (lf 100615582834835) (lf 100615582834835)) (lf 34638441930775) (lf 6241869907) (lf 8523800631)) (node (lf 121506572230797) (lf 69823216672799) (lf 140202699612319) (lf 141304358969569)) (node (lf 2886000675) (lf 15436792007) (lf 108203214755541699262988326) (lf 3326245))))) (node (node (node (node (node (lf 286739) (lf 3326251) (lf 286739) (lf 286739)) (lf 12013838499) (lf 12101532530700077023300) (lf 1071984270166999238)) (node (node (lf 5436219409) (lf 3490145) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 100615985488019) (lf 1523770) (lf 100615985488019) (lf 100615985488019)) (lf 93694038668630720082395158) (lf 14967087323) (lf 206716307161192)) (node (lf 990879889489084556) (lf 106115691372719) (lf 1144036915530088606) (lf 141304224751841))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 181426532859980) (lf 16712016103)) (node (node (lf 5570207763) (lf 3244399) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 1761367) (lf 140203773485287)) (node (node (lf 10330428900450345598996) (lf 116560715481146) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524816023607) (lf 53332555767837) (lf 8523833451)) (node (lf 10671579287) (lf 4362592313) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 10268778629) (lf 3260747) (lf 10268778629) (lf 10268778629)) (lf 11208532105) (lf 13758931085) (lf 7449960491)) (node (node (lf 46730922074117) (lf 3375485) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 119311441764553) (lf 1153052362329948336)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 4362559533) (lf 123709890928797) (lf 1153060609606910172)) (node (lf 53328528744465) (lf 55530236715013) (lf 15772442787) (lf 3490065))) (node (node (node (lf 918820095555379332) (lf 3424599) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167038635) (lf 15101206673) (lf 68726792233005)) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 123709622395033) (lf 2056371)) (node (lf 981886983952629915) (lf 35738356211759) (lf 53332690001951) (lf 140203773386943)) (node (lf 123708011454621) (lf 1026932878649892996) (lf 8707908163813707907236) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3309875) (lf 1335443) (lf 1335443)) (lf 12013887651) (lf 12101532530700077006856) (lf 1071983720075411622)) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (lf 8707655931444491223180) (lf 1531270608053633044) (lf 1957999)) (node (node (lf 819742003801809042) (lf 1753174) (lf 819742003801809042) (lf 819742003801809042)) (lf 93696104730989123407757334) (lf 14967070931) (lf 206716307046456)) (node (lf 2214846487) (lf 140200686117023) (lf 1585320401457348688) (lf 17249018049))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 15705260236) (lf 1908965)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 12618104419007622332438) (lf 16040960209)) (node (node (lf 84122774184073) (lf 109964048269376) (lf 84122774184073) (lf 84122774184073)) (lf 4228341803) (lf 51132995575837) (lf 16980599019)) (node (lf 14966579351) (lf 141300197744817) (lf 9445746397715736690848) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3342673) (lf 110511187435657) (lf 110511187435657)) (lf 96768164659336) (lf 1712209) (lf 16846266603)) (node (node (lf 86321931657363) (lf 3473789) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 136904298930391) (lf 974947)) (node (node (lf 87421711769747) (lf 139652204838996) (lf 87421711769747) (lf 87421711769747)) (lf 8389091373) (lf 139103053717709) (lf 140754468831452)) (node (lf 87046201075363972919820304) (lf 11953940561512800755716) (lf 59930162520101) (lf 3277077))) (node (node (node (lf 385055) (lf 3359067) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 6107603027) (lf 16980484331)) (node (node (lf 30238650327059) (lf 1277980) (lf 30238650327059) (lf 30238650327059)) (lf 12282388627) (lf 8265118743802991411352) (lf 137454121795762)) (node (lf 2214830101) (lf 69823350956063) (lf 12913288357382577635358) (lf 1153061708313116862)) (node (lf 123708011454609) (lf 56630687899719) (lf 1892455) (lf 3522847)))) (node (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (lf 55528357404677) (lf 119310502109321) (lf 66527500755017)) (node (node (lf 14026940553) (lf 3359079) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 117112149942421) (lf 1648378493627318318)) (node (node (lf 18143619768341) (lf 2031736) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 1810525) (lf 17181909208)) (node (lf 6375596059) (lf 140200551866543) (lf 1585320401323032608) (lf 3187075))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (lf 12282290339) (lf 7315529805) (lf 16712016073)) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 119311441649815) (lf 17248919761)) (node (node (lf 119307280507017) (lf 126456722931776) (lf 119307280507017) (lf 119307280507017)) (lf 105015911211163) (lf 123709890978005) (lf 17114816731)) (node (lf 18144022470681) (lf 140750441922720) (lf 7181475939) (lf 3178765))) (node (node (node (lf 9887797121271134789636) (lf 3375445) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127555161342088) (lf 1513254010118275088) (lf 9224444023324234498218)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 136903762043033) (lf 1007699)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 8389140509) (lf 9298167940976811344076) (lf 69826438225983)) (node (lf 106113677910169) (lf 125908377215173) (lf 13134550210374361710628) (lf 3277079))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 12470404365078758055954) (lf 139104127639725)) (node (node (lf 10256777031044749778962) (lf 102266124582956) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1499191) (lf 9150593986187708924056) (lf 8121147447)) (node (lf 88521223397525) (lf 69823216705583) (lf 123710025162911) (lf 141304359002337)) (node (lf 2617548835) (lf 127008023060679) (lf 61029808136231) (lf 3227941)))) (node (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (lf 15369281699) (lf 8560262138234951729288) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 3391851) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 990910679573217428) (lf 16040943791)) (node (node (lf 31338296188949) (lf 116560447045686) (lf 31338296188949) (lf 31338296188949)) (lf 100617260679318) (lf 68725718605909) (lf 8523849851)) (node (lf 10805829787) (lf 9371810785588751483038) (lf 123710025113761) (lf 3260675))) (node (node (node (lf 1188963496839159812) (lf 3490121) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15503646887) (lf 14832771277) (lf 1925227)) (node (node (lf 46730922074131) (lf 3506553) (lf 46730922074131) (lf 46730922074131)) (lf 1369129474381430828) (lf 972895731106496662) (lf 17248886961)) (node (node (lf 972865490711134356) (lf 117661166649416) (lf 972865490711134356) (lf 972865490711134356)) (lf 1126004372998078618) (lf 121510733455517) (lf 9372081034554964132026)) (node (lf 53328528777241) (lf 1613893) (lf 15772459235) (lf 3260687))) (node (node (node (lf 112710479126669) (lf 3490133) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664867) (lf 14027432081) (lf 68726792478765)) (node (node (lf 954846693886673028) (lf 94568200896536) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953460881) (lf 136903762026697) (lf 679987)) (node (node (lf 120409073901723) (lf 139653412798566) (lf 120409073901723) (lf 120409073901723)) (lf 1423205655862673436) (lf 53332690034775) (lf 14093884496544365527102)) (node (lf 106113677893785) (lf 117111747289221) (lf 125909316706469) (lf 3490073))) (node (node (node (lf 3288473609) (lf 3342687) (lf 3288473609) (lf 3288473609)) (lf 3020201997) (lf 14698602707) (lf 16980484301)) (node (node (lf 118207768879251) (lf 117659287601196) (lf 118207768879251) (lf 118207768879251)) (lf 34638307680295) (lf 8255152219) (lf 7986798679)) (node (lf 121506572181645) (lf 106115691405495) (lf 140202699579551) (lf 17249067233)) (node (lf 3422871587) (lf 1646665) (lf 108203214782563847118569510) (lf 3211559))))) (node (node (node (node (node (lf 141839281831940) (lf 3178801) (lf 141839281831940) (lf 141839281831940)) (lf 11476983971) (lf 12101424440460528091144) (lf 1071984270166999206)) (node (node (lf 82209907429036952849055752) (lf 3514795) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739076749) (lf 46734814781461) (lf 130307497500845)) (node (node (lf 118208171532435) (lf 1572928) (lf 118208171532435) (lf 118208171532435)) (lf 93696104730989123407855654) (lf 14832853203) (lf 1693419988264484920)) (node (lf 990878240020267148) (lf 106115691372703) (lf 1843297) (lf 17249050849))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 1794253) (lf 15638257865)) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 47834326425623) (lf 140203773452463)) (node (node (lf 10330428896601853558792) (lf 117660227125306) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279136281) (lf 68725987057741) (lf 8523833435)) (node (lf 12819095707) (lf 4362592289) (lf 8302034753247350751392) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 3293515) (lf 110511187370117) (lf 110511187370117)) (lf 15637733541) (lf 15906611405) (lf 109412288176133265261609002)) (node (node (lf 46731190509573) (lf 3391869) (lf 46731190509573) (lf 46731190509573)) (lf 12953460911) (lf 136903762043093) (lf 1153052362061512880)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362559517) (lf 139103322218701) (lf 140754468946156)) (node (lf 53330676293657) (lf 55531042086981) (lf 1053968771944571042) (lf 3358995))) (node (node (node (lf 918828891648401540) (lf 3473751) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082649251) (lf 1008921229187940496) (lf 13429720636300764741676)) (node (node (lf 30238650343447) (lf 116558433779736) (lf 30238650343447) (lf 30238650343447)) (lf 11289668611578869858322) (lf 136904298930329) (lf 1859795)) (node (lf 981886983952621714) (lf 35738356211743) (lf 69825498701855) (lf 1153061709118554334)) (node (lf 106113677861009) (lf 1026937276696404100) (lf 1044961022799544484) (lf 3326235)))) (node (node (node (node (lf 10872832132) (lf 3359031) (lf 10872832132) (lf 10872832132)) (lf 8338730055520019054755) (lf 110514274869385) (lf 1908841)) (node (node (lf 14026940557) (lf 3424613) (lf 14026940557) (lf 14026940557)) (lf 1062946280693907596) (lf 1531274456545656852) (lf 69826438324327)) (node (node (lf 963857191877664914) (lf 1835104) (lf 963857191877664914) (lf 963857191877664914)) (lf 93696104730988573316399126) (lf 16846151899) (lf 141303956185305)) (node (lf 4228128799) (lf 105015911309487) (lf 12986944728738600452128) (lf 17248821441))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (lf 1324087980348203042) (lf 1679437) (lf 136904835899593)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 12618104422856248573974) (lf 16040960177)) (node (node (lf 119307280507029) (lf 116561118134336) (lf 119307280507029) (lf 119307280507029)) (lf 94905178124557991190806554) (lf 68725718556701) (lf 16980599003)) (node (lf 14966841503) (lf 141300197744801) (lf 9445746396616225063072) (lf 3178761))) (node (node (node (lf 13490069641) (lf 3227987) (lf 13490069641) (lf 13490069641)) (lf 127555161342116) (lf 53331750395977) (lf 15906726059)) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (lf 1450157) (lf 123709622509721) (lf 974931)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 8389091357) (lf 121510330736797) (lf 2089087)) (node (lf 88521357631641) (lf 117111747322053) (lf 59930162274341) (lf 3326229))) (node (node (node (lf 148437157003280) (lf 3391835) (lf 148437157003280) (lf 148437157003280)) (lf 1053937981860438178) (lf 5704933395) (lf 15906726061)) (node (node (lf 47832446984211) (lf 136349911810076) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 9150593986187843240088) (lf 8523817079)) (node (lf 6241394717) (lf 34638576148527) (lf 123710025195735) (lf 1148555359906676926)) (node (lf 8265006124671624773776) (lf 179226167279687) (lf 57731273482311) (lf 3178785)))) (node (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (lf 1315075282931302404) (lf 8560262142083443769540) (lf 66527500738633)) (node (node (lf 11879587985) (lf 3424615) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 121510599237829) (lf 1648386740300103726)) (node (node (lf 31337759301653) (lf 2064508) (lf 31337759301653) (lf 31337759301653)) (lf 855784546461073558) (lf 53332555817045) (lf 16712007896)) (node (lf 6375596055) (lf 140200551866527) (lf 123710025212113) (lf 3195139))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 13745036271621) (lf 13745036271621)) (lf 15503515811) (lf 6241755205) (lf 2040041)) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 122609976631447) (lf 17248919729)) (node (node (lf 119307817394313) (lf 136352327729216) (lf 119307817394313) (lf 119307817394313)) (lf 102816351084699) (lf 139103322218715) (lf 17114816699)) (node (lf 53328528793625) (lf 1153027620231053472) (lf 6778806307) (lf 3162383))) (node (node (node (lf 86321394720901) (lf 3391829) (lf 86321394720901) (lf 86321394720901)) (lf 127555161325704) (lf 14027432137) (lf 1941613)) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (lf 12953460881) (lf 123709622493385) (lf 1007667)) (node (node (lf 120409073885339) (lf 139652339056726) (lf 120409073885339) (lf 120409073885339)) (lf 8388976669) (lf 8265136760400524181660) (lf 14093884496544902529118)) (node (lf 123705863954585) (lf 117111478853765) (lf 13134568224772871192612) (lf 3326231))) (node (node (node (lf 11678236816) (lf 3162463) (lf 11678236816) (lf 11678236816)) (lf 3020251173) (lf 14430150867) (lf 16980484325)) (node (node (lf 10256777044239291965458) (lf 105564659515436) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 31339772796951) (lf 1794139) (lf 8523800679)) (node (lf 88521223397517) (lf 69823216705567) (lf 140202833862815) (lf 141304359002305)) (node (lf 3422855203) (lf 14362935495) (lf 108203214782563847118798918) (lf 3260709)))) (node (node (node (node (lf 4630814725) (lf 3309885) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 8560262142083443769480) (lf 16712016103)) (node (node (lf 1204243) (lf 3441003) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 972894631594852500) (lf 17114718439)) (node (node (lf 31337759285257) (lf 117659958689846) (lf 31337759285257) (lf 31337759285257)) (lf 104465886920854) (lf 51133398294557) (lf 8389615723)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 141302345490593) (lf 3285391))) (node (node (node (lf 1188989885118226436) (lf 3162443) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 127005875298467) (lf 15906513101) (lf 7449976939)) (node (node (lf 46731190509587) (lf 3539321) (lf 46731190509587) (lf 46731190509587)) (lf 1369121227842879504) (lf 999917878962077846) (lf 1153052362330144976)) (node (node (lf 972861642219094152) (lf 125357748158536) (lf 972861642219094152) (lf 972861642219094152)) (lf 1126004372998013082) (lf 139103053766813) (lf 2072701)) (node (lf 53328528777233) (lf 55530505183301) (lf 15369789603) (lf 3293455))) (node (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 15101206729) (lf 68726792429645)) (node (node (lf 954848892909928580) (lf 1245208) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466419) (lf 119311307448473) (lf 13651140118577370775602)) (node (node (lf 120409073868947) (lf 138555109113976) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 69825498701915) (lf 14093884494345342271550)) (node (lf 123705863938201) (lf 125908377182341) (lf 130307497435301) (lf 3522841))) (node (node (node (lf 5435957257) (lf 3375457) (lf 5435957257) (lf 5435957257)) (lf 7315234853) (lf 14430134419) (lf 16980484269)) (node (node (lf 100615985504407) (lf 125355869110316) (lf 100615985504407) (lf 100615985504407)) (lf 34638307680279) (lf 6376087635) (lf 7986798647)) (node (lf 720662262378037388) (lf 106115691405487) (lf 1008928926708973726) (lf 17249067201)) (node (lf 6644097059) (lf 44535120453701) (lf 128108608413863) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x282e32886c29173282c45c4b2d89d218ec595c05108392ca6291848a964f18d42718718964b1b542454b2381ce038c3cd4b21844e0c72580c3c116011c562668714963f13445294b1d8f1a261a58dc0eb0e020c2258cc6310bcd2c5e1f685fa962b08d44e642d185a20b0c03b48cd837a1652448c5f70d1a1b123efc743119a22423d6c7ad0fbd1ee63dc806e962716cc2fb4b1189422c3e1de8408961b1a2456e4b0b916a1c22584c23d06312c1e379846b0e1627ac24549fb8c32178a42bc783130d1e9e42b87a7116e1c2c36686cf0baa288c246488d82120c72421c8430849215e42b888d13f5271e4e38af0960b11ac2444b038a2a1d32580c5b30ba12bfe395891895fb1e0c3894afb820612f257cc4e90e2d2bde0e3812495b302d456c4af5878227ee4fd85d4940b0f045024af38a4a2bc61e0848e95df08842f14aed81c20c6a575c6f115d318543854ae782060c6a572c2d90d9104c6098824c95c71a243a64ae1846a0c62422c8750f3f10943cf884495bf089c2fd4add80c60a4a56dc2a9040e09ca56cc1a502cd1f763868125117a221c3ee49818dc216f44c0874495af0f642f34ad584ca0a42557c5bb0c3a2aba569cab50446094c2f185e7088600941f149a783ae269a568c10306392b3e2dd83f50c361822566c61d049d125624a83e2959729743a3844114bd2ae629d8ab890c323444304ac985d20df419e4ac783ce2b1616b83b8958718c4560c22304a52afe0d18abd812e01da55dc3db09352ae623c84a0956f16ec1ea861b0bcd2ad611183df0bcd2ace3778708956311e424d4aaf843a178a556c2c900ed2aae3358aa98b7a1782553c0d7093d2a9602383d708392a8e34f823d0c0d28d63958a34954318e43644a9f85ba285241fc6ef0e0d0a9e04b82a700ed1e563ca883f08492a762d985d29537230c3cb4a9987f6189c1fb4a97867a14443b74a5d8e9a1d24336867d14b92a5603e807b07552a4e31f86410ba12a460d485110b011d7e23584aa8ebb102403f84048d971d7c365875c951f1b4436b875a951b0ac4153825490b322ec42c4a8b8df60dcc1844a898f0e2842543c469097529ee53d8077150b053c1c8833c94f7097c53d4a83855e0952540c3d50bc129fe1fa84c094fb21042124a7b871e0cea495c345125529e61ca839700ed29de3ba8a758ae61daa539c2ed063529c6130834094df0ba4536c39106351e963eb84250f4a2122535c34b120928961bf8a2494d3158c3ad4a67867a0d04525c1a114952996160807694c70e4c18d431784720e3c18b4a618dce127252fc72d14bb1cbc2164a5b8de61c2252cc6f50e11295e1c5838d00ed295612a820104ad294e31d871694a308e403b4a4f85920952526c2cf0442095a525c2ab00ed292610e8252948f16ec2f04a458d0a178a521c6570d8529062dd85e6947f19dc2f14a3d859e19fc3644a3b859e095a3d4c7a911721c1251cc44308821d1251bc23d04a528d634f876894670fd425e4a039406289a518c7a7116e1c22466c8ad119928be1dd81a1076528b61ea85e6945708d4175831c94531cc419e4a278b6618442ea485d87121da23d5c85d0e0a1eac45e4a25870201da511c891115a216a510c239070a0c7a50fc23505d60c5a50ec88d0f4e22dc3824a1b854a28660d08076942f0b1c11c82548fd31eb43f4497992f2223250ac2c700ed284e464888c93f327e44f64a118cfe1d1a507c4790939283620f841d08760fa2505c59514131ea44414a078dce16fc4ef849e940b11ac2464a03911a1e9c45b89e294030d1c48249ff87ea18224fec4df02811f8646187e093f71b6424649c78b2a271c42b49f993d61c2a4fbc2cf05b223da4cfc99f111927d639889f38d0a1d1a4f8c2210c6609424f7c4df019e04fa4f6c525091d27ae4c188b693d318cc12949e7844223ca4f2c7830e31278e308870693c3117c20f49df819e003a4eec47b0171223e45d888e93b70b6436049d985b21b1a4ebc6310e252756467887e93a706a40b149d186e61d6a4e7c06f084a1ee44618840939b0c6418e81ab021d124637384910bcd272e2a2849c910b221c44249c989c21c5a4e3c8c91101271623b84bc912f22ec44b48158f5a20524e1c52503821642467c8d1119d270639886ec937f22ec45c49bd88f61bb24ddc5bb0c3a181a4dcc895116926de0d280b5021926d62b18590936711dc25d4811917620424d8c4ab135f23544d6c8bb10c926ae23b84b89353033c23d849c934f07a403b48af915e1b7a4d2c0350251268e037803f0f6e23043d749a180b60a4a3e0c06f0f4a1f024cfc7a7116e1c1a4cec5290b21266e103824093330b4c1db49978c5219ec2f149958f5621724c9c6370d912646149828f040609ca4c7c8c9118d26362708714931711942d5498989021bb244ac8d11129203e468880e930f18dc3894829917222ec414479b800e01bc3cb88c30f711e66003879b0f3120ae3d6882a930b038418449839192215a4c0c5370a8e10b24bfc007084a1e64459884292fb119416d86c68f47001c3d287a292f7231c4bcc8c9116d25de16786c092eb01bc15f87b71182201a4b9c335051d25c60f181d300ed25be311823d04a925b6101800e92d714fc2a9842c92d303c42b2836712cf12ac36e830892cb146c2ae859092c70f5424d4961864a2452191c32311bd) (q (ReplayFast.packedGroup 6 0x30e62368488908b1a443ac4531908a14c261bc38906352ef61dd8bbd076930d631583e29867017c019482990522aca618c063089530be2ad875a985b1a345ef4c2b8cee1d12614c6771221309e379875e91ff19dc47f4c258dea240a3dfcc2316461ee42b381b70f7d308e1bd83790f71308614c87589537145c2c8481f886610c424747ef800e207a281c6850e95064623685170abe140a07bc46b08de2a6c07b418f831e06443ad41cd8fde07321bbc7290ace0dda60fc68d0c0d30761b1875a81bb02bc06e4c1b88da145c245437786ee1d6a60cc72d0ce21d2a60bc3bb076a0e1c1684c1586d60db43d0484b88aa1e544254c138fb630464c18af0981f1a0c338842c981b1ca41b18a688fb321843ec4c0b818614942454c098e5229a2603c757135e12a2602c3c10ba9300e3d18c018a2e14844244bff88a6113c5fc4a698df229a25fec7a1106e0fc25fdc5b30bf52fe62af8567139d02ae23780e301552fde33e842c97eb11bc2454bf38d1219d42164bf189a21c425f7c06f11521a525f6c7830c3f187c3894beb8dce12e2543c55b150d2fa63a4874d0e5a1cbc344842c8fc71f8c0a44be78786123a5eec5e70bc6110c1f14bc98df60c1a597c6a50c0929f602d828891a31b8c24e48c988ca1df42d748c388ca1df436448c185d2086c11a831d063203fc1c7807700960b3412648bb819e03ec07c8139062e22ce025807685970b2c1d848b184c22f2421648ad85e2229e5d6842c913f1cec289489d8b7a1bb23c9c2f10f25226602684630139221e2238443094121ee39d87f3067921de17483930e6e0cea438c043013903e6178847b01f2056405c48538a161cec429886f85de0d02436c6e3093d21a637584a090a71cec00787f305e20d023f9c15f001d1e4e177800e84331e4c3cc87f31086197c10c48518e022f72411c72f165d125601784949043208c410480b9046202a402c8231009200e41188028ff7208c3fd47f190461fc23f3c8230fcd1f5e41187d68f9f208c3e747b390461eca212c87b084901be43d806e800f21ec003479d914e1e723fbc8a70fed11d645984748fff22cc3ff47f591661fd23e9c8b30fa51f2e45987ca906f22cc41b484f918629f23cbc8c30f2d211e46188709033230c40c47c991861f223dbc8c10f6d20ce4608876905b2304419419b905a066a41cc8bb10711b7e46486de8fd723243f547c791921f1a3ddc8870f7520f644388689077221c41e480d915a22623f6c8ad1075140e46885028157234405546df91621b7a323c89f0c8d1fae44e86468a0721b428147c790de140a23ac84f08e91f1642984748f87214423a4425908e1092173c80d05cd066e3f6819a8f7f1fac0cd40ab8f8e02aa043c7c3010d1eee3e2808680df1efc03747b78f6e01ba3d0c7bb00dd001e3d080068f3b1e740034a7b85d229ea4b4c70112d12a5e39d8a9697cb0ba418d49e38de2278a5a4c6391691179630e85e4965f11e45974aa589be2a9256ac67515a92a763088a9c862f0ba418b4a8b85c22a2a526c62d14992f6e1c98bda964f1e2c593499b8552266a5a8c2ad16a12f8e1c4877f07712f862d985f897bf0fd43024bdd88d603ac2554b2b87ea2caa19fc33f00dd2a6e0038a9b0fa12f6e39b876e97b308ec15a47978f2e001a5ebc04304992f5632b88c697a71a342fc48c78a46231a40bc8d1102d286e04b8a1a97a316fc1074bcf8e3a1bbc463c8c70e852f36084831a915f23444574a6585aa29925e5c26106752f2639c833a978f0ef42444bc5859a01da420c4250d2a210446188a29787233c45a4bc1866a0a225dfc04502812ef616b8b689777012c5b181430892009c0344bb982160c6a5dbc6e50ed52ed628485050ed52ece2238449051d2ec63728318975f0ba45d6c73904ca0cea5d5c71d107e25ee4bd8742975310f422386c4974f01e44e74ba58cf617aa5d1c7390c921da25d0c04b02712e7e02d8990973b0b2c1dd4b9b8ad615a44e74b99890e12223f7c7ef00dd2e5e2c683ff09512e5603781cb0fdf1edc46087ee972719ec11085ea8f7b0fd425f433f914e1ef219cc33f0dca0ce25c8c6570e852e3e1de844d07d6106a5c6c5090a160cf25c5c05b02fd2e2634086c4970f087c12b4b8586be0eda5c1c6210d3e1b1a5c0c04f01392dfe01a841e93d711ac4f58708890f1b6424385d49483088452045e5844216ec2f24b7d88d6122a5bdc31b063203fc5284b7984720c625bbc44716eb19242164b73805a037a5b8c35f0d1a1d625b7c0e109552db6220843d082d2dae05d805102852da61c3838500ed0e6e1cc839b00ed2d9e1f6846b0e0a12b45b2c86111692d8e025809c96c318b45afc66b16bb16f42f14b5b8daa12225acc46b09592d5e2158554958301245604b5581c212ea5a9c5bb0b7a1aa25a8c65104dd2d3e11185e2969b086c1308288969709841074b4985b62d1e02782548abb11c42ae84a8968b232c3a14b438e3a1d6a5a0c05b03b606223c9c8c10f26001a418c8b310612cfe028825493d727ac2444a0987d612a2432c5911412219259ec67d0e892cee25e84bf08fa1602490c9570e02248259cc2cb0765279631b89e4909321242124b378cae1d2a26ec4dd0e2d2cd626e8a529667154424e4b3188ee131424e4b2f8a76144a518c4530815286618e831b055e2862463ca31118d) (ReplayFast.packedGroup 6 0x16cc58b4c4d877e0f144bf48398ac629a436a84a8823f0c740d58318823b245c4848911121e244c48583c10a46184c08e85951102220c4c1883915e2047c206411d8782048408e8c4c9b0f1c743ab4d85869a2412626cc4d15e1360e41e88929b030bb40874d7f80ae05fa6adcab507be356c2de8d7d8a9e14f42164d7b920e35e61aa88ec9aef127c24e844107c935d661d8904873308e41cc831898e70ba46394d73849e008c12a4b1585d62c526b8c2cd00862e1a570c2eb15c1356e55a80d90dce1282621cc4309591c4e3898ce912312c9e0d2833c8e27237c5938713166a356c4854d6f80920f6420d4d5b9ab61e0c48b4d5b822e356a6b6c9171ad70d344794d6985d20df46b3c3191acb08f448941a5816a06923b1c319063a06ac3b14b27964e243a6b1c6f706d61a4c3ac4d618092357e1118256993707042928c9a822f1be42b1811699270dcc604411788d6045c08e811919262ca247dc35311f5045e291859110fe220443089830ebe045c5be4d5d88860fa2649cc930ebd356e58f890c93ff27fc4894d5981a223b26abc71d14d2234c4c787429aab0aac1374d5386fa0eca6a8c38b1a9f1a8c3b44d4d8df6308c3dc85670eb5326e64d85909a971be42b18861119e1d7c17d8a689a8f0bb45b48d469a930c8c4834d4780ee041418d43238646240a6a2c05104ad350e0278256834b06940874d4181aa137c2514d3f8ae21cd43b54d3d85d608fc18e4d3b804a0fa269cc2eb001d3346127809304a5180630f823d0c4a18046038cd09a6f187c3c6878311da34d64838d3386aa245a446c2ed111933463598254896b08f43128cd10c0e12d4374831c9a63088c697c21d001d34b6359824e980f08f43128cd10c121ba42e1831d0632003c0d582b3008601da44bc3ed0df2158c44b86d30db2301a623c6ef064a2acc1b48c46957b067455e4d2b8cfa34a6336842c9a4f189c1fa860a9a4b1cec2164d2385560abc1074d21964a1d0a68fc48d0db217424bcc6d10db625e4385451b8a36157c2c84c418b6a310268ec2d7058e2da403b8d1b81fe0c7a68cc103099227124bcc9790ba5345e07f81409a2b050c0cf813e9a270a6414b85f89a230f042464a358ee628d2687c7871479343630c8a469a17154c33e874a9a131a642e08bde9a0f1a642e086069a0b0b3c56e4245848a106a681c789176f0b641d94aef898a26aa42ec5bb0cf62bba153c85d07120ed41d98bb7054d340603f807b0b2533fe31c86c6933f267c54e4cfd809e106a67dc9b90bf9131e263871699f30adc12a4cf780e6014a67ac68f139d33ce0d6810c99e3071c677c5230b21329653488d911ae205441e8ca499db1b7425649d58eb627542c844cd8f161332675c0bd018a1e5a674c779130d339e1af81b3076133965098cc299c706b4088485b901a216a5dbc19f03462eda670c5d10da61d0a66fc36b19bb0db44e74cdb88f6003a4e6c00919ae336443489cc99b30084016825299af0094018825299ab034406c800e99a706f44ce4cd18c4a182a3b1c763199f0acc1ce4c4d989a103264dcc9b1101333605080f2972f22145cb848899970c74157839c999318c438b4cc78d9a1b4c4bdc97b0e093316192870699870ef42e84bb7976e0c6a660c2cf19421b0c1458239047a19443544ca1859e093a643cc87095d2cee3a586e10bc5204e25e84b9035a02b408648119026204441e88d5194112fe25f84bd16761bac0d78bb893630c6418e835f01c226c43654cbf87f613441fc4cbd8c4a1c5a65dc4b50c112c8616f8b2099671c946594cb988d612a265bca8f060d32d623b849a99671c9c4e74cb18db217da657c0d7093e009409f4cad8c760fe2655c7270ead32a61eb8aa6994f03ac652cb1b0dba12aa651c6d90bad2fc644a85f68c6b18d45f84ca189561b545344c9f87d612ba389c63b0e2532765f488f49937260c2454c998ac61632646cc8d0cda19f4648cc79191e10b244bc5f71136225c41e88d509521b5462a4a158a7e154c64849c7818606f429289c686e332641b88b6903a228541d94c9983c2325e16b83ba992b11ac24584a91927260c4314a238ba2288c2444c918e5a10b2647c72f0e9132363a3874d0e5a31e23ecc4ab0fb2049263cc53b18f1322e0de8124959719dc3a38acb0dc21782644c4410bd5321e41e889a990b1dc43b44c8399061cbc3968c0f085a151c3a64c838e921d1c29b8c0e990322542fd4c7f8b76182263ec0e10ab612ea63dc6eb093931e62a6842c947f18b451f4c7789be127a63ac349120931ce61d892298df0aa46374bcb85de2f2a638c2f102a60cf2637c20704dd2ab616d8aac98db0fbc635c837108531a622f842098cf126c632c49d005e0f92436c86d08822342631c6d70eb131861758c5f85da003a62ec2e305ca1e5a5c4c2d508ba2e2262dc3d50bce3166373849e98af21944284c558df2158c3ab4b9f8d362e7a266c4cd0e21314e2e886d9091131463c5845f09c616ba627c10908fe28ca626c7ed10b5312e32088ae822b148c23586f90ac62ca425581150b210dc65b483b486df0dc41b787a0989319e4335842c988f2f0c3ad418d831a065c2c84c458b6a1742621c6d90bf5310642185b70f3130fe2918bce987b170c11f8606865f0b841974c3b8692241a450c3730eb10cbe1b9832e8ccf199c212c4251141))) (q (ReplayFast.packedGroup 6 0x19b43a34d9180b60a3a6bdc5290382158c4ea4d6f86be0d843b5873712092d2e17785c304362d2a6b0cd7d0939356e23b89ab102606b46bb80090219224e1a081af1125307e1138c1e9ab31a04337842c9aaf099433786990ca90a1627382849aab055c44f4ca795fe1d1629d874493d71bcc4f544b58c4a12d2055c0bd015526c637c89b091171bf444548398df220e24b3c70112cd31b63808ca695a71bf463643438dce0d0a42ec61910b922c617788b095832b045694cc58dea3312682c6811a0902ae17280aa82bf1cec0af4bd7859a2f5a580c613160135463198d6e9a5b18cc6b04d0d8efe3542684c1131a9127ee2dd89fa83231c9c0c84ccb8c423422660c6771a1923fe33f88fe997f1e245f44b2f8b822cba07cc0cf01f132c639c8d2498d3139463449958f062842449c2ab073d216e2d9846b07da0f042fd885b0919222e1f6846b0b66184c1e085d51116224c430883b132a12b4204848d01c200d405d813e9943089c39e41119a2a0442645c265068131fe1ea849e928719d43a3471981d6322a225c3ed12850a1631b878b0e3105e602c80090062008c1418285067a0274225817902c531ce0d7850d0b0121ee1bf8341040609ba0afc15f05e20034004842b10f635541a04c6d90c2225465884ac987708f43f64c0785ae350a5fdc37d05d20c625ebc21f17ad2e46260841309752c762b1855f18d92b063198ac0962b35cc6304b1184860ec2579c71b0e952aa631985e0939b0f544dec63315510346068800e91372e7447947ed8c3a31fa3b1ca1704720b1c3b18023049d1d8e0398053142d1c4e5b48bb900ed1ade668805304a5177e1748239071e0c622edc34512091266398874a892f170c00743438936127401780ad001d0a8e16b804304ad056e48a8327120504866ac84a0823b002c0108cd9005e095c2f382a30b76090208dc0c315e5046658e8d4911be261c3c58783163a18dc6748713023a243c4868919122e24241fb86f9022e158c4858717092e046c24c8121001e00b406c802104ae1adc2f5891111da14a408c89bd1136244a090c11712161c742b182ed01a202b418d835f14d2235c4428cd311d9046e08e8b1d092e237c6748919130e1e0c48b871312121e2c487890d022e242c2b186f907ee18dc0ad834312260fb42ed82270472090c08d800f05da11ec09084af01c204644ee831b0a52069c1ce840782a623b2090c3ed022e242c38e85630df2218c4338861135a263c3f6880d10fe235462a868d0e7a244409084a10a2a16342268b910d8504861de85df0d8611342c98121080d1cf63098bfa8237176c1138713163a237c484811d121a261c1fb8ce912321e0c48b878b121e045c485815b0686244c1f685630df218dc11189110236184c2d985150bf6046464345db8e262c74484811d121a261c1fb8ce912321e0c48b878b121e056c1a1891307da1c7465f85630df20c7418c80e106be12bc4d78a68868718dc69b823d0c16182435986e912de18043b1802300a60224048815302fd056e08e84970e260fdc4c386370686056c4894497801a2c521a1c23d1a5a182a0adc8df163a2c440078ce91232261c3c189170e2624243c5890f023a243408b890b0ac61be431b85ed02b6244430988970d1a273423d82ed09420f94221843b084e1b0c39e8aad020a05644ee415b91be2c746748919130e1e0c48b878b121e0474486811712162c44007847b0c6e0d0c25083db02b6125c2f1415b88f60bb437085bd085a176c4ee831b02b61fcc66545db834a04142c18512892f045c48583db08f60bb433585db085a1bb439d8d7486870bb431b8783122e1e2c487811712161c5c28a84970bce17ac5d286e10b7a195c35b86791aae093c216835f18de142c1a18d749623237c58e8ce91232261c3c189170f16243c08e890d022e242c31b8b111ab635ea588cb1d11be18dc08e871307ee33a448c89870f06245c484878b121e243408b890b001226f448985630df2244408d89cd8a2a046444d49bd847a301c129489b8e3a158c37c83ed0c2616cc257886310ce26b44c7880d11aa1d0c2fd8a69074a19841138ca111ed046638e80e1023227541af83a518e60c6a08dc90d139a089c11e891307da184c2d985fb113620ec41e84a9095e11a408d8b108e7b30ec660873d137a003a660c429001e0f9423d84a098771b9c2e384a108520f923b1c23d0ec6182a08ec637098e242c4c38783122e33a448c8b1d1876047265fc2e91ae930ee1d28906823b1c4c48489870f16243c46f871d163a33a4291811d11a6235c4c788850e86195c4838c3b120a0ba42918637038e33c41a985950ab623cc22682cf19821b0c10f821b001e11fc0848d93063a12ec3018cbe823b1c7431b87131b221a3425a811d08fe04241fc84c10ab61d6c37b8912823b18dc6c8868d096a237c38e84c7130e2c7438989130dee1a4c347875b023a0bac11a811f155a093c10d88f31b2b0d4c483411d8a461c743c587830c6e003c48381c717fe04742ca82231102263c3a183530cae23cc2f580251499364638e8987163a18dc3ac86f71b2212d44894d9388fe04242604d918dee1acc4898637047a25bc1278023120e2234007821b1b1f0d4c4794c058c2616cc60244b5896a1c5a6c6c453039216525a9cb530bc1362e22985929b13054c0c34b178c26) (q (ReplayFast.packedGroup 6 0x3a1d4c601123208f471b890d0ac60ea426f890907ee1fb448886170e0a22d443088cf181a3a6448286d516de37ea1d4ce37121a158c11e870309d6242c028862704aa3a6c43f88b515660ea42c885151c060b3c7464e0385d237ec73e8ddb025e380a74dc56310c2233c6138c0d01c237ec4824e37847a040c4468e5b1bf634f47468e37001d3a662b1823d14d21d5c1af868d06321ba471a4e37843e034c0228e370499362e0df8d8a9d2f158c65c4c6b917a221445a88cf10c2158c534883913d61634392872707e210c46354e958e4a210a749c4411d053a4633f874a9d1f16042604d8f9b1e245a746c9051d170d144794e898aa601840c44b998782284c4c18b9915e10f0e1e184889d0f06e42c84e8598ea245a741ccc10cee0f8c01889fa9af71c746bd48fb8ac6303446b883d0ebe23ec4a546018c0224526e7c23d0c461824374831d023e04d47284601847a373c31286009d0301e403b4e7f9b5a21043ab4b9788d6234c46b8983107a2e5a73ec1331ce539ee069800e9cf315441748731150a1d2c2c18d2b1cef11e46aa4e75831200cc2a983e09ce7076c50c4e7188fe042405c8a911b2539162e18e44916322c448c4e6f82a602e2736c4090eba00f2735c6230c152b06374823d15823182734c5150b21399e04a86c28277034c02081db027510161de86c3089a101271cc23d1c72318418e4aa787be2a9a5c1c4631705399611e8d1c9cc711dc26481431cc301140288d769cbf1cdc6384e5d87be08942f44e5b847a0c7a72cc1e703aa01da4bbc62312ed395e39a85790ecd30ce0698c32948b088452248b3827a050c08088b29cab076c03b4c858e563212729c0d3019a003a728caad12dd393e18e831f1c9b32bc6304e4b8d4e38d2724c6bf1c8f026c3604b418e6e2d02722c23f0c11390e1cd8b7a949308d452441ef80e607ba720c89d1c4138fe0208142809b013471d4e3d809a01da71dc1db028524861f8882d105d247e49086fb0df2247a71cc045047a0c7c18e8b1519b238de50d8138958318745604caf808a2efc09f8a1b005a0932656c103097e1c5c3128cac8c03182430586e9063a03ec30045ff8206131c23b8d19195e17fc6308ad096832d0453d495792ae1bdc37c89509c6b183454c86069c67188c34f860a854f1ddc39582a69c630b3434489a09c5f19c42f4495b92b61bc4379895092b7254c37e895a962b08f458a4e2d8e662272715c61d0b762ad463086ec9c531dcc3a44e27886e1012478c48318f223c2712c183030e067c04581f09c4711542c64e2187b610b2343c3db0d0e17aa708c54f1c21298e1748a629c3f03840944e1d87ae128a70dc39b0ed61da42be895d8d4601da4abc95712b93866113835f063d255e37e89569c2f14542514d5b88ee356c25e4e158dce124c2f44e1390fa15b2679ccf30971381e23b8e0682cf05fc0c4850b02cd384606c83dd0945383e5c6842c9c1b34c45664025843e094401280218042128a35bc61d0d6d382e221874a9977126c017849c896b08f444684b50c4a0ba43008cba8d6f16ec6988ac10d6d382604a809b04a92cde59b85d08a1f143c3764d578b821ce46ab4e07898a258a702c47d1aa932ee65d831c9c0702340c44e018e62140a47fc8ff0cf624026ffc94911de15444af4dfd8b2210cc2c948f1929635f44784cf98f5a20ac18e831901c20d7c09483ab006a33e26fdc2e9063920462b1881095db2bb40924ae785d22b9a6fcc32716351fe600387f9042d37de3d488d49beb014c1264df387da12a26f8c7cd019521ee43d833c82e305c40b685909bdf11ac2b18c9a9bdb03842574deb81f60c726f4c7310e8d379e2a5874c95131cc45444de5874e1d6a5f5cbeb0c19378e0e487c09bc3087c6d74bc985c22f22253c4a70bf5339e2b18a6919ce16423efc5230fbe2c024cfc611133d377e17280e30615377629f842c89bb131c26e83f69bb7047c2ef80769baf2994340828e861b1b5c1834305861a1b4418248b18df22432143c287169a098414388b105de375c0a783390682286c6588447030929c636d86cd060d22c6130828704360a42143c00b14e2018c14388b09bb308dc5a5486f84c2002c538886f11620ce4031814f1baf29945a64dd3851e0a2432b8bc58422174a049c1a714360a9403b8093028521be1438dd314360a9443781a71789375638e8a689a47348c1d5486f84c2002c538818510de153c2164dd18ce63742691c1c711bd0a1e130800b14e20bbc031805b085a289453c85c510de1ce40d38a7b073e348c15982870ca9374e130800b14e20bbc10d8b4d14fa018c21685c510de348c0d380769ba31a1c2164dcf89aa13a41fb4dcd8ee21cac6e5c747088e1d225e4c37317912d5e2148b569b931a14397874a94e3055c39d879314e12fd605e8bf49b8f2f0c534437f86fe0ce26e0c54b1b81371658e85f69a1b1b946864dc38d8e10fc3604dc195fe1d226dfc52312f536f62ad835f168536ee34d86c49a3f0f0468f4db982ae06126dbc523091d36d616c83b09b670b641db4db18cda1d326d7c05f052536b63ad829f0ead36ae03788a89b531ce46d3c37f04d20cea6d2c3bb076a0b7452b4d219306263c6904c358bd2178c2208c3490df1ce44374da384be0a226d0c73b1b3f055c19e4d9d8a7e1d226cdc7471a16366629f8d289b2f) (ReplayFast.packedGroup 6 0x318411c84bb157e34b206fc63300a2040c0a082e90e622b9c50c8a1b013234b412b842101be177405986ec99bb0a941fc84bf121a158c66e89149c330a9470c8ec912213afe0818ebf01213b260288ec30c66292400780d31a2a3b52761c0fb019a04fa70cce1912213ad66f688b49c330a941fc84bf1c323b2448a4e198c5a0ba42ef8731150a01dc556804b03b6295412b8141044603ec0074ded90c237b470c4c87962e0fb46434eaf88c6107a25fc103097d2a6e06a867f153531ce246848b078214547558910983b31cc19e4afd829e3aba048c103097e024409f8afd07f1082e174810308ee37ec007820b13812bf60238c608123040c09f813d0122286254dc55111a21d2a4a3cc0d17861c3249dc3510e9624d633f88f2926702142c949318d8611342ca492f8dd60ba425d89050ab63072496c55f15350ea61138ec2854b0a9448c43138436299412642a5921e0a941d48313025e28ac483891309c213a426a8e531d710c4e15284e109d213541d48ecf01c203ec07f8135062624d4498892d125e158c1f68637155a1d7c52a825504ae219c00782270446203439e893286270ea44898ecf026a03fc07d80e1054a138427483130ac62bf449d83ed095e18dc556886714aa095412b880d001e089c1118b17128d2bf62b1813501fe03ec07084e90ebe219c43089ad101a21fc46a8c0d120a0ba47738ae10632089c31b8eb515fa2c5c7744eb58ac63ad257ecafd12813ba6556825715fa003c11189589dcf03fc09a8ee5862a3b8e31b8edc862704d407f80fb09aa18dc7718ae1001e3b9c1898253043e3b92773cb7b1ae23b9647e835315fa2552771c3151dbb2ab412a4ecf920e0a941d48ecf12263b7427084e909aa3ae64868909121623b42b18eb89dbb0bb418d831d047239cc03b8391029a02e43718e85132a3a32767ca2b001e01147678edd1dc33b7c48241ef834207bc1ce4edf868e23b276ec139054a28ac1748dfb0636286450d808b001e13842748edd0066095c31883e10882110c14984991b1d3b7610f824715fa363a767ca2b1d9e003c7468edb808a39f4160821f1db308e41264ed7955a095a152c2a5121d3b565568d2c8b7339cc2dc4ed38f2e1ff41174e19919e3862768c88511793b2e1d28b42854b0a944834e1990c2225425486d50db21d6c70c85fa9cfb01140698eca8b73073c03b42a5922a0a941d48e7d0b72038408185fd12262424486861507da1c145b284ae9d9f39cc18b8ecf072201da6fbc6151bed3b3e7398a6f1935337666e89129d933b244894e7d89be242a2dcc2a51cfa158c2dc890c9cfb0ea448982a51cfa16e466ec90911da24341f68615038237dc3828897116a22f4347869310c2221441c855d1b1637f466e4e7d854a16e427580d51ce639f4764c909120a243430a8df718193aee1f684089cfb0c5c53780769ce7012c0ed81388b73132448542a5922a0ea448985b91d76134c0288ec7121a158c15280e101f603fc6138b651cf90a9602882a51d92033473981389d933b247424ecd8e0a18444884ec980a20c5c7648e7b1d9704e472ac1cf1ca93b2618b8235143e0e44762cb4900ed3aee2dc848307520fe4275810314563b142ad84c11b261bac0078ebb1d8f34cc4764ebb81a63aea762c48309d616e476288b5119e3a14573835f1686245a762c7050be3185448445b9922a17c407f80fb01c216e402884d30752244c73e88b510c23a744864ec38422094a75ecc271d5b2d943844e7d8e0a183c308891114922ab4696800e8bfb158c48645f18b72245426983a90bfa0ba4152890d1226158c23588ed038214942c8890506c617c2152c2eb05da01441528e7b02710a9602881db039e326c31c82a49937294418f42a585d20c441ce82a504a917f62698051063a08d473e890d1226158c23585fd027202ec64d88ec8bfb0c6c1af856308d617c40d985fd0b2117c643f888310c2233c4df84a90d9617c43824e7d9cfa394c09c45b9890613ac08183a91d5a16e405d8ec305d2245475e836312093b0e24183a91d5a16e405d84eb02060c6c1af89151d7b0fe448989090c2a1c1445a88b7119e260c75e85fd09153af623486d5185e13022dcc3a91d5a120c275810307f216e437582ed05d60ba4260855b0bfa3af22dcc5b9122939c63ac8d630d1e2fe22dcc48309d6040c18e8235044e0ea41fc8e711d5a003c02281390366286403c89131212185438288b5116e22f444a8983110a16e42fec52511d916e62c885950ab6157c2b3844f098211a424483ff0bf617f42dc8693139d3ab624184eb02063ab4760c0cd1d7f034c69ccd39063a08d40074ead890613ac1fc8eac983b1ca460e4ebd801e2414022872906c604e40d989d49d5b040c75d86eb05da0bac17484c1001e3a34548804500be04e40c381cf1d593aee081831d1cfa39c411a8139008a003a640c22719013ae61f681c10a4a219474b4eb58a463ad275bc67b14ca0a4a75acb43074e1642759ccb3115d3ac662a85f3115d3abe0e7817e9d5b14fc2c04eab8cee1d2a754c4df12113a9e398833d0676055c1358ea59a1610b25c5c153171601da751c8f31d430d444764e9f8a7e060a74ec563184d0ea61d489069c6f185c3d543a9921e0ea4701cb4b11d92dbe45a8704969708f41a8834711e624145a582e91bf6376c07d860197ae)))) (q (q (ReplayFast.packedGroup 6 0xaec3ea83070dba0b8c17284890916007403542bb917a221445f882b039236341d582bb11f11f56666848b0daa38d43ac87d5053a0cfa666c0a101ea1f443ea87c9067e032414e801d19993536745879c98fb0da455988b5119e203c2528a8b060a0c2436b82e3151e1d642b3829d120a044c3988eab0a2a0f0c484479d844608744828de3001d16e610f804500be00cc2dc89c880d71e8c3ce87970faa03d4036806b031a35343928c00961b16f451f45b98b720f841608b0c967718b459d44398c2e284c21c4973809a240a437c2c11b451f1e23887c6852331f43ad409390de0354049849d093e14542a7853d1afa1d0c39c82650cae3864007805f00620a42049c86f01aa1bac371847908f63a6c0078e1100be10b41328341012625cc14486570062385c3a14e9b90de1bac371847908f6003c19d8e1104ca10b20b1c33b02c60d0273dc5c305de270273cc917121a1c742b18c469ceb158c192836914b6311c45a88bd0dae1b543928727101e21844678885060e25a425486cb0b260a742fa84518d2a210445584510f81240640788cf061231f45a148f592020d2447a439f80e60e7a737c53b1c41109621a84249c9f0f642f54e3b99661d6271ac46b08de03d20b1c1a702c537761788988942b285452e4d998f06342c3a48d990e8d2fbe39880cd05e2054c638834104ca097c5f7817f0306018c6ee4e1985e2054c645842c95ab1cc4281853f0aa6017c1128ad50859345e3c18d169c07159c5aa8dc5852e0a64631830696ab02144ba46698b6618442af8709116e284c45f882b116a233c44a8a2707820f1c5aa87591ce21a3c3348beb83920aec1d54b558e4a1d446e24a0d941a00c420e47bd919e203c3de49798e0e22dc50988b5119e1b5c36d82e305ca25e43ac85d50c7e31323e9c2df0dd62d5418447bd87ea1ef40708bea878722d440788bd110a22dc4c18d8d0fa61ee41848c5d0dba0f0a6ffc7d101e92fae1828309044e1b5c54787590ab61a345f54c1d8f7a28cc54886eb183919a64cf8a27078e109621286689bc7033462f4d178c522b2a667c1b91bc533365ad8758995f3aac60c86e30e5e32b671084a098d700ac1f24439944e10e262fc2f101fa23ea3e9c8bd110a1f4a619c2f111f52fbe0d0839e94c31e743e680c892a310c424447d39b1a06343dc87a112a21f4c00080f49477055c74f49338ac6148c5cb8dd48103020449947cb8912210c00d846f0f96032221cc3c1142617645cc85d50872145c36985b50b6e29c44218759053a1ffc1184a378d1a089c30549ef956622d443088cf1d2e29a41f887250e4e31ac41a8521109d272602f8e749363311c365872517dd254645b8983116a203c3cb8c5d08de0c24050848a92931b7c3a985f891fb0f0451348fb88fe39ba445cd770062127a026c04d12311706235861507da1c1445a88b710c2260c25684a9091612240cb80a1003a333406482a58f921f42048c2251865013648382a5009a32f4048890e897f18dc51d4091809a0a9448987df0b820114025805107f212fc0488eb88fbf18dc4e445c1809a0a946568a531216243466489111226242475c888b0c6e27bc10880ff1dad037e0178a0c81230a94048804d01be038407d80ff00ee177c4828729047233244f286370592093c2e088fb0436003a2e0c951129e251449e800f12aa086c3ef866111f9037e5158e53027a317c50c404d921e241c48a80df054a013470c8ec71362035451b80e1047a24342b18949116a1c1430789170e3a3a6446b883d095612bc23483eb0c1212742e08d7c936324342b189b101c2252445a8ab31216245c3af89af1d9526c611e8e5b1a7a0c746578c5e809b037c76380df13620a940264a3781aa04fc09e8e73008a318450c404d921a158c48989170416242463a8d8f00a2177c1438ec313de39ec07f804d00ed27be5158ec31cf604fa4d8c2a501223b1a4a9c9ef01ae003a06fc0df120d082e30a83ed0415047e768870481bf047c70180de9293158c43088cf09561b5474c44978c3a34c451b411f854a037c70c823d0e7e05a408f8e4f12a6038407d80ff092e25246ff80d503de39e453086eb1c6a333c18c44978ac608f423584ab135a2354606890505d2376c4d8804b03b61a340a18e3501a6125a08fc23d1a2e03542a881ef14c21bac71a811f06320acc03b804b1c75345e11e890d12163a6c2b1846b116a1c1475789110c2e24240288e51039e345a757c23d158226ec34689b09c3308f4599c103111a396c5158caf001d024604880cd1d7d2a6e02883d50c6610722eecb4f07c617820f7c0d51665037e15280df0bba014454d81ef07f62454489890d11da18442b181c10e0a22f44428593089a18e420f4cdd8c723aba0f7ca9b0bba014406f82a5020612fc0a083eb03de089c48a89130b6618442fd89b90e092afe4dc85fa83df37ec0f7831e9537177402880df054a3b0c75f8abf01aa2a6c0268d1500ee177c7464abf80a23b0c48a8913121a242c30885630e0a22d44308e9b184e08d411c80e11cfa003a2eec0df054a0fe425f891512262424486861107da158c105ceb50e09037e1528e1919ba037c1fd891100a218cc524841f083a0f640078c6101f6050404c8a1881bf0a94048891100a2040c0a085dd03de286c06f8d2d13de082a2eec0510206050418d831f0dd6) (q (ReplayFast.packedGroup 6 0x284c0e389b106be0da41b1836b120624143988a150a2a3aac3d34a1585d21cc448a890f0b2216540408bff122218f47558d0b1c1d26c6487891506522acc45e8885116e284c45f882b116a233c0e383ab136214544f287a792220f0430b85d50f4e16dc2da80c5017a300a4f2cb0d14c126c615b8915121e27242ca80811b1a11342278911185218b458686c311e61a3415c8e3a92f31e0c50a8d9892e7000446f49478cfa1d3249dc709116e284c45a88cf0e7e2a74334865715e61d6a499c7c117f221347114901853617e2465c68d0d8522b6341874a903f123c2ca812b00fe207c2018455007e1ecc426488f8e621d22405c6290cf6178c3f7c6e10faf29ec16a89a08fab089c3dec03504a11e7623788ae8daf30ac7498cc08d1319d4132828a8b7314fc6dc44c78d121d2a246c9b10eb10f26393855f0eb50f0e371873b0e7232b2000c00112310e7e06b8a0681272d6441a83f08123086c11b825080030004487404d8b7a38ba000c907073e000402680910432245c481890d0e3a0da46ea88d3131e245c270835518ea363c04988ec843318dc2634091873e0134048804d00020e7c1e18903122a258448b836906aa23b406a871d08ee0d4c63a8d8f18be0a1c0078011008a087c02f8aa7006624441de83d71212185c3848c47116a22dc2af88cf1202284c3ac86db05c60b944bc8a93043217421e1c4c901230244481439f80020e7c27089e4873f000402683c3079223b450083510e6223cc49d853b0a9a10b433a8265059e0a3c145821b043e003c03280f9073e22b21e4c1ef0aa21b8c23c874b1a1634a21e1c3c3000213240268903121a070473a8914878723b4026890312c2000406a8551195e132426f804d120624342b189151212244430b8e75188e251c0d9871b120a1d2c685866d147610b215dcc65196900064858001120d01ae18688ca8003000448b8355000201ac48b85230e3a013415d897306d20f0c486856308d624cc6ea89d511a606cc4c1890916d62ca21e1c00100d623b46c7891718ea378c143800f008a087c25f430d911e21646518488857713a426a890306d2245c4868933121101ae000804d1a6a241c481806b012339e448a406b9b1e25840898917122a23b4291870900d631d445b86dd05ca378c14389830912003c51f83bd008a024448840019216000448340ed921a2c7c484400180020aec4f2816909aa13a475c80ec857725cc00089e506d2135427488ed121a24246cc871b14d2235c41e8e9707da03b65f689128003242c00089068143184458940818c2e2e62035c369156622d4467880f117a221445b8983117e20ac07689c9010a1f541a8830c800325cc4b083c30e7e0134089891501da24340358275057614944768b0d1222000417182e505c2241459d80110fde0d72000c90d156622f444288b7130622fc41588b5119e203c1b48307061203841e48c010fae1fec2dc80f51c6a001400080a1042e12341e089090102156c33487bc81031b2c14e80808b7301b42b3808087931c942da8c47150e22ba15dc275122a258455988bd110a22dc4c188bf105622d4467880f06d2272415d8911061a1b5c1728759147e07044d8430d86d202144e483070faa07041d5880b0b290aee48a8961156622f444289c904ea22fc41588b5119e203c1b48b0d11da07041d589b10b2a1d64405830c81db2acc45a88cf101e0da42b185b9196d01ae1b48961122a2acc45f882b11e62fac45e8885116e284c4c188b5119e203c08982bb0f3a14845aa891117de0c1c184806b014211bc076848d077a0f24489862716550f262d9822d1d6501ae07084a511e63a343988c1d122608ac03583c9042a289a5f7c8cf06d21b5c5478e710ab61ef63de891296ab1454530ceab0e623a323cec4a506d2258448a8ab3117e20ac4798beb06a222f444288b7130622d4467880f022627243ea82e5147e1e7448847d5860e1f541844a3f8dba0b8c2458489079229823cecea311e63a341a287310f3a3aac51f8d0b0a7e16f421649c98ace3a1a4d8c3ab0b2a0a645aa480b852e2d522dcc369156622d4467880f10c2158c73a8ccd12d23a5c36581c907da0a744d840819802202c66783ab01020afa042c1c9075602142ca43c392160f0c48344398c2e1c121e1c91512e60c941e184eb07fa35321e1c97306d20c9455988b5119e203c45e8885117e20ac63e8275078623b40e0852513860eac70185948787134c48484a512e60da41928ab3116a233c40788b718fa01340898b0d12220f0421c82110786241459d804501a6272409985b88787185c1e08369064a2acc45a88cf101e22f441d88b7142622fc415872917920ddc623875903ea0a7454983c317fe30042068a950f812cee1438bef001d2c363428221167614fc2a98b0d085931f64b9896112e631f427583fd122a35364868ccd956622d44678861101e0da42b189ef1d2e1b2c54785f5060d31f64b984d3122a0aee15d8ab3117a221445a88cf101e22dc2528369022631f44c188f3121224441e0843904260854035846f0142123263ec369156622d440788cf06122a3c2af86db116e284c4798909122225e430b83c104ff09fc2e849799212244430b897885773a8c252811302d231f46a682bb0a2a3aac59d88f98e5e303a15dc369156622d4467880f117a221445b8983031a) (ReplayFast.packedGroup 6 0x1f44007809f01e50a160978ec083f3001c14288de8323195c54e41738ea217da0a3c63913c105162358df2822b1e2c30f40f78c26216a076ccfb0e0902f638289b9162d001e003890e80d7203c4678bc9183e1d6200cc1531c4a362405c80630dc6120470c40078e9e0e8c000806b01da237c22a8629122a001c38488bf105622d40e38435028e030c05e80c503221fe4290848503ee07e41ae88ae800f1d3c1d1800111be18a422a89150e1222f444288b7130622fc3f487ad038e03b448b806b04220d7c1b1836906d60db448289030e620ba419e833b028a00644768a8502e623cc0038125025600d400a81150a2a3aac488821301ee31cc48489a300f201dc16482a90c720942003c74f074601ac10880ed122e0d7c1b1890506d2240c00088df08aa18a448a8709117e1eb43f488b7130622f4442873105d20cf40a2801911da05cc4798a91038e24b445a80bd018a199c28a8521090a3aac488821318821e6400382e71d2a22ba333c35f06c624141b489030e620ba419d836b038e16442ca8563127624344848bff0c7a28520b9c73105d20cf45d786668033071c061852502e627b400c81148ccf1cc40ab8a7b1c6210b2314c3a30e9e000446f80ed0f06245a22ac8df02320ca448a41478e1222fc4158147086b071c13c83aa832322f444288b7130606444a88594828f071c45f882b07561eb445a88cf02562a540a385250a420d743ad85670869051e45b8983164a064208ac1c7103d03b61d1874f0002237c0e385230e3a1cfc035821101da24541948709179e0d546c788b5116e22f463a835311da21844c18885022a24340c882870cae0d7c1b4890305d20c6c5dc810914ca36bc00740ed8e9e0e8c24185230e3a000446f81c7028e27542b1890d0e7e04646c78c7506aa23b41a9806b042203b458f8637059e209c12786291206089c4888455078221fc440880f13060c1c36e84888c5319ec31485eb15ba0a4c25fc02b07c5051e3a783a306c624141b4890305d20d7c035800111be046418d80e10e7e084425f8911028e030c4768d8f05d22ebc68285cf9b4210b225fc73f1b1e0d5433d89970fde23b20a3c523028d0c363e5848e828f2bdc3ed89831a42173c247406b8e9e0e8c241830d0cd201aa03ec9af151d01ae000811900fa0d8c482836912060ba41b5836d06be245c00088df038e18dc18d85df15c2038403588890f5a2bdc09480c3006a363c25f8a4d043e24440078147020a3a02035c1c719e2158c4868bb902122ab403b800f00f2010c035825704462442268c2251d6d123633d86c880fb245c38e800111be148c0e389d50ac624341aa88ed1d0a0d4c47985670abe18dc1678827120601f426880ed08aa21fc4448881119e20ac4c787591a461d0c34682990cae18fc4ba86c300f2119c21788410cce184c5cc4455922e1c7446f8523038e27542b383530b2a363422684551a4612344ba88d911a60a5414b88151306263c18387430dba195c24486c3077a0f045a9891080fb23cc1678287122e1c7446f81c713aa158c48685670ab627bc43f88891102203c467882b0f5a263c3e987591a461d0c14c865712ea01f409581290176038447d884c93df0b3c38e89d50ace156c2ca844d08aa348c042848d12ea23644698297102a263c182874301c2195c25d847f109b378400748278c6e1c740e389d50ace177c413887f1112233c41587591a460a644ba807900ee042c53748278bbe0ba4167871d038e16542268455091a23644698cf9131e08f43a186570d861aa439c82651b2229ea3f0c47f021212ea22ac71d104a209c467898f0eb21d0c3468a42861b19a4000879113dd064645a88bf117a233c41588850919051e291871d0f721f84035887f1102260c4c78bf50e86051c32f86590322273a035c7c1109a148c38e892d0b2a0c344e784550cb20f040358742861b197c1868b4493df237c48b8915038e1c7429183290e12231c6c788b7117a195c4428595089a0b3c36486390c5a24240408910891b272424649e5976611245d482ad132122b62a988ac938f1d243988c9c92e71eb44c188850f4f04ac3d3848e92a31b544a8835c886b0d74610897486bb1ca4392872706ba2084424430d886210d418646698cd2243c4b987838f06345c4bc8637122223b40618def121a18d448489c7089a28f47514669921e25cc48a8329156622f444288b7130622fc3d681c70cd223b40618525136327b409587a7802e207a334c90f12e624541948ab3117a221445b8983117e20ac45a88cf10c2071c00087a7121218e4334835f06d20d8c481890505d21cc4638833b067a2a4449d89b1121a13bc2b18e971d4e164c1f5800f089a012420f49b18a2a1cc450a866d0e9524ee1748731150a2ab431c85910b2a158c226890d142a19b45054669921218e448a890f0e7e0eac4d8851513ca2444334891313de243449d89051d1a1ca474887590dc230b2334c92d133e19a413d85930d9618fc212493b8e6218e448a890f127629743a58d0b1d22244c33686ab085a349c5ef815718de1ba41a049b1921e0eac15b89150e7e27242c885950ab6158c226890d136224443348913199628544828729068a123250ac7311d4a26f629f8e04936318e433b89e50d86154c29f868d085a1d644de86d5178d1e9e487891506522acc45e8885116e))) (q (q (ReplayFast.packedGroup 6 0x239c1a8833b11e609943c387510cce173e5f488f282e70da40b9891d06c624944a588e706be21320b9c3691206244474285cf11ce0d7c17481730b9e239c4ca8515074a04541af884d12820f044f58ae712a921361a983551099173e473899506be0d8c471836911c223ac1aa88db06a615242e788dc91cf0454377874f0746000400388e6932b237c48fcd8f04ea3a1448b835511e623b40ef82871ca6170246ccbf1116921961838309045a08ac591463184221a2208ac9150c622c7c08a407d81d6158c03e4631822a2cd43184857879e10b2408c55b1cd1045608a891480fb204458d807d18d92096434802b03111be673d86f89017156c3e947db91da0d444ca88f28f17193c1a0411590ae045237cc9c105e2003a318c74f0fb517fe26089b70a25137633c85ea899b199432e884886471ce444e4115822a245210cc0630c3d04661138304822b245c19185ff022a133463a821907460464684890f0e9e247c38e8903121a0da407585631949046631881130432137408c8c3b121e1e2c48686f911da363c110880a8f17071c174835f06da0dac18d80e10e9e255c38e890d1212244c2b183ed10ca12bc4358861135a1eb443f88d5025237f462a803b19e91c5e33c85e089b31cec37644cd822a31d41aa84cd1b1d11560758454899b1364476406b8df601aa22ac80f10c2115225ac3a31a11045608a83230bfe242c63a87e90df6240c3f486f70c62044c38b84ed096a244a08ac3230e9e18c408a84cd12ae1e2a3edc90b11621fa2068c0d109391c5634086c88523233c407872905222a2a191c9170646244222acced16350c8e38a85ff0692241410c835502261d3c48688b11b1e23b422a890306460da407584d9121e158c6ea8811135e31b226cc28709b215144e5847b1d36003c06c821f00be17040c38a1b17811156089890d0e9e22c41a9871d05d21f6c48781c708aa2094489823d0c4a3a6467c88d8904b24342b1874f116224241f6861310ca37b444b882510fe1a3c34985931bfa213c229880919be0afc1d548658aba146443249cb8a8a272c068ccbb01a12a463aa85f8950f11c42554a8589f211c42544a4188b21a0461847158bfe044c38a890b1222245c484890f0fd20f0429181c708aa1b3c37b86fb091218dc489890318ea217c11e82e919f11c563a7890b0e2a1fa23c5c7e912151c563c581150e2a255a51bc0eb101e290451b83048bff17fc48a4a718c72343a537c98107ca110c146439f87aa18cc516839f18b5263606b8e1c90b700c4007417389ca01445738b0902e51e1633f8de68bff216c2ff88de8f07035c71f45ff87461d3c2ff80010f06245c3c2898c8bff1d3c37b86fb1162244c2ff89028f071cfc3c18c7490b7216c48544d589aa139c45880008b9f0ba45d785ce927f1854308893e90b7245442d86f70e9e237c458891309aa32f2530c23d0641290e69b891294831bec40788cf18c62c6a0cac1091865064e467880f032a064c547830892a31c2448a461d8c3a25420bcc42702f1282e3138a0a82f301c40bc46f98df235ea51fc6fd1bed28f637e8c869433187471c411d8446047250ac6f91d2d282e2698b2a8bff13542ff499f8de2267a07bc6fd01ed27be3bf8da4820b0bb408241458dfa05124f0c4df1951271e0278cdc934f1bf458b472b8e5638a24d1c61d1481265e29f8dc89313079c5d048ff8b9223fa4c0c44518d525865a5891292a316ec522493b80960932497cc0f0e9523ee085807691133174184485b8fd22452426c2e911be23b447981df1b4223045d78e530b82152421648278a56197c3a147ef8e76003c3c989888c97192c2e347e9800e1f6e3c589868fa3174462285b714e2213c3fe82308f973554031842c8f070d546c788df11da139c14381df1ca6050c2e08045086a003a3a8c54715c519a63348ea111e60cac3988de9138e372c33a86668cd3152c44746678a6e10b2314c0410139187e4b881848b830a1c0c4818300be054c00744858e760d7221ac5390a920d7670c873908590b2651c83e8850b18e455681f90472093a082c105029a02e20fcc639155a350c03b40f381e607e44b0890281e70e9400388df086a03cc11e828512121394313805104aa0b2407f80511db90b2672d8a1b02810a1611e828516660a141fe823d000e24341fb8c3b1222185c38288b5116e260c50280bb05921ca448282e90bbe376c4d382e78096050a164c8cf0eb21a34735428587fa001c26783f71b9d03ce46f800701e624242728051050a040c0a081d703d2269c64d8a1904723932142c051000e13940b9c3fb028d03ce21a891311be0e9400383fd0c2a0fe438288b5119e03cc0b9890d02062bec4978a2b08fe003c164831c82e7233c43083fd000e120c23583ed02e62d643ac80e10d1a28ac17389110c5a0d74476835505090d760ef8e53027903ce21a86150e0a22d4467886107fa237c1d280070906133c486846b07da05cc5ac875901c21a3417389110c5a03cc142c9170f0e30a41ae40f3886a001c46f84cf121a082c2b486150e0a22d41f6817305ea0d5447685c103be0a1429580f2886b07e448a41738da622540b98dec86bb1afc4c08b4f0bc211641f142e7912a16cc39e8b21115d0b2611c89a7177d03ce46f82f5074a21844678ded16b21d642b580e10d1e28ac09c884f008a) (ReplayFast.packedGroup 6 0x199c05d80430032003a021c043043e00ca333cc1315ed192e48889130b661bfc6c78e851a6623b4143827505aa044c07080e70cce123c24480bb08d230cc376800f0c963782333c85510be22544158d231a2625d2242c7370ed60cec25882651099120648a87791a6623b474287370902121200cc01908fe2d5c426448194f2078c2328395072e1df431b866712fa19243b2878b090210b23c2c07714f2353a3bdc9b90e151c562318aa08d0713045c883f88bff11f42bc85fe88ab1c0422a465194b2240a2e7c3930631120629c898a85ab0b540038918874b28e43418a4685ab0e9432888ed06a2030c16a846b000e120457f835f105224543798709116e260c6058b7d121e14543ba85ce8c131824489465185aa001c2408aff074e0d7c41489150de61c2445e88850ca21f6448746518902001c3c242d5800e120457f835f0906243416a87730ef61d2216ac35f000e120457f890d0ca20cac1b08e8d05aa240a328c35f0902001c57f86510e2a24544868a77121e0e9c48282e912061bd438488bd110a1f663b9872b10221daa38ac7711b3a1f62328c35f000e120457f890d14ee243c1d38829122a1c5476f88ed120a0d44479833b0ee628d42e789f312262e3448889e31da2194216ac7731c3619fc16a876900e62e7a414c771105119463b9876b0ed2156c3288591085a14544a3471586be12040038aff0e291f663ec8c84909b171c37644818902245a3ecc7711b9a1f62414c7690e922ed46e587d996ea1d1a2e0c0eb0b811e163ba8dc08ef729dc6e58bb50aad1c563b98d0b0e561da45da869b08591aae2bc89bc8903001c48c873f090215f639b8e8489e3117416a871489030d24240873f06be241417483551b1e21dc19e88ed175e29ec143815702a610b416a800f08ba1a040bc89a089c70ca46748914890b245469f84850ed61da43c2890d0ab61a7c34d891307f610b437e84f111da030c2978c9507da242427189c689e32454242890d0f0a120c0b4854903c63144484814510c6284c27886570cf22c0448844f1922a1dec3b48d3f0d3610b44768549022613c2240c73f06be0e8c0898d4909020e9c1aa8c751b1e23b44818737050e397c37a800f0e1222f4442857d121e33bc2ad8d8f0ed61dbc35586b31bc115f61af83a3022635242408c7512061cdc3be8a75121a03ac2e0855b0ed512062408361120512061af89050e6e120448a890306ca0d9c1d3890f0a461f6438f87210ef21dac3b4855b0d361a8c62b890d0af215f42168077085e2e9a3ecc737121e240c29187790ed61da42ad869b0d4633c462b8881121a263c2bc857d0e8610b403b865708ba199a3e5cceb03ff31740ff86de890312044824667955a264a240c7370746044c6a4835f074e0d541a9891511da240c242877b0f0a078c6b7890d0ed234fc2ad846b01d61c0434d842d0fb2152424044f18efa1da434d8d3f085a1df43b585770f0a2ab427888c30c6e23ba278c4590efa1da4351876b0aee29d43c28aad12e2230c02e88c90cce18dc278478b92e215244c547858efa1dac3b4857712b9199e5568b808c3f1bcc7568cb88a2314444e941ff8d9a07fc18545c18de63af2242c77b14e9120605d88ed07cf170447942338466083a1d4c7390f1505b639c8c8a828f08445134007822a1bbc003814706a228046998a8911e5051e08a86ef000e051c7428e8d04ea0ea20a3c147022a1bbc00387870cd1051e0b681150dde001c2418d8f022a1bbc1948709116e263c45a88cf122e23b438e81470cae19bc3408743085a14541ec8d550ab62d0c623835f12060ba46d043d98e76055c1438484828f0a1c38e82cf022a1bbc1948709117e1eb445a88cf09021a346f0800f05e210d41ec81470176156c3c28b42828f0a1c167800f07b202cc6aa835d148211640a383e689030a1c16781150dde1d643ab835f06d2156c48182e9175e36842168549148234140318031051e003c12f815312e21202242c6e70dd61fbc6d0834100be0aac30f4481886a0f640c280b30f9505b608a86ef000e1d3c24183a30cce3a146c78d330c6208840b688ec87b30bc40a984350b8236240f18a6700c612120b6c2870cf618ac5d283d907a2003c1ae82f102a610d439d8da109021f5c0b64785822a0ca41af8369074e2bb4481475191ea0d4c4954667822a1bbc0038787190518c66c7862d0cf608841678293174a12fe22284be89bb232c3ab417387a21372079c0f31215051e31c86c281e72444473814701e605cc1d4c78711da1e14479417384ea1e1c3348e8c82db224c6aa40f3828e05cc08a86ef01e6239c1a88a010f0e23cc2e787510a2a14dc216816d1212117c538416d822a1bbc30b83c10e0e22dc0b6898314260adc244848f0c62121a186c91307ea24320a3c17311be239c6998147122d05be13a8d8e828f04540a3861106a605ba0a3c3530e3a045437780f30e0e22d44678759028e05be74288ed11e6247c48985390a92355c2164147822a1c7437780f30e0e22dc4c788271426260c45a88950b661a3c0b7890909ca18e4028814718d20fac1de85fb0752289a0b7c3c1160223f40b7874106191476414811482df147461c416d916e260c45f882b075605b40b7848e82e70da44818363120a05cc174835f11ce199c47687870a96379c6d08db117ed199e174873106be)) (q (ReplayFast.packedGroup 6 0x2d646c18b00946300ec5184a3390c22254621423385de099c1194a1b85ae2d8a0b1c00d04c20a1c0b14a19953e0ec2508c4770dd9282e28a8bce831f159c0c7859093f7131425c44cf95f6040c2678e8e93e718e42318cfc8c13188c6b28608922733cc25e47d78dde0452276c4ed1225189e31389128d071f5c48940a38146244a2f6c5ed0d05086610c8912874b0e9448946f98df2244a035c06b122527b651b891293a7298448949d19876244a30ec61d122502460488912939739ec48946d78dae244a24bc4971225271e7418912937b34f448949bb9cca244a4adc5ed12b526e64dd8912936f2b0448949b1962a244a4d7cb83122525de4bb8912935b394448949578bda255a4d1ce5b1225268671589129337268c48949959c8a244a4c9ca0b1225262e50c8912930b383448946b78d6e244a4becd57122525e653f891292e7376448949719a4e244a3f6c7ed1225217642e891292df2f7c4894953948e244a49dcccb122524ae6838912924b27ec48949239982244a48fcc4f1225247661e891291fb2cbc48948f797b2244a2f2c5e5122523d6557891291df2adc48948e7959a244a471cacf122523765198912847708ec48946038c06244a11bc237122508fe11f891287eb0fd448946a18d42244a353c6a712251a9635289128d331a6448945c38b86244a311c6231225189631289128c37186c48946218c42244a46dc5ed133509062f682408c1b1834489460b8c16244a303c6071225181630289128d3f1a7c48945c78bda171a2ddc5bb12250fee2f683fa8d5317b435443f98bda0fe2465c96f1225186630c89129193267c00f85d0918717d418548ab838a165235ac6bb0d6a178a450ce5902662882449c4df153522061da83bb05ba2892435c2d90efe2f8c5638e591a1a390a431c0451abd006611a8018908b11dc264849c8e431c8428c874290671ca44e844038d2a22ac2af856708a221042938595038a1f020dac0e7036a04921e6c525064e1bd40618709116a22fc45b88bd119e1eb44c18885025604944f68c1b164a1644431840300fe039c00b8431079a20bc41987b70f2a15b41bc884490c71494466485f864e1c22325c8590c95214617582351276390a426c0d5031120a63c48746902b00741e64811998e174a313c0510c4e094a404c0510992040c5158953027d1f6e3198e4e8fb300ac22283e88547088c15147d78c462c5458447cb88fe03f425e47a787760ecc0f38a248f1718b4522477b873e18cc55a8d2e8ecb245c1a788ec8ea31bcc486472b86e60a4238cc72911411c5e15586548e231c8c45746738076071409446698c562b2a333c0c517cd192e44189b48c6f148c37d871d0ac611ac03e80eb18ae21441bd8379038a21ac43187b9102a260c59480c50f9518d638f86590e8518be23186c68bff18bc57c457d81861c622b8c4ab095203c45fe4511846a0c4a246c62d091913c62578b650e15028e3118aa28027049409480130196029405188ae8223044409f44ed8476392a271c07304e512163a8893911ee0d34491400183d2396400044818de60fb430a85fa88b71bc43bd89a6887f10dc2e844359b561a5a209c6790d910cc66f487490a762fca16ac67316b90b36372876e857f0bb45e642978c7208841ea8ba4847b388438b4219847a38ca00cc21d049d001e0038019123106ee45f88b7117a1eb44c1888513610066271801904323b820bac2e11bf10066003817515fe006410c82e907260cf43b9876b0a2202d418d4019843200640dd88ec80330afc10c8ea302ea00643b9867f0e9a145447680c312060a5c48742bf82ea1dd4334429794b222fc45b897311790866003817515fe1cac3b98d9a82eb15f476381751d0906c613c827b0ba505d60d8890f0032245c6c782870e060b542418113043231c40ba800f05be1bac17489030ca21bd445a88bf117a203c41588851bf20c1c1848d2319e2243411380e1056e156c3e984c11ae6104c27a4219922e071c00c8d8f050e09d416a8113072a0e4c53c89030ca201e445a88bf116e22f4407882b0f5a221469182190176031414b80e101d62434619800f1ae22f5c3118240852f1bd41828889052e202415f42198a46260c3d341b18032363c16a8331050e0864007805f043e21bc4b882cd14f229ec03b8175120619442bb814f05be1bd445a81b1101e2612166c21f00be0b344d0887114fa193c22d842c87c3061c04581828033006448a83e1000e2bfc3ed43e1803225e448a43d98ee628420bac28718e20cec6d0833d001e097c132842d029e017c03b82cd1bc210fc221887102ea010a10cc73702a610d4638835d072a0862198c5710a720f646aa4019922e3a1439b8d331b1e23b4143801905d20e4c43b8a7b175e3684638842d001e117434081790fad006648a8481121e148c48781c71206363c7428d3311da0a1c3bc87370906044c16786370e22006448684ed18ae156c3b3876b0d461a7c53c824107f6013c231871513e2094420d821f1ab900663bc86370e22363c1678e850c6a006434f8d571cae370c21640199b1e0b3c4818e851a6623b4143873702260fe400c82f1001e087c02f8de11a0a0a243378331085a1dac28285fe8033120c31889111212244c30983c11b1e0b3c4878e851a6623b414387370746044c2428a7900f2016c27883e10c96) (ReplayFast.packedGroup 6 0x1d3c17a873f0e3a2d0c46988d711aa263c44289bf0e0a01f447687650a520d5c4ce89050e8623cc0d9865705962494512891105ce10e4754407d819e11ec0ee807d0e86145424e84a10306062426f81531302241442e8d6a80fb183c32b87410b1a113416c83b10d860acc34c8d7d0306054c0a683a0807b1bd4585807d0ac61bd44078861119e259c53486cb151e03c436a87270e4a1a3418387090952089c14e88bd07d617d441d88850c161144307858d037e1edc037857119661ebc4008437081a00f40018230837f158c37a88cf14d21c2445e88850e4e203c43086cb0e4a259c0788a8f060e0a7436a84a90bea11442c68593044e1a341f5860b0c1e20ec6ea8c9316ea34040df81c9081a10dc424882106b52de6041858c96eb158c38688b510c2233c53486cb0daa1c9425483f1106e229434a4b358f1e07ac1dc45438a2a36342a1412785b2049c3c783b2824f1e3c59a407b824a01ec09349db8f1e276a0acc2f11472056403b4b7195fe1d1a5b5c6030d8523de35088f6945b18cc5164b0f87da00d45874b6596d22de438945a18f1e1682549c78f173905161f685b3078222d445b88bd10c22254509883b028a2d644d385f70eba065c14e8a930869293e31c845f08411e8e00080768a5b08ec527451f8c2e0f042e88d1f0bb2311436c85b7003602fc24487a30a3e14b44244b5d8a5e123a495c6231aca24aa243c29d0869031e4c18a130912123c236846f018e121c109897e96af260c5098c5296ab03ec0668e73020a01da5a9c4e71991107620f843b0839125e4c580fb092d236630a8ac107da23625a7c1e300ed2d2e512833a968b2da41d94b3d80f218da59dc563041503be07784ac966b2da40f68bbc96670ecc1da81d9153d2a861678aa0965f0a4c145808b14952cae1938ab28faf1f5c5a14b2594ca1b12591c1d903da01da590cbc30ead2c7e36d8c2a962f1dd43a44b158c721b02589c45f083d247623285ac8b4311942d0891c959b18e45664a7b8e6e29ea586c04f04a12b8e55686c687c31cec0ab83e08a8f14dc2a3842c8dff1e3c0f681d90dfd258e23c853512c527ee23b83f513f618845714ac583da2b12584c6db183222b42164ad788ee2b5a47cc3cb04c720c442141cd84c619d4145407b80f6073236dc8f9120e1b6c3988b0784423a3257dc4590b5d23e647c8a5e95f30f445544af793a2359444683f695e735944dc48f98c5a23e437085e108821e243a64aed8ab6364c4814ae9864e2c1a371c1ed16d11b6e39786e1181e18b42f1450f8e5e1cb4371802d085a153425040db82d2036a180c6db060217ea286c50d0a1d2b8e22f84d70ade0fd449d8857082d126e282850d09350aee23b82ba95bb186c2dd8a8095af0fd44fd4acf8e5a365a566c45f0d9127fe2e1823713fd2b262a1874890cb16942d781a303da1bfe03b8a9f0d421b1a1e6c1bd079918de37f886485231bec148420b8dee082a2b8c7010ae1045e08b8636847b109c11e407d8e0201f20c9c6fb03252b1e37e8df295831bf4574484d83ba213222dc61308b528de31c8a3694cf068453347cb89a61f2a50dc1e714351c6637d871890671bec419498d8a7a39da000c0730001243e3168b928fd3137c4c647918fae1fa22c3c5870f2113ae2c384ea89eb161c27a44ef8b0e13ba0f8c58703e115662c385588aaf161c2ab45558b0e1552279c58709e5119e2c384668b03161c2c0457f8b0e15fa2c1c5870b0516b62d6890e8b4f169c48745ab8b56243a2d4c5a9121d16962d2890e8b5f16bc48741e983d2243a0f6c1ed121d074e0e9890e83af075c48741d983b2243a2b7c56f121d14e629c890e8a6f14dc48745358a6a243a0f5c1eb121d130e261890e8b47168c48744cb8996243a272c4e5121d16862d0890e88cb1194487459d8b3a243a230c461121d117e22f890e8b33166448745978b2e243a2bac575121d167e2cf890e8b37166c48745778aee243a2b9c573121d116622c890e8a83150448745498a92243a2a3c547121d1df63be890e8a8b151448741df83be243a0f1c1e3121d152e2a5890e8f1f1e3c48744db89b6243a2a1c543121d139e273890e8f0f1e1c48747758eea243a3c0c781121d07960f2890e89af135c4874abd888e32223d3c7890f4d24961108924873f137c1cf4ab78c5a2b2a51bc2d9167d01ae1b9806a940f1d542c849ef87aa137c50349af8efe27ba098ce59047204c451048cb946e232a0c8c715032226ba533c19f17c90f861f08a67030521c603b8e5510e12abe07d8a6295470ac41204a9b8c723512544c2ed1bd528763788a1c90bf1bd442f460d8d1a1832313c2370c4d295e3198ad68e230b8438842e783ce0b9a4f7c9ef0766079c52b47a785b21e9a10cc219135a01441fb4a5389d2294a53fcd6505b22d245b4868294fb09a403b439f87aa0e7c449821d04460fec0078477019e127a248c3d518b612442504a778b761bb253ac1d5153d1f2e1fa87ca94e3188c3054a61898a237252cc7311aa60df456483b5058e2af2523c6230f120b6433686990d811dee26f877a948b39640a04a418f122cf2404c80907f23462086c10d0356067c1db4a39944a0cf21c2c2d9177a0ecc1c28e58946f1a0c0258b68923b2da41dc486b871221aa258c3ad1a362a7a09dc4b1027508fe11f891d16e20c6251ac3ed0dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd43c7891d16d112c60f580b30496086c59a878f16d21194254cbbb0b5d129e12b8b3b058d124616383f91a32242412b80b3005a21ac228890d16762462243ca33090e2b4a228c1eb09b6050a222c0fb019e0eb21d8ca2114890eb65108e5902710bee1f68b591b063012011c02300962da46308b7a84af24543c6838482671bf43d4406980d2112409941318c5a2442059c0b3177a29d40984249862a0ec2059c0b305f608e472c83ad0282012c1248256875b0bec11c8e5901fe0c5450c42fb896204c4126804b04af2da41d840b381660bec5b483ad0096095c387891485f7228417d80ff14310bee17d831a816702cc3c7444381ae277a059c443058e1c0c45082fb05b236d44d78b69070e012c1268257046a0c5431686bb02722d8c01389df07f213ac00780b31b26133c21585c70a19110e16c8a9a862314142bf42fb85f60b64126813106220ec21adc02f18c10bee17d82491a390bee0258b6902620ec217cc02d001d0b1e4dd88ca83ab274424b8af3131626dc6b383f700960acc47d41bf8c6612420b8c1e903ae01da09dc4b7027505ae003848315fe1b6c079415d8e6e03346388a79072a0e5c0ed8b8a826f117c2d74133884e11642d581af0b0904863c78bb6823f1e3c6d9411782ba0ce203ec2e7172a164201ec3270b81004e03e8917022e242408f86f50e1222d443088bd110a1c744678c55007a0dec1bc88b7024204cc29185270a3223b445f87ad06d20d7c2b181370b26114c61189cf0f9219040b588df01d6004a0b5c90703ba36d209bc03d06d2241c1af81b31b6904ce01e837906f60da42b186f5179e1644173858d0c7e2e5422780eb150e273a090c71d0ac614a44ce8d8b179e16340b5863f089e1f1c4e7411f822e242425283f700fa245c01e8369120e0dcc482835f0dea0be417d832711be0b6408f89110762077472c88ed06ae23cc33d822104be0a2a08fc2d90e3a158c21c8a3d116a188c4678c550d1a182c11d8e590761045e03e8917007a0da4483835f0ac61bd41fe8117121604844888133064e237c02882d90c720ec40d981dd1cb223b4296899d0c22047a099c07d122e0ff408b890b0242244438e803d06f20dec2b186f50e1222d445b88bd101e2184467898f110a315409985150a52146429388ed026e0de40b88840826f1bd42b1803d0e1222d443081d5112a203c45b81370c2206fc18185f5095d05c61b989050d1a075431e868f0c420b1c18580eb11be1fa46a080d510ae1e4c1f041338c6a2f3c173865f1265045e38e803d06f20dec1b485630dea11ac08b852302e221844678d4b03aa2854758813282e3148c42a887f16520b9c2c88171172904ce384861f117a0d6c5fe41218b920ff403e89170e3a00f42b186f50906110c2dd861b02422a0428a8657179e1d0c17d8327118a04cc4308c9e888701f448b871d007a158c25286f507f604cc19380eb165622d44078861119e075425788c318a9048603e891711de186c2dd83d5156a266c10e88f3001e11ec1ab812086b7221417340f1985220a203ec03d06e6241401e836901e201f217fc237001d0bde1118a5685cf2de42c842c7844e0c0c64f860a83df18fc34a40f18ac603ac37a8b2b116a218425783eb101e0c9c01e81d50616089c07888cf09561b5462a868d14e103c601e85630dea03c419380eb0e1222d44078861119e075425584af06161b542fa8c5483ab1b7417f84aa837f06fc1854137919e21842b186d9026e12a20dfc4a7129104de36985f318a903c601e836906e602e6482807d91be1e9c483403d807a1c7405c8916807b03c4252807d07f600f419386f514d2235451f89bf0e0a1844099c90b11be2424449891081e300f437a80b9122e1c746a58b6f08d601f401e85630dea29a446988d7107a309c50a82f70bde1b7a05cc07d007a0c9c19288df120e02e409988b481731bd417a87050c1e18543088c2912120b6451b87890d82014452a8aa280fb00f419383250dea01f424188df120e03c448b80b9121204dc45a843912221b6c3c486d6826f00f437a8325064e01f446f80f1122e241c099c8cf192604ca05cc03d0dea0c94193807d11be03c448b890701721ca4099c7a7120902e601e832711be0ff437a807d01e2245c235856314d2352c46988d710aa21fc45a883d0e0a309c50a82f707e21b7c41a80b90a2a145c290884f0b6a2444088c6db1d5503c623585630e3a2d0c2918d4b11ae2e5c42a887f107a2424244858d142a01443108b8e817311ac5cb8921091612242c685cb0862205203ec6f5007a0c9419382f51216237c483807d0172242407887050872183c48885bb156a0b640078237043a239a078c03d064a241c19388df116a233c6498dd5120a1e9c48b40b9894a014426f811101ae003c11b8a3680fb00f403e8917064e237c067847b064a241c37a856301e202e409b8909037e1284099844307b61d2c488871b1b8e10e20dfc54d0a760536523842c826f014426f81428267297c3c4874881e3033c23d80090aa207740f7884d0942060c26f844502aa2c241f240b9819e11ec00481b31cb20754163823b017203c424e84a10e96137c09b888707ca186412a40f18a2a153429d89d5085a1ca448282f11b4d02e6067847b0dca1cbc3988a5f02ca21b409980b880fb00f419388df019e0c9448386f50ac6) (q (ReplayFast.packedGroup 6 0x86404cc04b1222037c48a81030de602f400080fb094a0fec3088705116a225404c8909134e089c16d82548133012c26f8aa5083e003c11a8e08812f244406f891502061bcc05e800101fe03ec252860f15321c1445b8a1302ce014426f86210132025c3c1800f05d608d407640998736390c57086eb13c2003a04bc4df00a2025c04c8419077a0f5c513800f042221420b3c10301be2454379860f0e0a22dc50988b5112a21843a78911000203fc07084a51212086455689a707da089c56984af0d1a156c2b2814500f2012c243824d0c7e084454e414587360b34721413381fe03ec025824881bf1f7c05ec00101fe037c09980451dca0514099804501be000407f80e102ce3594521862519b202f20b3c9110206242c37e8a5312120fb45ac8867101a328477141458266011448580df0f2224640008ac313ae332418a8771025e245c05e8d788267000407d800f046a03fc06f890b0f2224641758e4300963b8a06fc90b000203ec0898915013603cc06f8145062a059c0998600828b000407d8ae1001e037c03981130002242c0818915013603cc48c89110de603fc252821907f6184438281451212062e4f9803103f1059e48c83931d1904ce06f804b022600044858915013603cc48c80ff05d603b628885cf1d19037e08980011216245404d80f3123203fc03b839b0265026e07f80fb01c2040c25280df00a218cc24b8a4907f6003c111809b14a2094a06fc6f3094a0fdc48489d10c2a2d9a05ec00101fe03ec570800f008a02f40ed8e5516f608e43748ee3000203ec08180e115c2003c022890b122a1bcc099849705ee24242f88b66817b000407f8103094a01140a180bd01be01dc076891509d604cc11189e88267040c379890b08d6000407084a5022603cc48889190732177c37482df0dca241427686110b661c1445a8861115e1d7c391855b122e1dcc3b54105843e23ca076c0451dc5037e022800101fe3b8c08184a5169213aa05ec0450286040c485800101fe03ec07084a50226089c11c8d6500ee0fec37e8057017a2454275809b01e6244448c86110b661c1445a8861112a1d7c2fc855b0d1a2f6c0b340bd82061bf401184e909aa24241f68b5910ce20344d389110ef2275a000c105143e0c7c11c800111da395472980bc800304cc07680bb0002242c2928169020604144d186fd094a0fec18f8227143e0c6c37482ed06b6003c5b98045177e062c06f82f7122a24445be86110f55062e48584a509d6242458c80f7122104ce08282fa81db041417d80bd943e04e402280bc8003041450f8001017b29cc00740018382040c08289a30dfa0c7c113804501ae04e409f84df09c2242448a86150266220c000831b0dca03b464d808b031602f4488418b87be088c01940ed8c2a040c1f686fd03461dbc34680ec8003040c4b289a30dfa24640008563112e326c6fe8d8b0d261a3c0c589ce85f7040c4d186fd1402298c53380011935041617d8239046a0e74082816914023a8c531837100120e12082c8ed054239f466a8077001e11ec082439d85f608d411c8103094a008c1ce88ed05423954729839b027a04e426a805109d50e76089816914023a8c5318371008a0b0206fc4e9165a17fc31d80df027d0e1648c811502060bec6b286fd046a08e40078385008a035c1c887a302710e160818919004624141ce8c0d034228fc484805113f90bee17d8a891a710dc608184a502263b7c476890512c2298c460839112ae003c03b804b000222ec16042fb808a0bec18b821f040239f403b8edf0722241218bce8d1d460c5c73e42fb80e62f5c73e8ea285f3012c0f481408207040c48642c787d62afa081c1030487008c4834103820628ac163832b1dbe3a341218edb001d0b1e48281031456044c5738a630bbe37ec1c880771aca012c40482a1058305a47518919149a03ca150c8ed1ca639ca12bc4650139092e06789dc84932f5c288800e813734b404d8d5084870bb4568847f04722d52101c2ed062e29b403b420185823b62059c045170d01a61758235043a2f4400c82a1155a0b3c07f831f07222d7c13840238166008c059820100d2040c44683ad14560be2034c06904920ec407d824280d308041b88a9f04aa18e4059821d0406095c034824b04920ec4070820106e22a7c12a860f058e1bc4108886b070a1ac438288b5116e21844c18a1305f6050c05d844516b23a742254445929e2bd449e42fb9cb20ebc15a424b849208041b88a9f03d621ac25b8b350f1e16142828b6908ca16ba124c20100d2120c12b8703146e13ac0934243801e080412b8069058e1bc40598211044600b44868911075a038407f82fb153e242431c8254840302cc11c82431cb2092411c8e59075a08045de82351ca60df448287890ec9080605982391cb22c42034c0691216080450b8e590166092c01683ad01fe2a7c1248254840302cc1008d1d14a90dc61c38d1a8497111400740698c7202cc123824b04ae0b1c4848451092201a40168029075a21ac081894d128a2cec0f58b3502862da42d08b6280d302cc12b824704960b1c007820504362b444a2886b129a2cec0f58b350f1e2da41b8846500d2286a248c257058e0bb407d888d186e25144a68b3b024d1146228886b1231114624882c707f23464484890d088a129c26d845101aa12c400744b783d6) (ReplayFast.packedGroup 6 0x1632099c55f195502a637886170e0a065c45a88cf0152108c17e81330372072421a855f0e4e3792099c39b0de2185c38288b7142622fc415813307620eaa1cec2fd075504ce37886170e0a22f4442839d084616cc45a8895075a1ffc20484350eaa1d4c1b485910b2613ec1ff88af0e7a07f409944098de2185c38288bd110a22d444a85b30ac20d9c2c8859309fa13ec1ff88af03fa1cf21d6c8a5182a1a5a1cecd8d08a60c0e27c859281531bc430b8705116e0e6c1df8353032e0f0445e8885142622fc41583b105fa02a4427879f11460dec43a8697075614cc1ce40a987360f040cb86f10c2e1c1445b83bf06a60bf450983b1078a16cc45a8895117a221445f882b0cb61a3c54e821304fa02a43fe887906f60eac1b387b90ada0c0a1b3c19906ce164c1ff813286f706e40e487b881531a3c44a880f108e1e5c2998d8d06f60e9c0dc8ccf0f4221f43ff856d015216321bdc591075606643e08e1285fb0c9417e40a987fe04cc62e88890152064a181c4531a021eea17ec32906f6240a0cbc3530de2185c38288b7142622d443088cf117a22142d9889507360f041df83ed0bee15744d3829d0812196c54e8213078a22fc415880f07620c0c2b282fd108e1e5c29984731b1a064c172819685fb0a743fe87b9045e36340e483250a660eac43982fd075a1e62181c3ed0de22b1c25784730f2e3b4c192896906062fac3dc4409909e1e7c42488a310ea333c34b8533140e20e21d8c27b04f22a721d6c4730325065e37883ed0bee0a740998ed3100211cc03784ad032e37ca1cecd8d19bd0e6e2d986170de21c1445b8a1304fe17521ccc51709110e16244846f08da25fa1bdc10311bd0a7e14f890085370a6c11743718cc6196c30b83c1018d0d6e261872a83a7074c5a7431b9c8e119a18bc21d02590c560ad88de85f72f0c62a42f98026240a166c90300262432150c4a10542128a160c78914b901ae394806a854311dc279427184762cfa073c1b706f6039a129c529119906a60d4857e849b27dc58a419b89ae258a0c9c643189506360c683670611039e07381930ace066a124c3cb003a005c095421f800e03ca10cc54b162d082e51d80d30f25080e19386170dea004c5fc83790abe1d64421829d0d2620dc6ef830707e60b8c3cc8c4d00721022100c6350e86197c42441f98ffe1e820f4c5bf05de1bb20ebc6170e0a2e6445b4181953e2e120bec2e50f39059e3c781eb0775059636d8a76813335943108098828b1e3c566413f9aca26dc18c413d844e2f846b241338bee17ec14e822e825f18844ff412d8b7e28b207fc55f0e4e24b46d682e7031e2e5207dc53b156103de05480eb08e903b621084c507f5037e3c78b230771026e08484c3138902661c38b69153e2d1a04bc63901bd009e1678a9a800300040768027012e026c17c409781da009c00081e90096025c04c8103121611ac48884e709ca245448486f3013604e405d8e371a21026e02580710a2229940f480fb001e016412b4027800203b40f4804b00e2026c04b8113013203cc48c8103121611ac48884a504322ab423283fb0dfa16cc04e87d913e6242430983ed01fe009c09c80e1095a28d44338657101a2242013c103017604bc01380f71456003c1138a8881ff07a4025809d028612a40be85ae81db026c04b8113013203cc48c80011c860e6c37287690ed615dc4ae409b812e044c04c80f3123200043be40998132035c06780d5001e03b409680ff013504b6076809901ae033c00780d50002136c0a081d7013503b604c80d7019e003c17581f3012e244408184a505ea00d4028804b025a242472189bd116224642d9861307da045421c820b116a22f42b4889510761cf42fb84090d261a3c1df822f017b200c42440998002136c04c804b017a01dc07f81d7027902f604c804500a2000426d8097017a3a8c076800f08f63982076c07514ca08e4175821b04ba083c5378c58817b011402884db03be151409e84a313020f940c085df084e2b6204cc00109b604fc68a814301f6077c04c800f0137144475140998002136c0a181df0132087c75140998002136c68a814303d201dc0ef82011d45025e04b8045001217240988a4d013203fc18b40978b92025c07d80ff0262026204bc0970136040c252898b07f61724000813100d2003c17680df017a136c067847b13ba04f424e820303be075c29a8164817b02f431840df80a2139458940bd8f0e2b2a04dc74f0b920004089804b05f2136c160813100d20a8204bc919012e08d400782ed01f62abc7218a010541025e0008b53122a2464544800f05d628ac10e85bf017a0e6472185cf17a218cc02581e9026609c432784290136242c26d8e2d01be17a2000c00101f603fc04b862d0131037e24a8142817b0bac10e8cd11c850266556806910c6003a04bc00101fe02f403b804b012e02644d640978206025c48c856301be2454379800101c2183c38288b510c2233c2558c0d0daa24143ad82e906be03b205ec103012e246406f89150de6000407f80fb017a183c38288b5119e303448282e9071e03b66b38b3b0c72242205ec103094a02f4028804507ee24240078b3b132902f611c8edc812f02f400080ff01f6040c252809701da01dc1cd8e4304722b84375800f008a035c66b8a8d09420c440a240ed812e040c00080ff094a))) (q (q (ReplayFast.packedGroup 6 0xcdc57e86f38a02041414441df9caa1bfc0ee86f503ba241c379896b0222076c0e781df0dca1dcc3c241df8de6077c0e780d30dd6044c48c80f31ac213242c1898d085a0f742a788688dff017c08286128de7395413486e50dd21bcc32a81dd0cda138437ac16f120d1bce34e8e548db3045449b451f88a6080a20fc477098a31fa164c417083e0b2469d437186e2147a36bc9f300ed1b560ef88ec8da7045448346cb8a2a14a425180d581aa23b235bc6db02e111ee1ea877b019e11ec63b437b93a20fdc252810306f504b64e886190b76268455a812c892b1514476413789ae125409b41e583ca23b234ac78f0cff2c8c2b042478526091c36145318f1e19fc0904433950a14c42198e268d1711dc5304221860a0882344c12f0f96003a343c0d7154e278424f888b13020a4a342c6c71b8601e4233441388b2104a06fc2d90c5a1d8c06f4681898614d415d467f944a07b4440455588ba1552325c8eb000e252a1b7c79906dd106620c8254831701c438a89f303163572245c0a50f8502fe23780bf091518963258b7c87ff1cb43124235846a23ca110c22111e50b4e16988f284eb0ffc47940b3816623ca136c27504d919ee6e888f2804f009c479467593ca23ca337c2751ad9193e59288f282bb057447944c7898e23ca323caa111e507360e688f28c873974479464194f623ca0b1c16311e518fe49288f28bcb1794479463b975a23ca048c09111e518c64b988f28c4b250c479461f92fa23ca30ec97711e5186e3c588f2891b1234479448584ea1212021c04311e5184e43788f287b30f644794331866223ca16ac2d511e5183e48788f2852f0a5c479416d82da23ca306cde111e5180670088f28bff27d447945f78c3a23ca2fac68911e5134626888f28be72b5447945f1971623ca1aec35d11e517be34388f28b9f2d0447945cb90ba23ca2e3cdd711e50a1e14388f2804b009447945c19ab223ca2d7cdd311e516a65e588f282f305e447945a197ae23ca2c2c27510f5057e13a815e8aff35c44794571967223ca2b2c27518dd15864cc88f285970b2c47942d185a223ca2aeccbf11e514ce5d988f28a232d34479450384ea2d42280ca6511e513fe5d788f289fb293447944fb93e223ca02dc05b11e5016602c88f284bb09744794283850623ca162c2c511e50b0e16188f284cb099447944ed8cea23ca274c2750d15017e02f88f284c30984479406784ea019a137c27504dd139e4c888f2851b0a34479428f851e23ca031c06311e50a2e14588f285270a4c47944e18cde23ca26ac68111e5133e34288f28437086c4794225844a23ca167c2cf11e50f8629f83e0896f1cc419d44b188aa0fac4f644ad8e3a25ea1c3c0c315d1097e12f88f285130a2447943138f960fd4310812f154a003a11ac2eb15c208d45b28387009e0c4a0c0c78f0ab615d40c0875a895711b43d28e3482830504056814289532a4c47943d38dce27844f742c987a60b220d4ca9703521dba063c6170e0a0f0445b80c714260dc462244a7901e233c5e48759044e183224ec789156d064631c819104222c3209fc56f0b51026604c813e892b117c31086fe89232e24479441d931e260c1e38b5b104d05c628188f2825b11dc23d8cdb07ee34c409640a78cf623ca050c6f10141028e22f817080430bf448a84950dea0084481890b000e029a010c4910c1e121c17e89151566246424a86f10de61bd43a889030146242456b830d098a15e447e8995123e10b442b800f16da008420e40a385fa245430b89110b76028a24ac48705fa2542248c48705fa1c3448a448785fa245419488df05fa2454192847f8002240a1c0cb210e09088631982211a89045e1c08116812703ac675809285e702c4179447592462c7c737839c88a30b7436142d385a619fc59783b28897265c4794445888e10b221ac5c3001d10863638dc3012b119c7048073012a106652a824082e305c42d644099222185c48443ff9b3e229a1dfcb7d13d6007406443b19b5a0b9c3dc42fd85fa261a1d6cba511e50e7636d86d68737305c479437b95ee359435b43678a461d0a1adc90b000e237a182c2d311e50c0e2a68a4085fb1c0c3c68779120e045448c42b99ca605fa154ccd511d90a9e1ca833a853f0b9c6d6893284db2d4413682a90c0d07f623b835a83930a9c48c41b98f12296205cc0b9122d020e45e883b117e1eb401d840b010604a2074c3ed158e12bc23880e9139d065e26189aa8153196c331884e80db0d4403640a78002237a036c6f10c2e1c1445f882b0736065c05482b90b6622d444a829f073a071c03683c5101e0bf446f8103120608b41828307014e31746ff40a9832e0e6c1df83c10b66185c3788705116a225445e8885116e284c45f882b015217dc1ff840103721ff41bd859506060d4c29988750f3e196c54e8213076209f41ce87bb06ce1ee20dcc6f10c2e1c141cd88b5112a16cc05485f707fe065c1df83c1117a22141d681fd0ffe200c2048849060606e40e487a086070c0c2ca44098de21c1445b8a13137e16cc20c41fd8de2185c38288bd110a16cc45a889507360f041df8197015217dc1ff83ad0bf20f1445b8a13137e07f44578409109e106632d864704ee2a721d6c847075a213c38f87250a6616542c681b9199e384a204c4ff09f616320fec1fd18ba08ba1d6c50109fa) (ReplayFast.packedGroup 6 0x942020c90b02d605c42678449157a1af414940339216027c48b816b000e237c019804100ae01744568e550b7210b44978c0f0b7a1d1c4568045186a013425b8c7112d901362de8e55008a019c1a0804d034e1ac435980771132177202ec16b115a001c46f804500ba0aac15981110a7e303c026842c80bb12dc6d082690859015e019890b000e237c022809f122e03cc48c8057072a017202bc90b000e018404f891711be01140208e550b7200cc0b58057085a019c336890b000e03cc48c869b0099019e19a826b0571015e04f89170aa6015a030c09f122e242c00388df008a03cc48c80411caa16e401984b71cbe003c135896b085a015e33e890b000e03cc48c809f122e1dcc3a640418066242c00388df008a027c48b816b00c20104038814f00ae28a40798a7912310186485800711be01140b5807300ae03cc48c8a7900bb12dc72f8267001d015e4568067050e112c1ae800e8083242c00388df008a027c48b816b00ee016c044804100ae0d040ab817b125d015e04f89171216001c46f8e5500660114243870300ae394c007826f07c2378c6078b090b7a243428a89eb077a2aa4275814080af027c48b826b12d60442020c077011a0174485800711be011404f8917004222dc509898302d603cc4888919008210b435583e102ae243405d8e530682281410389090ee60642020c90b000e03cc48c8077011e023404f8041122d01361a0865502a61714007404188561dcc6958dba8067242c00388df008a027c48b80d307c200cc030802900ae00ac216804d01e6246453c8a29096e053c53e4033813e245c485800711be011406983e102d62bf40198919043e303c4568747085a16f402081df04d212da020c5bd0016002472a80770082216c2f086bd0d7618a2020c5bd16be1ad435e86288067242c00388df01a6027c48b815d008a002c0b580330312076c53c80808067242c00388df01a6027c48b8afd02ba002c022816b12d600cc1c988771452140c32982690352010403b4033813e245c485800711be0574022800b02d600cc040c4b70a061dcc3b440418ede04ec37640339206309404f89170a2a242c00388df01a62bf4010804507c200440b488bd110a22dc4c188b5101e121c1af8a790082020401983bd091e27ac24486dd08de063418480c9054a03d2040c90b004222dc04f89170422088c488808112121dcc6958aad0e290576485800711be0114069816b00be17cc57e80f312320a9c72a83e712d613b4306409f9216001c291809f0d9e1bbc612875111be008448c88b713062ca4244835501760ef463a835311da065443b82e90c820e4c39b82870b9e003c02d804104ea00cc21e8178813f121c48580070e1222dc4c78c7506aa0d4c47688df050e394c04f800f00be0a0c57e815d03321c8432b860c82bb1c2445b898f0a4618d42688910813f237c4768709117a221445b8983116a233c2918de302ba027c48689190f921c740c7856307610a0e48584870e1222dc291841d12220d54476800711be31d41a982871ca6017c57e84d083330d54476890b000e237c63a8353050e394c29184870e1222dc4c188bd110a22fc41588490f9e066404f800f00be2bf41b28295050639540c4436580be02140228ccf0f8216541d589c9089a0adc48c8737054e21c2141cc7506a60d5447682871216001c24385230e1222dc4c188490f9e027c00788df1ca61cfc14a8282813f237c476809f1bc60efc48642839caa017c57e817f00ee14040ab85550c510666485800711be0a1c729804506be0e9c6d0863b0b2a1644216844d0332018c57e85c7052a0dac1b28e550be201dc48c890307ce003c43b8441008218a414180328b8f1f0403c807704be171a153c25f054d1c5e167862301651c3e36d844b115a2d8421646ff8efa246235fc2e913a5066e0cd84d707aa18ac555842d047a1b9c33f4665898a11dc3108ad707ea23742ad80e10b2604a42268b7e8ae715cc48c460d8a0218322a3c52b0cca1d0a0c0c71d0dde1e3c23281ed158a06041af85ab0eb214543468bcf0cae151a0b3c2d902cd16b6193885f13da22d218dc31b0d7d132e0c488ec8837132c2b785ac81db03b420d41378f1e04da186c90300260c32228c46308a1170e2e183428d3b14fc47644d985d2136217dc71d0dde0bec38445458a8a35e229ec53d11d9129e3738729094d19fe2a08aba85230dcc148454b84be19fa2a3c46505ba1b1229bc535141d12ce061890a82eb0dcc0ba4371922210e4484420b8f0e082c29b8c8e8667260c509837084171e1c105842d0a8e251a10cc4590859082e3c38ace83bf1a7438b41398b6a196c2e9404585de0bc4022800e81a30bf448a4045808a077c06980d10272241a068c1df008a36d448340458dfe05bc37582ef008a03440ef80d30dca044c1058e890a9608642168c1901e62462022c1df01a60ccc0228551104901160ef833301a63a241d1804505fa0ba437582df022612cc48c870f0db203cc481848700260da4384890d116a203c3e9830909a603844e383f9098112ce0ef83330416034c744842d0e3e1dcc259433387461bd437f404583be034c17882e9008904e61998a24808b011409c40d18a8a136c06844b38dca2e8c3a34139828604e42598ce28e3f29e4199c3331afd1c3e37d89028dff017c06981df02fe)) (q (ReplayFast.packedGroup 6 0x1ffc3cc822f08e603ba1f4c573032d06c605381b1189106863c7859903422c8a1f2c3550c950e9659184a883a70acc1c1841900960c920c5c2fd0316074a1cec1e507750c96152828700ed0b2631c845f0f1e2762137cd0911ca238419288e8835f188c1c0835d0b2e06bc57141d3862a059c08841b186ae0e820d0c2670601062e0938110829b184450e8a9c822f09a41b2410d83be074c21640fb8f12002411f8aff070203ec282874881f71e24004823f15fe0d741528a9f050e01dc0a6867d08ba1b12064c42b00ea09bc08b400983621cbc3c48747001203ec3c482d907760ecc0d0862103161b1c20880c90219062e35086031d89043623186b9145e01da004c0090f120ccc07d8669047604340c58076821b0b643c48d0303420eea083c8b90e1100260d887890e5e1d2428285070e8e109c19980fb0cd2188410582fd0c161a8435786ad059229fc51b84ef12f20434004810707d21b5a0d8c0fb0f122b3c21684570cfa06c20d6c68b035a2b5a199c789191903ee3c48c8d01f50c6e10586db08ea19dc30c83a50d320c6a0b5c2d9072903ee3c4890b121203ec1ce808d0e5e1e241f2820b0f120bf429289150dde1c1445b891105b2075c199821102d60eea1f2c69d0e910e560ee83ba81f7291c07d41b18c462b9207dc789073a0344485842d1212244469586ef018f10bc3c4874d0a2a11241ca81d7018e0844182829281af188431740a99d9a0342036c53b08f213dc21381150e062424246891101ae0234633890305d2082c03684d90b6202a400084f28153045424386ef0e0e22dc50988bf0f5a130c26488df038e03ec1af836d06d6274c07087dd0ce602ec3dc84a10152330a07dc1c7022a1bbc38388b7142622fc41581b10755035e08a89110a7611e4398820b01ae242403683511396055c0af83e5001e036455c40d7822a1cc4488820b0026243429d8487098a03ec1de80d70b6618444f188b714262cda06bc4c50a76035c2e1868a81af14ec23c8731022a1364481820b061a004c4868b311422131440980d70f2512363988115041600ac29d8eaa88f7279c2f782d5085a11ec29d860088f7279c2f782d5085a11ec31885bb156a1fba23dc11513ce17bc16a842d08f21cec38183a30c1e029c167829707be178c0f4890907f2003c3f985b108f61a3436186c1072614d42cd889e88f7045424386ef0c2a1c1c45a88cf122e1c740b8815d0eae24341b48aec801b18c4005800d086a008445a886105d6001c48581150dde11ec1a9846908ee245c486820b0c12158c504447b8016003421a8631138205ba107c261041e1022237c477098615cc25d446d80b606121f2c981030e00bc70583e48897156c070897888830354422443d8a7a283a20ec0d5092a128a204c26101ea055c1a0438987220e221f3c3990e9106b60d6838a82db1a34180409d880e05b2023c04701a6050a027c04f08c2016c04e420f8dc2083a1f0c69d08590f665568cfe87a7138432743bf84ce0d720b4c1690ab101960b4806482c305a40b0417f82fe23b20c2c18511d9061e0c388ec8307060c47641e383c623b21d8c54911d90e8629c88ec839f073c47641d183a223b202dc05b11d9017e02f88ec81a7034c47640d981b223b20f0c1e111d9076e0ed88ec83bb077447643998aa223b2066c0cd11d9018e03188ec872f153c47643958aa623b20abc15711d905460a888ec829f053c476417782ee23b20aac15511d90e4e3a78586871b1d3c1d0438b8e9e16021c4c74f0b050e0e3a786a887031d9c48c43658ed624621aec76912310c063b6891885b715dc48c42d38f022462162c6a512310ae62bd891885570e5448c42a7872e2462152c38d12310a1e1c58918850715e448c42758d4e2462135c383123109a61c4891884cf1a8c48c42478d36246211fc69f123108f63b08918844b0e4c48c421f8efe2462103c773123107f63bb891883bf1cd448c41d38e6624620d5c737123106a626289b2834f063c1d840938e02024a0ccc2eb047d062e16d818a832b1bec0fe41918b6623220c6c2cf048d0626377838082f70de46e24179885219d206fc02301bd05ce295841c82e31bf446c416b8f120b4a051c4e50145058e236839882bb1c743ac41538da20c020a2c6f1140504ee62381148223121c483410b8e76377207ac2ef02c501a6316806881e70b640a240c98c4614b204fc0310a1d0166167848c80870164021408f8c5605ca046c40901a1020611187da80e3087c485406787a611ea030c1d311d90176003890b0cf6190a02bc10b0aea12ea026c54d098d01163ba8918808331d41aa804511d900ce214823c8057027c485891702d600ac4828033068e23b41ec8919043e2c1c38740338bb600ae01988ed06a2027c48b890b000e00ac079891902d60f62015c90b0066027c48b816b1d4200ac12f84cf02e201cc162828f0a660a2c01480648057027c48b890b004222f4442803311da270c0e088bf105605ac2438ea1099e05c42ff804d044a01042ab850b0a0e00ac14982b707560d7c19e86e90d7a178a015c2250ab600ac02c85e90bd601dc37485bb067a29e40d589190bda17f2026c5c91216008401988ed038222fc415809f122e05ac00388df090e133c0b885ff13ce01042ab8793171a214c1af826107560adc14980010bee019412080890262) (ReplayFast.packedGroup 6 0xc06135835c85d709ac1b242df8e5e1d1214fc39b0dc60a7a16dc2d907390b0e38e85190abe0732065c39700c6132a001c003000a032a15cca39029e01da0b6c55b02d90ade1cd81d103c20b445a242a783c201da14fc3b3076a0b0c59141ed83da325a144c2d7064909c6324838106ba0a94188424383560a9c121410383560aac0814243829e0cf20f8c05b00ed037e484820b122e0344377861507da1c1445a8895119e2b4c050815d01d624441af80df120500a6147828b005201920f7c90301a20bf446f831501d613c2078c0d101e2245c37881ef121218541f68705116a22dc45e88cf1426263c41d8dd502ba1d6c346868f0d2607c448885b3045e1d741de83c11216136c20e835502ce241a0f8c62d02ce241c1a9860f059e029c20240f1841607c453485c90db623544df802101e2241a117c56b0ad22e6c3e0865f087e08020f7c4a507f607bc04b81f181a21bc46e380a883df12941fd80d1073e025c009802b0486240a0e6c8b5119e22f4442818f053d0706226858b09b901be45a88cf117a22140c78477138a12ec2ad87571b5a0b9c037893311520ff41fc81ee835f09a41ae419d89260f7c6308e4081630c94086818480bb0b6c54f40118dca017405887490022241402e8007035e242a058c011120a0d1c0e683a304e2004402e873f000e242c372811307321adc263874b00da13b4022842d0162003c06c805f0382061c0ce81f109c61bca058c6eb0dca02c405b81870a26060c02d82b903e1073600882eb120608bc0e642718bb6004613882e912060174003890b0dca00441b4820706a20f9a138c2e912060174003890b0dca0cc41038369002109761f780a0841b055c216405d922e01740b78d33000e242c742820980be03643758105059e0a4c144888709c20cdc216853d030d01763c98c7480231cfc0e682f1001e1b94374801100da3aac003890b0a760e641a8805c80230734178800f00220bd425a82df004222d44078b1b121a0344612830901c222f444288bf1056001c48586e50dd211bc10485150a9a14ec1cc8085085a0d4431b82c504ca13b432a4209840e223a0e6c00712160bd425a86e505be044c00582ef0412081410680d1184a241401088b5117e203c467882b06122c6c070890d04ba071c1a383ab056e31d47428345039a31e402686b7051210b4036805b050606a46fa425d85be0c24070846f09861ca4405875a845f0d8448241c181b223c42654185847e087c1ae411584d20b4c1dc410384be0cea07ac2711cb102be02d805f144a16a400782f1080e28e2036c91700e203d40468911015e24d4695806d0bb502be10581150dde121c38388b5119e2424081890d181a241439880af07321d2a057c11504161bbc2438707117a22140e0851b06a202ba081c909022a082c37784870e0e22f444288bf105601d40e0851b06a22804057c11504161bbc38388bd110a22fc41588b5112a1cc4081804d0a2a14ec2a18591020e10b4227863d0c3e2fe466f85b31a260eaa03ac399088201d404fc4990bb501d61cc848702061d2c4828a5f06c6018c1cc874b0746040c46f81c707560adc117828f052601cc03a825d013e07c40078185015e132a0c5c18b08390a1e1af83690d7e240a07ac0f5041509fe1af836912060ba40008d6513a60cf44b881a481eb01c408a848701ea237c5598911116a233c13f890506c630241a3890d0732176c2628cb5079e24d452f874a84ff04542438ab3117a221445b8a13038e0ff42418731050e09fc02681030a2a14ec1cc8595035a10b428d86110b6618f421285d1032210c447c427f822a2acc45b8a13117e1eb40e386ef04fe0d441cc427f898a2cc465a80bb077a0494070868b0c2216cc13f8a02850f1cc40e38115121a26d4009851512060ba408183510e9634ac0ab882307120cf2081c935093103d608a8287122203d407cc90d002611fa07ac071094a03e408180f481f311dc4f081ad15ae1f2c3c984350a1903d6038811512060da423b89e1094a137c18081c10e620cac24389e3117e0d44415804d075624d415b84990a7603d4216800f0bea033c1088c77077a03e2180c7310732035421e8d2b0e950a1e038800112060a1c08a801314020354598890c850f28041cc422f8e961cb427341b18d0e35da0d7c347073103e62168071022a06bc0a2894f125203f407c838b035106be3e5861f124d062e4c084ca8147062c05180d10cae282a0d0c18b01a2028c32b8515179e03be10589168147082c37f80ef035e099c0d885050a6a0e8405183e50dfe06bc13380ef0362141405183a10a6a1424068820b047e117c48381a1022e106c48589170a2a243448188df070e18444888357014d06c65bb81af835e0e840d8820b1a6906c616480ee835f03bc22f86ff088a06bc36381b105ba2a7c19282db060106c627080ef0416117c37f83d905b60c041538484835f18e407741a196460a1c0d040ef8416245c0d889110dfe034422380ef127e08fc08681ae81df242407780d10316195c28a822f0e1622dc1f483c112150fa632b851516ae242a117c6cd0d9e242c1e08a2281df14d42e08495041603bc1ab895881df082c22384e90c92193431e849506ae1bfc068818b0cae082c4a081af07f216cc37883e912aa116c56083ed02e2267c0fa88b5053a1a5c10a8861114a)))) (q (q (ReplayFast.packedGroup 6 0x26fc38e88c71216240c00980e7121a05ac0a68187121204e4109821504f209f413b81ad010e16d43f58691036a1e6a043c1c50076114c04341b59bbe038c118867303f106b600b86ef122239fc0d6897e8273005c37789110ba604e42ec85b71cfe31340d6c20301c619ca0a6c9110cc2005c5098bcf0a4e1464377834d0e3a231c2d9814d03221744109827703461e7c42788f912fe1f946ef80e3029608b433987be83471a3c3f5416b802e240c009890d122218440c3808c807f03440218d951222198400b871d0dde0b640118903002624340188dbf095a242c28a844080632444308808d0d1200fc01889928087005c0368907122e1e24068870305b205ac46f804302b60ecc1dd81e116d1010e00b806d120e245c3c4891101a2082c07d8611191a242c3778705116e010c5098983034608441098215036a24240d68903177a074414241b5842a084c1e08b010cae196c5818384808714843318042835b005c377891100da241c48b80fb0c22082c3c48c8d12161c140d684230e4e157c28b81cc835b005c48b820b00261bbc488806d120e03ec3088789191a242c38288b5112a16cc0d6817d0f2e25fc41a868f04b906b63c4871b04c9068e16c80170dde244407d861104161c1445e8885116e284c45a88950f12267c60281390cae198c4848b030c721b24360844d0d1a163458e80a0830f11dc1fa84c5035a057c489410386fa177c1348db4817f03dc4214041869e241200bc041043e040c18280bf002e0d3c482826b076505de0bb8338817f040c020804d843e068a022c325076900fe3108d44802f005c48b8103008207f457f83ff009a324200bc917030e0bc4068890b008207240228041122203ec3818315184a149457f81fd0b66184438588b5117e22dc45e880f112a1eb44c18885017e237c48184b3037a0e1c095811b181606d44fc8c1b002e1b7401f82a70f2e0d741158bd285e3040c02081fd113615c40f38324830f061c48b42a786be2cf41924243860a0e520c3c041020607f457f818683470c140d140f580a2188407a81428207090c081820885130384075868b121909ce337890484d3074415342438206245c09e80408207040c07d8040835f06ac18040f59a2a2a7c07a41a387760ecc0f0832482070104081891706ae04f61a6890505b2090a081c04101a21c0c08188df027a07240ad413d80822444022810301a209cc16c88df037a2bfc0fe86f10c221c2c45a88bf112a1eb41448269035e045c1dc868d048e068c09e8319063e0a0c070842d024a0c0c2594289808209cc0fe82890557195c1a58de912090a2648880450082040c068827312061bc446f86110e1622f444288b71426260c45f87ad037a07f454e8213042a323448584b30a4a046c2be80bf183604ac0da8797007d09ce57f81fd04cb29743a3869d1a55090e10f81ab04d60aac1db836503460a9a081c0410206090a0a6c6610299090e10f891706ae05aa081c0410e7e044c1d1810301730d2c05c4225991a242a104c357122d040e0ee81fd076a0a241ca403f8f6221e401f856d00fe163a020c90702060d4402041db95061062081c90701a2040c022802b039f2bfc10383e68207241c0b780418082081c081409d85e202720c3cdcb0e8e1d2427683e082a3073c0a88182820724d45b84043878e2d5a020c917120e0104003890b122203441aa8021116e284c08189031d0a00440d58273048608940ed82a906220cf4216833707ba010a081c0071216004416782f50692241413982430552040c02d82090b66184412085af0b4209940c3420980b6188c30f857f030f0cdc1ce81868083010448b41158056241a020c907008a24441cf804101a2237c1aa86110692045448283970a7a07c630f842c80830e7c24380d111be0d540208657059e0d24482811503560e5c29e842d048e09941c5404191be0d5438688b7069203540208515022b035448281f104121e4a020c98f142633841de8c750082090c08a805b00860cdc0bf439f805603421cec3970a7a10b21c5c28f0caa016c374824283b708940ed41f1822a07c2131c70d116e263c3908a13117e1eb440885d90ba6149c2da82630491076e0ab833c822b076c121405d85a6045c02e811486330c646c0831e86770b4c1c5805d05d5037623680dd0995011602282d306762cca1cdc30505d50e2e16981ab06c90cee02282d303da0c92175c1e5076d095e2a08afa831706ac17540d385a609ac2b0404581a6011448b89070316034c1a98355002212541a4833a8317237c483816f122e241c1aa80d309b6241c36a80d5092a31ec63a83890315034e10586f501a5053e1ad890681a7034c48340a388be028c56640d38dfe242c00388df122e0d5412b86d50692241412187930556034c02f8077029e05fa121c243020601da12bc2cf0daa016c025825687131b5412181030a0201dc02d846116c50d8636a818a851b2b6c146434787a61244216434589aa10b2022caff00890cee48281e38206090c03b805b03c611b426580d9066d01160228ac884e706ac1394337835609cc198c407001d07c6121810303e2132a155c1ab05560efa0ecc65701e5043e13482d300460764591823914420c645d882ed022e15cc08740a381461692188c22509fd062e24a84db01aa062a139c2ef0811002e00582730de5) (q (ReplayFast.packedGroup 6 0xb3c105800d0076359402b83f706e2182453888b50dc21ba434688cf02ba0d7c0638b270641015e01f8623059e130c6b280170dde1c7401f808d120e1c141a488b5120a233c31880a48077237c2418057000724344888611002e1bbc2d98705116a22f441d88b7131e284c45f87ad1056233c430871d120e24242438d6307da05c43478d3308662f3c32f803b0eaa15a4117879f03862a54041875d0f9a04ac0728003189900ee00b89110b6605c434783ed0e3a1bbc3088705116a233c6b188bd107622fc3d6886116862b1c07483a708e611c401d875d0f3e04ac1e28df080af015c4888611002e1bbc38288b5119e0fe426189ab0ab615bc5a180c706be00fc4838d3309fe10b403180cb0a220aa2063c017120a0d8c48340579222184400b86ef0b661c1445a88b7131e284c46783f90e3a168c2cf89ab0152031c1af8391071e24340ae875b00ee1a4c3478079045d003600b80a305fa1b6407786ef0e3a015c4958d65001a03d41fb83710c1229c445a86e70dd21a34467815d0eae0d7c2ad8321034a241c1a48545120a16ac44f821881eb130c12b842d0a6a04fa006c0ef01460bf400b86d900ae35941058907001a0fdc53886a11a660182055c38f0155003626180571aca00fc311801711be1bbc167871d0416023448387050152003445a88cf014b1514012800f02121f841438c2e80af005c46f803f059e1c7448884830c220fe405280571222184400b86ef0b661c1445a88bd107622dc4c78a13119e218438e820b121a241c48484871ac60fb40b8868d0d1e34cc2198bcf0cae197c362844d081600ec11780e880af005c01f84c308ee095c02b84b90ab615bc0c4842d0d1a0f4c2cb80f4814b005c37789110c221c1445b8a13116a233c1fc85b3007e0b3c38e820b014a02a4063835f07220e3c0ae875b00ee1a342ad84650116193c1a381a108f2227c19a85ae818f02a448680170dde24443088705116a22542d9803f120e242424389a702e2089c3468d3300c202ae12f82b481533a1448340a5807e005c261847700ae12e42ad859d0ade062434686c507a60d12051c16701a21e3c01f82cf002e03bc38e8911014a135c07982c901460684346855b026e18440c440a585fa237c052812702b502960938903002e2acc45a88610dde242405283f90152243407583ed01be12bc3aa84548153130c6ad40a5901e1e3c01f82cf002e188c052890d07ee05d44f6890506be1a542a588f6814b188c01f80170986065405289050d0207c2052c78f0a8211644324031804e242a014c2bf1b7a364a013c03f03920c14004852301a2005c38e86ef12221c0c038802700520ff430b83c10872075c27a8dbf116a22dc45e82110cae196432f8817119e260c4c7888505260a2c0c78af10912058c5828259014a006c2348201109e1f9c3fd882111be243410b81a7023607cc2ad814906b2017c25d832f001e04244814029802e01c406880090392009c0148909007e0c1431c88df006229fc48140318a46005c38e86ef122218446df87050cae196432f88b5117a225444281cd163a028434686930d862fe422688aa8053242429180171222237c42f8327116a22fc45b8bcf0272039c4c1865917ea00c44888523116e005c5e7865902e6263c45a801305ea1c74377803f121a0c3416180ab00520802018c9110a4622dc00b8173131e22d444a88170e3a1bbc01f85b30c220b0c0e68201163a1f9c4028821014217ec0a483590d2608ac12d832e804f0724004852301a2005c38e86ef122200fc0898023004e242430b83c10872075c6df88b5116e22f42e686590cbe203c44a88cf1306263c41d88851206063c5828af10912058c0be801b0dba12ac100884f0ff21ecc41a81a703ea39b41878a9107e5009e011803f060a005c37789110c72014451b8027120602cc52a82270026003c48687cb09a600c42d980a9058e2832014c82106b1002648580d1002e01c401f89f7001200a44838917002e1bbc4888439116e260c1e0803f126a15743c48515091e237c06380c314be0992014c03f0051002601f89f70052241c48b80170dde00fc48889350aba1e2400485150b66184446f80a9121222d445e824d0c8e2254442868d089a02842fc8c990b2a0fbc0d981c5036e20dc5de87a1045a240a014c907122e24d40144179855a0e0a014c55d0f121e9c0bc82430ae2226c0f38a4b005107e6189890c8393005c0ddc071120d06e6193845507d616b207accb508760aea017c99309a61a2401780f4836b01b448341ad8df6308c5a1414b8f1e0b6a09cc0c3037a14940dd8ab281730fd4055c8cf101e0dcc4198a8b094e112a021c79f12fe1f940a580aa807f00fc021820b0411010e01f835701a2005c01f870300da245c48380b900860c540dc8a6a81732444068801700da241c48b80fb007e1e2405c82ab133d02e600b80d1122201b4483891701f618443778707117a221401f804311be22dc4c188bf0f5a1e2410a8225037a1494061881e8087005c089806d017200fe01f8043069a24141a98531120d00fe06880430e06365401f88df0272056c0c3c34d020624120b5c9110c2229fc0464139808636541a68905020604e20a6c5df04d104e648880430cc2034400b803f11be2acc45b86ef069a241445e883b142622fc3d688b5119e203c5e785270a32) (ReplayFast.packedGroup 6 0xdc381801700060e4c32b801f11be002401b8703002e000c1c986ef007e187401c868d120e0444481870706d222d4467815c8073002401b8703002e000c1c98027121600fc30e868d0222023417d81f8806f005c0368938803f195c00489110cb2197c00f89110c2e005c38e8d0900061bbc38488bd107622d4467880f007e1874346815d05f606240998843106e0fcc518820319be246a00fc0091a12005c3778709116a233c32b801d802e1bbc013890b000600fc30e868d05f6361c00dc55b0039002600d873f000600fc00483990ab9006e0688917004e006c485401d921a2b5c484401b803e00fc00b871d0106000c3778911060a05ac38288b5116e22f44678885007201c4482837700be028c00d84ad19ce197c486801d139e01e40e282e716d2165416582bf15c22ffc0e8800f12120414142401d800600fc00b855f079216441af81b30595006e00b86ef1222020c001816b0e0a22dc45a88cf007e01c448280a300be0ddc50988bf0f5a26fc1d180270a32149c4e7879500f207143da8807105e2da415e82cb03a2326c070801b00aa021c48483cb028e0a1200dc0370246007400d8a26814724442d980170e3a1bbc32c868f03460cb40ae407186fa05341654039807e0adc18280170dde35943418623033235cc5b483af13620aa4007805b02fe02d418e401f81a200c448b8903002e000c4888083165622f444288b7131e22d44678895101e0c9c37783a3004e007c2d98039002a2f3c038865f06e62a2c38883c9017d00e648886110b66284c00b871d0dde00fc32c868f0346267c0c885f90e3207ec10b83590fee207200ac0030a4e146448885b3002e2cac45b8a13117e1eb445a88cf064e004c38e86ef004e1e7c421884f106220dc05e80af0dbe0b8c1728799002a0f1401c80ab144d00564888611002e000c59588b7142622fc3d688b5112a0c9c009802707de09240a98a27002a04a200fc3a30106005c0018911165622fc3d688b5119e0c9c38e86ef007e02a428a85190a4e029400f8617000a195c32c8e7f0b12028c05d812505122422051c9050c3e028c065820d030502be07b848b02490016488801f0c2e000c0548519014a149c00b8b2b116e284c45f87ad116a233c19380130e3a009c01f83591036207440c882110621fd43cf85b5000a02f412480af0bad02f60018017038a16240d64005802e1bbc4888027007e0f2c2eb8217000a07dc3e288ae803f000c0548519014a149c3a0801e815f0054055c01b0255007e00b8003165622f441d88b714260c9c45a88bf01ce233c00986ef007e0d6440d881d1032007c41b879f07e628c419f8c230d220572052c327002e000c59588b5117e039c4678817101e1c74377802705c21c6454580a50c8a064c071832f01ee1f8a00fc0271222206c40e88310f3e16d462285d3003e0f2a054c01712222cac45e8885116e263c45a88cf064e18d403880a5802e000c59588bd110a22d4467880f064e1c645e48833053a100a051c1d103c20b44512807704be05dc147408391be008c46f8031002e000c0688903002603540ee8e63121900c6018800280e3005c38e80030dde00fc4888bcf0c6a0d6432f881d103201c43cf402f921a00bc48440718abe069a013c483004e000e00180d080c70604512403b80c600ea001c017000601c4483808303ca00fc25440838106000c485409182420e9415982c8810702440418703007e1e3c051829f0629028e041809101de14bc00b80a303b22f3a051c52f002e244455988df121222dc0618c108123059c041c017000606ea02fc6ef06ea1a4c0ae405780ae241a01dccb1015d0036265818300be0cc2001c003001a136c0288a4f07ae00fc1678639122203bc17e801701461b64377809707d60ef448384870076024400780cf079e0d24482861f0a6e10b201dc5b30c2205143838211116a3204128400d800603bc00680a4804b11fc486836901e100361aa8360800703bc00b82fd01461b6401f82cf00060ff422f8639001a09bc01d8907004a015e46f890d12060da401084b1116900962418024807718e422f83fd007e0b3c24189fb120e009600b89110c2220fc45b898f142622d446785b30dde1c74481813b06d20574346868f0d86195c3a185d1032213e421b88f8801b000c31c84d708be005c05188df05fa1b6401f82cf01de082c17a800d014a0044194890d1566015c45a8d650692233c48285450c6200940078d3300760aa4203835f0105029605189068107234419e4057802e1bbc38e89110b6618441fd8705082e22d445b83bd112a233c5098a270ba2195c32c865f0d861a340ae85f90eae07d42b480bd0535003648889fb0c2216cc31c84d708be005c46f86ef007e0b3c10589070022008445a8895119e15140548d3300760d7c27f800d07d617ec1138321004a0424007821b041d00ee00b86ef0e3a00fc0ae875b0d1a156c2d38061047202aa006c4d715de105c2b788568007005c05180ef05fa1b64105800d04de015c01d88df0906000a02bc03f00ae188c23b84c3002e2acc45a88cf101e1bbc38e8d750c62241c481854502760da42ad815d09761a3407083430232181a02bc01707f21c7448389030276156c0cb403b8c460fdc00b88df0db209bc55988b5121a241c481836913d9003600b80a305fa1b6407786ef007e))) (q (q (ReplayFast.packedGroup 6 0x51624e8002826306fc0014005800a04c209fc497000504ee17b80028273218c00141379556000a099c669000504ae57c8002825326e400141258b76000a091c9530005048647a8002823b1fb4001411b800a0f3208cc8ef000504264718002820f239c00140198032000a082c3c3000503de30d800281030204001405980b2000a07ac2a3000503c6720800281d30b5400140e58c1e000a071c2970005035e2ee8002819f2d7c00140cb97ba000a063caa70005030e70a80028183388400140bf9c0e000a05ec8ff000502ee4c28002816b273400140b19a5a000a057c11d000502ae60c800281530eb400140a7913a000a052cab50005028e27e8002814313ec00140998cd6000a046c6710005022e2f38002810b087400140838446000a03fc679000501be1ed800280db0f7c001405f8bc2000a02bc5e3000501562f58002807f16fc00140398b7a000a01bc0a7000500c633b8002805f0f44001402787aa000a00ec6330005005648b8015120e0d4c48383490039005600a8025800602641bd401f8dea002200ac917002a241c1a486f5003b241400185bb0c322ad431f8631001e042c33d401b869a241400bc26b06750056068800906ae000c2dd86190066240c00a823f043e02c4086860505ba392406b838107ee19ac141842c802b052c00180090b7618640198013069a24344828477001b000c55a87930646349437640098b96000a002c5c9000703440018017000a0d5403640038062241c00180230011000e4838009002e000c481800d002600541998916802b00244868015000a000c29480170e3a132423b803f060a1bbc48884ad0e0a195c32c865f069e006c48283fd003a110c0d8401d84c2086c1454015800a000c29480170e3a002448686ef122200bc21c84ad069e196432f80151209006e48885b3116a225400180170dde24240e68a37163a2b7a00ac4c90006005c377803f0e2e18c400780fd00dd003648886170c22000c00b82f9005d0026013890b120e0ccc001803f0012237c00281bd002e1bbc48b852902d612b43828657069e22f4482888505d20df46b48bfb04a626d416584ff0bbe113448683830e26022c0c64009804e242c4838333122e1c0c18a8027121600140018529002e244400486111756196432f890311be244430880170dde000c38388b5112a22f4442883b116e263c50988bf0f5a233c40780050a521c740de8107133a146c28f82010ff6210c4188003000a06f448885b3004e00fc00b8b1d109609242fd807f0baa07d409580c1042d002600280030a52005c38e86ef1222237c0de8ab30012041c5e788b5117a113c32c880f119e20ec4428cd30a3e240a004c005000614a400b81bd156622f44428cd3136a006a002c01700121b4c0048017002a001400f8001001a002401b8017003e237c00181c7065200e45e785190a4e24443088ab3116e284c0c885b30ba200741fe83f90e3a22d44678d63117a221445f87ad1056009402a81890b261a3c2298cde80ab0ff41fc8911002e000c55988bf0f5a22d444a80271216156c2b18755121a028423b84c10802387a012c01711be00dc38e80271216000c01f8a691a461f5c486855b0ace11dc260802512e90076488801700062acc45f87ad116a225401388f904921a3c41780a105f620b41f7400d800a007c00080391222002401b80170006001400f88df06522acc45b81c7117e1eb45098bcf0a4e146428a8349004e242c01f8d65120a007431882a9001a015402b836d06d60a1c070819f0ce604a428089cf006a188c2da8bc504a1015e001801711be0ca455988bf117a20ec41588b5119e00dc3778d230fae057414c85670d1a000c01f8a7112ea0fac5184055802e237c194891100062acc1a48905117e1eb445a88cf038e009c01f8263121208443108055050e03840cf81290a021ef202ac0170e3a000c534801b0fad007601f861f1222185c00b801f11be0ca40018ab3117a221445f87ad116a233c0e38009006e1c743818393004e242c00e808d09aa1994216890d0e760bec534868d04fd00e600f800505ea11fc0048037122200e400f86590cae005c38e870300060e4c377803f11be071c1948709116a22f446788851ac61d042c88107089a2ffc32389088073007c00282f508fe000c00f801711be0ca448886ef0e1222fc3d688b5119e002401b83490cbe196432b8703072600fc482861d003a1a340ae813319be0a1c012c0e10ce500160048017000a005639f81b4800b00e448880050c2216cc00b8009006e1c7400180271216007c00a88df004a11fc08884c9198a2eac3658ce5116d00560028039003e002401b80170dde34245598bcf116a233c4818369002a1a3c0ae4039802e002401b89110cbe1964002871d0006007c24389e3120622d445f88bd06d2233c41588850fae358c5fc87410109007e0048906800b007c00288df002e002401b871d00061bbc48880271216241c088890306d2004c48684c9062602343838bab116a22fc45b85190a4e1b2c09d880f119e20ac50983bd0b1205743e882990755001600f8009006e1c0c00b800307261bbc0898d090e1222d445f88bd101e233c41587ad110a00140e3890306d2039c691815d02f61a346848113004e242c001803f002e0b3c31180570cca1a144ba40058012001448d401f8012) (ReplayFast.packedGroup 6 0x1054207890d018a11a425e84b901c2156c185830905ce08ac1b7402f922a040c0178009062a00f448b80070106021401d801d0de2003c3c98407008210b42c286e10e362f5409540418e7236a41d482b90682140c228403d922e00ec04780070de21c2445b8983003a10b401c808a8077057c01d8085015100ee003815702be10ac00e803b0192003c54f804904a209042b2837e8077055c39d842b003a00fc11982ef05720b5c5868565068100be038803b000e00741828177004a14443098cb104820944586804902b2003a004c009121500960bb801d09aa00ba009c03908590026004814d003a0aa400983970a7a10b401c80b50c9a029466d800f05da029a00ac14d003a0c140bb80b1049e301c00782391a8d00260a680150012257c154817b00260b3447880b50c9a09c2004c0d1002a00240a68025029a0aa400983970a7a10b405a8649035e3612009c14d004e004a012c2cd055205ea00ac14d01a20aa40bd82cd043d004e09884a10106336a004c14d003a05dc0b180e9085a14f41548130800f0bf40038009031a014409f40098026053c012800781a200241058006801700dc03340078016245c0038015003f0d5448340158012005200dc35702e900560558b2306ae034c020400b800e245c1ab862300260d54483890b0a5e0024092830502ee002c00a806b062900565e786570029005e1d083b10859002e3c7845f060a00dc3644007803e002401e82d3000e005c1214007801200f4003800b002f006c48b400b8012005c16980ab00c2004c2b08015054a0c9426a84e100b6002c21683a101b900f600f8007001200f4027804680d702cc065404f922e36140f28081060a05dc16585c1020e0abc1c683a102a2033405b4047807a188c18a812512062414559806b116900f60048167062a00240f28903122e237c55988b5119e188c08f835f144a06e40c0890c800f002401e80470026242c09289070dea245c00388df069224141c4813b0f25011e004803d0156018448b80171b0a0b4c182839b009e0c9201ec009007a004c4858623120e1bd400388df02ee00dc028845f012e0b3c5b58250807b0024023831500f600f4481404783ca13940288141008e003c0428626807b241448b83a30c46309401e827302e900f638e801312160ff446f8ab3007a22d405c890c80f70024298403d94b622fc3d688b510c2203c45b846b01d600f40dc8b590ad60de41f8807b106a03140ff80928013034400980090229022e0458057077a195c2918b5b118d002607d800880ef15f408d402f805e0152004c077001102ae13a81188013002448b834d120a06ac135818480ef004c08a80fb00ed02a6041800e80ef01dc009811480ef0b3403b81730156245c6c28917015202ac1ab862303ba0b646da8139144a012c52a800f01fa03344c440798a461c7408983a30dde22dc45e898f110a0d9c07f84cd0fe21bbc38e818f03ba044c1d18db505b20d7c512815d00f21a340e5893081530c540548315015601dc48b832b0dde004c38488bd110a22dc4c78983116a233c4df871d06ae242c2918547118e063c13d865d0502237c481862301762424043866705b2010e021855f033624b2021c80f109e273c0218c2305c608a418340bb8c460fd4084893b085a00bc22b8245011d02ae03b85c102c90206009862302ee0c140b580ab049e12fc214828c802b004c0bb8305002a05aa03bc08100ee245c05d815f1b0902ee16c80b680ef00dc04082cd08fa01dc2138013024a188c06b40b78c4604e417f80ba815705d40098623060a02aa03bc12509a618844b783f50212237415881011c7a337403b40a981522412055c16b02720f8a054c903024a194445a862300d502060098315015205941398165059a109c0af86230102004c09280d681030204097800e8153195c046c90b187e245a033c0a9002b12fc149401381a20364088801500ce004c1fb81250c461814162808d01822fdc091408d822200540928623014a004c03383f7023a08dc66d814b0c0a051c29d800f016e208c11e87488027004c00a81250222042c2648477018e051c50881490f2602ac2a6842d011a0b1432a81250c46048413640ab815632d2094c3990881042e23b84c90a760a0c0858441135204a44114111802a04441054129897604040b04111859a00540948013099211dc0a98111120e240c4828291116a00820a9c0fb002904a600984c908ee031c094414982e20052096c39902b504a609286f8823308ec094404583d60b4c0f68044821711e40858153018e003a033c0670027004c06cc015028e04b2016c06d01b20a82009c013002a00b41038198805b009c0a4811902e611e455c814b005a08143c982f28027034400a8013041502ae05580c08027005446f8903002604940a3890d1422004407d8906833b336c0ef853d087a003c27981550506144a0cdc1c10b19054e39d81528007067400141998636000a0cac47b0005023e0478002806700cc00141938cfe000a0c8c19b000506360ea800282ff2d84001412d825a000a033c067000505f6209800282f7107c001417793ce000a0bac221000505ce624800282e317dc001416b8bca000a0b2c63f0005058e2f7800282b71adc001415383d2000a034c0690005053618b800282970594001414995ba000a0a3c6db0005)) (q (ReplayFast.packedGroup 6 0x245a008c00b122e001c00a8129073203e400d400b800e002c06a8003003d002e00a8353002a0d540038037000a03940bb802d00da05fc02b800f00321ba421e8155049604d40514007802a0d6c005801506a2004448b8007039d006e1038a5c802300541a9800b8016245c00a814711be004449a8007040e2974653817701ca030c078400b802a0d5446f8015025a245c0058c75002a004424a800703c5002e17e8037000e00140bb80e501c6033c016806d01820aa40ce400986a20052003c003029e237c00389170416005401088bd110a071c01880050012002c48689b50a2a027a005c021117e20ac004835100e9002609681951401001e00180070da6002c0c886f71212185438288bd107622d444a873f0012006c0b780148037001c0028191121218541fc803701ca05dc167802d077a01b402b800f0b62026c4868ebb0faa1202005c0030da61cfc38183930016001c002803700b203940bb82cf01c601bc0bf86c108ce01cc1c14009800600240a7400d800a0b3c01340098012245c10580030da6237c0048917002a00c4684851d059a01d41a8800c802b000c483400d800a039416780a301c601b467b80288013001c00188df1a121b4c0048191156622f441d89090c2a1cfc006890d0dea001c0728b0f0145003600180090e7e1bd400384770986064c002819107f200dc0bb8057102614dc009400980061cfc369870307260024005c0031b290026003800501c6016407282cf08760252001c2fd01a2000c0058045000603bc003800300160b4c37880091212237c30a800505b205f40868015062a240c57588b5117a20ec006801b121a0fb4075845503de2b4c1af816c80370b4c2b9818b1b090036001800c8017000c0b3800b0006049c18a8ab3116a001c00486f11212237c481861507da11540f7875501bd00363c780e500b20ef4226840d006a028a005c003121a082c48b800b06ae059c3c781e505b200345de8902801b001c10589170012242430a86f10e0a22d446788df0f1e0d34193890500c60baa005c00705b2082c0028009121218541fc803701ca05dc4ed83bd0d1a002c0068023166a05fc0e9400d800e245c38e86f111be1c140c488b70ab6260c0cb890b09662d72005c78f00b21194002824307362da40054003801a051c00181fd00621d1a006c00d01a100660b980c100a900360068023001a000c003821f0012001416c80190842099c72c4019800e087c004800505b20ee4210824703a500360068209001a000c09e8916801b000c00680070de2002448b890911be185410f8705117a22141a78cd3120a156c0c5400d80060132005c0250015000e0a280d1001a000c00386f70012245c48485230c2a1c14256865700320d341ab8905116a233c0028078801b003448b801b06ae061a00dc0030033120c005c00905b2002a006c0070dee000c18a8709117a221445b898f130622d446789bf117e120c00489171206242446f808d0e3a148c00e80e70cce195c00282d90016151c337827b0cba0a0404380428007242c00c800d028e001401887890582006c16f8002805b00fc10d80568033242c0068019122900a6003817701ca028c01b817f00da014c1c18e668033001c00282d900321bdc00483f9122e242430a8b3b0e0a243445a88cf0052003c07a80a50dd22d92006c145001a242a005c177000a002a013c007006e05dc14588db049d003648b800701a2002448486150dee1c1445e8885107622d4467871d059a001416c800d0272009c29484ad06ae195c0bb81630526028c0258064804f001c264811308ee034400489090c2a1bdc1d180d503ba110421e849f028622cc28a8397085a0ef401a8295031e18f42068bff00f9003600382d9000a034400489090c2a1bdc38288bd110a237c006825306ae113401b81770d860a2c0bf8178801b03440028025069a24141668477004e0aa401f80330019009e00380d100120014012834d120a0b6448486150dee009c28a83970a7a12b404a842d0cae00e40bf81370e721b0c052808510b6140c3c984070681009e00382d9001200b43c98105004e07840298b4b11b60952013c00705b236d426581db01122892012c00705b2002401b80e502ee0a4c036828b00b6236c0298250801300243c481328037051c3c480310606017c16f80128013002448b4015821e0172004c01500120d5c048401585fa245c00a801b0011005648b8009004a034400a890b003a237c29481bd096624345be862510b20d3c441890519a606ac2ad821f022d007648583150ca222fc46f802f1205005600e8009004a009c1ab8014804f001c4ad83150e1222fc45e87ad110a237c0038027037a094c4868903089a03ac4d280ec804b009448b402f8f5a01da012c02500120d5c00e830502ee08d40588c07001e0bb45b240258012129401280d111be242c08d8902804b05ec26280bf004e002400e80af01b602b40d4849b02d20d5c012400985fa00240938009012203cc04c807f085a00ec13940098012008c0ee8007003a01446da82d903b50026004802f04e50026004801d060a05dc1278c0704722da413482ca801300bc1398915062a00bc0048917060a001c29186f10e1222dc4c188bd110a22d44078177003a240c46f890505c22fd439188c70cae0a2c02a88db077a02844f58db70912) (ReplayFast.packedGroup 2 0xd10002000c004801502de000400a802b000a000c0038e851a6a101c04e86d5019a005c0c140058002000c0028009822a082a002c0030dea00340038005059e01a4059800e8003006410580d1002200240038019002a002c05e8001000a039407b802d00de004c221853b108a0b3400d40198016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h30 h44 h58 h64 h84 h90 h92 h120 h122 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),Z1822,Z2632⟩,⟨⟨(R u7 Z342 7),Z3759,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1096 30),(R u121 Z2109 121),(R u120 Z2795 120)⟩,⟨⟨Z526,Z4015,Z526,Z526⟩,Z1355,(R u37 Z2290 37),(R u57 Z3015 57)⟩,⟨Z700,Z1582,(R Z2432 u103 103),Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3604,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z903 84),Z1870,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z389 1),Z3816,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),(R Z2168 u122 122),(R u120 Z2839 120)⟩,⟨⟨Z563,Z4049,Z563,Z563⟩,(R Z1393 u123 123),Z2340,(R u57 Z3111 57)⟩,⟨(R u71 Z739 71),Z1605,Z2479,Z3325⟩⟩,⟨⟨⟨Z178,Z3663,Z178,Z178⟩,(R Z969 u67 67),(R u101 Z1936 101),(R u37 Z2712 37)⟩,⟨⟨Z451,Z3866,Z451,Z451⟩,(R u84 Z1209 84),(R Z2222 u123 123),(R u120 Z2907 120)⟩,⟨⟨(R Z597 u92 92),Z4112,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1498 u94 94),Z2366,(R u30 Z3178 30)⟩,⟨Z774,Z1726,(R u121 Z2525 121),Z3390⟩⟩,⟨⟨⟨Z291,Z3716,Z291,Z291⟩,Z1054,Z2055,Z2771⟩,⟨⟨Z493,Z3943,Z493,Z493⟩,(R u57 Z1248 57),Z2265,(R u121 Z2939 121)⟩,⟨(R Z646 u69 69),Z1554,Z2386,Z3245⟩,⟨Z798,(R Z1759 u97 97),(R Z2588 u122 122),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z851 65),(R Z1842 u44 44),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z361 71),Z3764,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1123 u94 94),(R (R Z2138 u44 44) u58 58),Z2799⟩,⟨⟨Z535,(R (R Z4022 u26 26) u90 90),Z535,Z535⟩,Z1364,(R u101 Z2310 101),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨(R Z704 u94 94),Z1586,Z2439,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,Z928,(R u101 Z1892 101),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z402 1),Z3824,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1167 71),(R Z2191 u44 44),(R Z2858 u103 103)⟩,⟨⟨(R Z571 u44 44),Z4059,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1413,Z2345,(R u57 Z3118 57)⟩,⟨(R u71 Z746 71),(R u30 Z1618 30),Z2484,Z3333⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3670,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1002 84),(R u101 Z1940 101),(R u101 Z2729 101)⟩,⟨⟨(R Z461 u26 26),Z3875,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u120 (R u84 Z1215 84) 120),Z2253,(R u120 Z2911 120)⟩,⟨⟨(R Z621 u5 5),Z4137,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1504 30),Z2370,(R (R Z3207 u94 94) u122 122)⟩,⟨Z778,Z1732,Z2541,Z3413⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3722,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1064,Z2064,(R Z2777 u56 56)⟩,⟨⟨Z500,Z3957,Z500,Z500⟩,(R u121 Z1274 121),Z2269,(R u121 Z2943 121)⟩,⟨Z652,Z1560,Z2394,(R Z3259 u123 123)⟩,⟨Z802,(R Z1763 u97 97),(R Z2592 u122 122),Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z35,Z35⟩,Z864,Z1851,Z2649⟩,⟨⟨(R u71 Z365 71),Z3780,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),Z2145,Z2821⟩,⟨⟨(R Z545 u67 67),(R (R Z4028 u26 26) u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1378,(R u101 Z2317 101),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u7 Z714 7),Z1591,(R (R Z2458 u44 44) u64 64),Z3313⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1906 37),(R u84 Z2688 84)⟩,⟨⟨(R u65 Z421 65),Z3835,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1174 71),Z2197,(R u120 Z2890 120)⟩,⟨⟨Z577,Z4071,Z577,Z577⟩,Z1484,Z2351,(R u121 Z3138 121)⟩,⟨Z754,(R (R Z1653 u92 92) u94 94),Z2488,Z3352⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3703,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1019 84),Z2026,(R u101 Z2742 101)⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,Z1222,Z2257,(R u57 Z2922 57)⟩,⟨⟨Z629,Z4142,Z629,Z629⟩,(R u30 Z1514 30),Z2374,Z3225⟩,⟨Z787,Z1750,(R Z2562 u58 58),Z3424⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3743,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1073 u69 69),(R u57 Z2076 57),Z2784⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,(R u121 Z1280 121),Z2273,(R u57 Z3001 57)⟩,⟨(R u30 Z671 30),Z1565,Z2411,Z3291⟩,⟨Z809,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2600,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3599,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z887 u20 20),Z1866,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z369 71),Z3789,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),Z2158,(R u120 Z2833 120)⟩,⟨⟨Z552,(R (R Z4033 u26 26) u90 90),Z552,Z552⟩,(R (R Z1389 u92 92) u123 123),Z2332,(R (R Z3104 u92 92) u122 122)⟩,⟨(R u7 Z725 7),Z1597,Z2465,Z3321⟩⟩,⟨⟨⟨Z156,Z3654,Z156,Z156⟩,(R u84 Z948 84),(R u37 Z1913 37),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z436,Z3860,Z436,Z436⟩,Z1184,(R Z2217 u123 123),(R u120 Z2901 120)⟩,⟨⟨(R Z593 u92 92),Z4077,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1494 u94 94),Z2359,(R u121 Z3149 121)⟩,⟨Z768,(R Z1657 u92 92),(R u57 Z2499 57),Z3384⟩⟩,⟨⟨⟨Z285,Z3710,Z285,Z285⟩,Z1023,(R u120 Z2051 120),Z2758⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,(R u120 (R u84 Z1226 84) 120),Z2261,(R u57 Z2926 57)⟩,⟨⟨Z637,Z4156,Z637,Z637⟩,(R u30 (R Z1521 u26 26) 30),Z2379,(R Z3233 u64 64)⟩,⟨Z794,Z1754,(R Z2567 u58 58),Z3432⟩⟩,⟨⟨⟨Z334,Z3752,Z334,Z334⟩,(R u30 Z1087 30),(R u121 Z2096 121),(R u120 Z2791 120)⟩,⟨⟨Z520,Z4005,Z520,Z520⟩,Z1346,(R u37 Z2278 37),(R u57 Z3011 57)⟩,⟨Z682,Z1571,Z2420,(R u120 Z3295 120)⟩,⟨(R u1 Z821 1),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2616,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),Z1831,Z2639⟩,⟨⟨(R u7 Z343 7),Z3760,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,Z2117,Z2796⟩,⟨⟨Z529,(R (R Z4017 u26 26) u90 90),Z529,Z529⟩,Z1358,Z2299,Z3052⟩,⟨(R Z701 u94 94),Z1583,(R Z2433 u103 103),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z906 84),(R u37 Z1885 37),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u1 Z395 1),Z3820,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1161 71),(R Z2169 u122 122),(R u120 Z2841 120)⟩,⟨⟨(R Z568 u44 44),Z4050,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1400,Z2341,(R u57 Z3112 57)⟩,⟨(R u71 Z740 71),Z1606,Z2480,Z3327⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3665,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z997 84),(R u101 Z1937 101),(R u37 Z2714 37)⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,Z1210,Z2250,(R u120 Z2908 120)⟩,⟨⟨(R Z598 u92 92),Z4113,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1499,Z2367,(R (R Z3179 u58 58) u64 64)⟩,⟨Z775,Z1727,(R u121 Z2529 121),Z3394⟩⟩,⟨⟨⟨Z293,Z3718,Z293,Z293⟩,Z1056,(R u120 Z2056 120),Z2772⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,(R u57 Z1250 57),Z2266,(R u121 Z2940 121)⟩,⟨(R Z647 u69 69),Z1557,Z2388,Z3246⟩,⟨Z799,(R Z1760 u97 97),(R Z2589 u122 122),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z853 65),(R Z1843 u44 44),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3775,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1124 u94 94),(R (R Z2140 u44 44) u58 58),Z2804⟩,⟨⟨Z538,(R (R Z4025 u26 26) u90 90),Z538,Z538⟩,Z1365,(R u101 Z2311 101),(R (R Z3076 u44 44) u58 58)⟩,⟨Z705,Z1588,Z2444,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,(R u101 Z1901 101),(R u120 Z2685 120)⟩,⟨⟨Z410,Z3825,Z410,Z410⟩,(R u71 Z1169 71),(R Z2193 u44 44),(R u120 Z2887 120)⟩,⟨⟨(R Z572 u44 44),Z4063,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1447,Z2346,(R u121 Z3132 121)⟩,⟨(R u71 Z748 71),(R Z1631 u64 64),Z2485,Z3337⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3689,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1009 84),Z1957,(R u101 Z2732 101)⟩,⟨⟨(R Z465 u26 26),Z3876,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u84 Z1219 84),Z2254,(R u57 Z2919 57)⟩,⟨⟨(R Z623 u5 5),Z4138,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1508 30),Z2371,(R (R Z3209 u94 94) u122 122)⟩,⟨Z779,(R Z1734 u33 33),Z2544,Z3415⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3724,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1067,(R u57 Z2067 57),(R u120 Z2780 120)⟩,⟨⟨Z503,Z3958,Z503,Z503⟩,(R u121 Z1276 121),Z2270,(R u121 Z2944 121)⟩,⟨(R u30 Z655 30),Z1562,Z2401,(R Z3260 u123 123)⟩,⟨Z803,Z1765,(R Z2593 u122 122),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,Z1852,Z2650⟩,⟨⟨(R u71 Z366 71),Z3782,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),Z2148,Z2824⟩,⟨⟨Z546,(R (R Z4029 u26 26) u90 90),Z546,Z546⟩,Z1381,Z2325,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z716 7),Z1592,(R (R Z2460 u44 44) u64 64),Z3317⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,(R u84 Z944 84),(R u37 Z1907 37),(R u84 Z2689 84)⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1175 71),Z2203,(R u120 Z2894 120)⟩,⟨⟨Z579,Z4073,Z579,Z579⟩,Z1485,Z2354,(R u121 Z3142 121)⟩,⟨Z758,(R (R Z1654 u92 92) u94 94),(R u57 Z2490 57),Z3359⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3706,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R u84 Z1020 84) u92 92),Z2029,(R u101 Z2745 101)⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,(R u120 Z1223 120),Z2258,(R u57 Z2923 57)⟩,⟨⟨Z631,Z4144,Z631,Z631⟩,(R u30 Z1515 30),Z2375,Z3226⟩,⟨Z788,Z1751,(R Z2563 u58 58),Z3425⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3745,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R u57 Z2080 57),Z2786⟩,⟨⟨(R Z514 u3 3),(R (R Z3999 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1282 u90 90),Z2274,(R u57 Z3002 57)⟩,⟨Z674,Z1566,Z2414,(R u120 Z3292 120)⟩,⟨Z811,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2606,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3601,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z891 84),Z1867,Z2676⟩,⟨⟨(R u71 Z370 71),Z3791,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R Z2164 u122 122),(R u120 Z2834 120)⟩,⟨⟨Z554,Z4035,Z554,Z554⟩,(R (R Z1390 u92 92) u123 123),Z2333,Z3105⟩,⟨Z728,Z1598,Z2469,Z3322⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,(R u84 Z950 84),(R u101 Z1932 101),(R u84 Z2693 84)⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,Z1196,(R Z2219 u123 123),(R u120 Z2902 120)⟩,⟨⟨Z594,Z4105,Z594,Z594⟩,(R Z1495 u94 94),Z2361,(R u121 Z3150 121)⟩,⟨Z770,(R (R Z1658 u92 92) u94 94),(R u121 Z2516 121),Z3385⟩⟩,⟨⟨⟨Z287,Z3712,Z287,Z287⟩,(R Z1046 u5 5),Z2052,Z2760⟩,⟨⟨(R Z487 u90 90),Z3939,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u120 (R u84 Z1227 84) 120),Z2262,(R u57 Z2927 57)⟩,⟨⟨Z638,Z4159,Z638,Z638⟩,(R u30 (R Z1523 u26 26) 30),Z2382,(R Z3234 u64 64)⟩,⟨Z795,Z1755,Z2573,Z3433⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3756,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1091 30),(R u121 Z2100 121),(R u120 Z2792 120)⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,Z1347,(R u37 Z2281 37),(R u57 Z3012 57)⟩,⟨Z687,Z1572,Z2424,Z3296⟩,⟨(R u1 Z823 1),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2618,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z845 65),(R Z1839 u44 44),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z344 7),Z3762,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,Z2124,Z2797⟩,⟨⟨Z531,(R (R Z4018 u26 26) u90 90),Z531,Z531⟩,Z1362,(R u101 Z2304 101),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨(R Z702 u94 94),Z1584,(R Z2434 u103 103),Z3302⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u84 Z2682 84)⟩,⟨⟨(R u1 Z396 1),Z3821,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1163 71),Z2170,Z2843⟩,⟨⟨(R Z569 u44 44),Z4056,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1401,Z2342,(R u57 Z3116 57)⟩,⟨(R u71 Z742 71),(R u30 Z1607 30),Z2482,Z3328⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3666,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z999 84),(R u101 Z1938 101),(R u37 Z2716 37)⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,(R u120 Z1212 120),Z2251,(R u120 Z2909 120)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,(R u30 Z1502 30),Z2368,(R Z3205 u122 122)⟩,⟨Z776,Z1728,(R u121 Z2532 121),Z3397⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3719,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1058,(R u120 Z2057 120),Z2773⟩,⟨⟨Z497,Z3945,Z497,Z497⟩,(R u57 Z1251 57),Z2267,(R u121 Z2941 121)⟩,⟨(R Z649 u69 69),Z1558,Z2389,Z3257⟩,⟨Z800,(R Z1761 u97 97),Z2590,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3560,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z854 65),(R Z1844 u44 44),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z363 71),Z3776,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1125,(R (R Z2141 u44 44) u58 58),Z2806⟩,⟨⟨(R Z540 u67 67),(R (R Z4026 u26 26) u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1366,(R u101 Z2313 101),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u7 Z710 7),Z1589,(R (R Z2456 u44 44) u64 64),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,Z935,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1171 71),(R Z2194 u44 44),(R u120 Z2888 120)⟩,⟨⟨Z574,Z4067,Z574,Z574⟩,(R u30 Z1449 30),Z2347,(R u121 Z3136 121)⟩,⟨(R u71 Z749 71),Z1641,Z2486,Z3339⟩⟩,⟨⟨⟨Z185,Z3696,Z185,Z185⟩,(R (R u84 Z1017 84) u92 92),Z2011,(R u101 Z2734 101)⟩,⟨⟨Z467,Z3877,Z467,Z467⟩,(R u84 Z1220 84),Z2255,(R u57 Z2920 57)⟩,⟨⟨Z626,Z4139,Z626,Z626⟩,(R u30 Z1509 30),Z2372,(R (R Z3210 u94 94) u122 122)⟩,⟨Z782,(R Z1735 u33 33),Z2548,Z3417⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3733,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1070 u69 69),(R u57 Z2070 57),(R u120 Z2781 120)⟩,⟨⟨Z505,(R (R Z3962 u26 26) u90 90),Z505,Z505⟩,(R u121 Z1277 121),Z2271,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u30 Z664 30),Z1563,(R Z2408 u39 39),(R Z3262 u123 123)⟩,⟨Z804,Z1773,Z2594,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,Z1859,Z2655⟩,⟨⟨(R u71 Z367 71),Z3784,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,Z2152,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z547,(R (R Z4031 u26 26) u90 90),Z547,Z547⟩,Z1384,Z2329,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z720 7),Z1594,(R (R Z2461 u44 44) u64 64),Z3318⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,(R u84 Z945 84),(R u37 Z1908 37),(R u120 Z2690 120)⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,Z2205,(R u120 Z2899 120)⟩,⟨⟨Z581,Z4074,Z581,Z581⟩,Z1487,Z2356,(R u121 Z3143 121)⟩,⟨Z759,(R (R Z1655 u92 92) u94 94),(R u57 Z2493 57),Z3372⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3707,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R u84 Z1021 84) u92 92),(R (R Z2034 u39 39) u56 56),Z2748⟩,⟨⟨Z479,Z3883,Z479,Z479⟩,(R u120 Z1224 120),Z2259,(R u57 Z2924 57)⟩,⟨⟨Z632,Z4145,Z632,Z632⟩,(R u30 Z1516 30),Z2376,Z3231⟩,⟨Z790,Z1752,(R Z2565 u58 58),Z3427⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3746,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,(R Z2086 u33 33),Z2788⟩,⟨⟨(R Z515 u3 3),Z4001,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1341,Z2275,(R u57 Z3003 57)⟩,⟨Z679,Z1568,Z2415,Z3293⟩,⟨(R u1 Z814 1),Z1799,Z2613,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z894 84),Z1868,(R u84 Z2677 84)⟩,⟨⟨Z386,Z3803,Z386,Z386⟩,(R u7 Z1148 7),(R Z2166 u122 122),(R u120 Z2836 120)⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,(R (R Z1391 u92 92) u123 123),Z2335,(R u57 Z3106 57)⟩,⟨(R u71 Z733 71),Z1603,Z2470,Z3323⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3658,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z952 84),(R u101 Z1933 101),Z2700⟩,⟨⟨Z444,Z3863,Z444,Z444⟩,(R (R Z1204 u20 20) u56 56),(R Z2220 u123 123),(R u120 Z2903 120)⟩,⟨⟨(R Z595 u92 92),Z4106,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1496 u94 94),Z2362,Z3155⟩,⟨Z771,Z1712,(R u121 Z2519 121),Z3386⟩⟩,⟨⟨⟨Z288,Z3713,Z288,Z288⟩,Z1050,(R u120 Z2053 120),Z2762⟩,⟨⟨(R Z490 u90 90),Z3941,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u120 Z1228 120),Z2263,(R u57 Z2928 57)⟩,⟨⟨Z641,Z4161,Z641,Z641⟩,(R u30 (R Z1525 u26 26) 30),Z2383,(R Z3235 u64 64)⟩,⟨Z796,Z1756,Z2577,Z3437⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3757,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1093 30),(R u121 Z2102 121),(R u120 Z2793 120)⟩,⟨⟨Z523,Z4009,Z523,Z523⟩,Z1352,(R u37 Z2284 37),(R u57 Z3013 57)⟩,⟨Z696,Z1580,Z2427,(R u120 Z3298 120)⟩,⟨(R u1 Z825 1),Z1818,Z2619,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3545,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z849 65),(R Z1840 u44 44),(R Z2642 u123 123)⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,Z1121,Z2126,Z2798⟩,⟨⟨Z532,(R (R Z4019 u26 26) u90 90),Z532,Z532⟩,Z1363,(R u101 Z2307 101),(R (R Z3074 u58 58) u64 64)⟩,⟨(R Z703 u94 94),Z1585,Z2435,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,(R u101 Z1891 101),(R u84 Z2683 84)⟩,⟨⟨(R u1 Z401 1),Z3823,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1165 71),Z2185,Z2850⟩,⟨⟨(R Z570 u44 44),Z4057,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1404,Z2343,(R u57 Z3117 57)⟩,⟨(R u71 Z745 71),(R u30 Z1609 30),Z2483,Z3331⟩⟩,⟨⟨⟨Z182,Z3668,Z182,Z182⟩,(R u84 Z1000 84),(R u101 Z1939 101),Z2722⟩,⟨⟨Z458,Z3874,Z458,Z458⟩,(R u84 Z1213 84),Z2252,(R u120 Z2910 120)⟩,⟨⟨(R Z620 u5 5),Z4134,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1503 30),Z2369,(R (R Z3206 u94 94) u122 122)⟩,⟨Z777,Z1729,(R Z2537 u97 97),Z3401⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3721,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1060,(R Z2059 u103 103),(R Z2776 u56 56)⟩,⟨⟨Z499,Z3951,Z499,Z499⟩,(R Z1256 u26 26),Z2268,(R u121 Z2942 121)⟩,⟨(R Z651 u69 69),Z1559,Z2392,(R Z3258 u123 123)⟩,⟨Z801,(R Z1762 u97 97),(R Z2591 u122 122),Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3572,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z859,Z1848,Z2647⟩,⟨⟨(R u71 Z364 71),Z3778,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1126 u94 94),(R (R Z2143 u44 44) u58 58),Z2817⟩,⟨⟨(R Z541 u67 67),(R (R Z4027 u26 26) u90 90),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1367,(R u101 Z2316 101),Z3095⟩,⟨(R u7 Z713 7),Z1590,(R Z2457 u44 44),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z938 u3 3) u20 20),Z1905,Z2687⟩,⟨⟨(R u65 Z418 65),Z3833,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1172 71),(R Z2195 u44 44),(R u120 Z2889 120)⟩,⟨⟨Z576,Z4070,Z576,Z576⟩,Z1473,Z2348,(R u121 Z3137 121)⟩,⟨(R u71 Z751 71),Z1642,Z2487,Z3351⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3701,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R u84 Z1018 84) u92 92),Z2022,(R u101 Z2736 101)⟩,⟨⟨Z470,Z3880,Z470,Z470⟩,(R u120 (R u84 Z1221 84) 120),Z2256,(R u57 Z2921 57)⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,(R u30 Z1510 30),Z2373,Z3211⟩,⟨Z785,Z1749,Z2560,Z3420⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3735,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u120 Z2783 120)⟩,⟨⟨Z509,Z3977,Z509,Z509⟩,(R u121 Z1279 121),Z2272,(R u57 Z3000 57)⟩,⟨(R u30 Z668 30),Z1564,Z2409,(R Z3263 u123 123)⟩,⟨Z808,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2597,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z885 u20 20) u26 26),Z1865,Z2661⟩,⟨⟨(R u71 Z368 71),Z3787,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),Z2154,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z549,(R (R Z4032 u26 26) u90 90),Z549,Z549⟩,(R Z1388 u92 92),Z2330,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z723 7),Z1595,Z2463,Z3319⟩⟩,⟨⟨⟨Z152,Z3645,Z152,Z152⟩,(R u84 Z947 84),(R u37 Z1910 37),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨(R u65 Z430 65),Z3859,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1182,Z2209,(R u120 Z2900 120)⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1490,Z2358,(R u121 Z3144 121)⟩,⟨Z765,(R Z1656 u94 94),(R u57 Z2497 57),Z3382⟩⟩,⟨⟨⟨Z284,Z3708,Z284,Z284⟩,(R (R u84 Z1022 84) u92 92),(R u120 Z2049 120),Z2753⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,(R u84 Z1225 84),Z2260,(R u57 Z2925 57)⟩,⟨⟨Z635,Z4146,Z635,Z635⟩,(R u30 Z1520 30),Z2377,(R Z3232 u64 64)⟩,⟨Z791,Z1753,(R Z2566 u58 58),Z3430⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3750,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u30 Z1081 30),(R u121 Z2093 121),(R u120 Z2790 120)⟩,⟨⟨(R Z519 u3 3),Z4002,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1344,Z2276,(R u57 Z3010 57)⟩,⟨Z680,Z1569,Z2418,Z3294⟩,⟨(R u1 Z819 1),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2615,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3603,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z902 84),Z1869,(R u120 Z2678 120)⟩,⟨⟨Z387,Z3805,Z387,Z387⟩,(R u7 Z1149 7),(R Z2167 u122 122),(R u120 Z2837 120)⟩,⟨⟨Z560,Z4042,Z560,Z560⟩,(R (R Z1392 u92 92) u123 123),Z2336,(R u57 Z3110 57)⟩,⟨(R u71 Z736 71),Z1604,Z2471,Z3324⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3661,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z958,(R u101 Z1934 101),(R u37 Z2703 37)⟩,⟨⟨Z447,Z3864,Z447,Z447⟩,(R (R Z1205 u20 20) u56 56),(R Z2221 u123 123),(R u120 Z2906 120)⟩,⟨⟨(R Z596 u92 92),Z4108,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1497 u94 94),Z2365,Z3158⟩,⟨Z773,Z1724,(R u121 Z2523 121),Z3388⟩⟩,⟨⟨⟨Z290,Z3715,Z290,Z290⟩,Z1051,(R u120 Z2054 120),Z2770⟩,⟨⟨(R Z491 u90 90),(R (R Z3942 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1235,Z2264,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z644,Z4165,Z644,Z644⟩,Z1553,Z2385,(R Z3236 u64 64)⟩,⟨Z797,Z1758,Z2586,Z3439⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3758,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1094 30),(R u121 Z2106 121),(R u120 Z2794 120)⟩,⟨⟨Z525,Z4011,Z525,Z525⟩,Z1353,(R u37 Z2287 37),(R u57 Z3014 57)⟩,⟨(R Z699 u94 94),Z1581,(R Z2430 u103 103),(R u120 Z3299 120)⟩,⟨(R u1 Z827 1),Z1819,Z2630,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
