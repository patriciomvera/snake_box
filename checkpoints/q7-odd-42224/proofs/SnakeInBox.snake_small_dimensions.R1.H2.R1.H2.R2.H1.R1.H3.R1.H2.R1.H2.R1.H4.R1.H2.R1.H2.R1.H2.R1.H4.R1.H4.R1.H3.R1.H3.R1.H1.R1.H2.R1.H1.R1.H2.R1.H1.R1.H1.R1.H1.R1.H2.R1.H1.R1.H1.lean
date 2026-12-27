import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1488060 : Store4 := (node (node (node (node (node (lf 155653) (lf 5167980613) (lf 572022031244836926) (lf 155653)) (node (lf 12147957909) (lf 531476438915268630) (lf 3293515) (lf 12147957909)) (node (lf 1351843) (lf 486445941139456068) (lf 139651399532616) (lf 1351843)) (node (lf 1450033) (lf 69826438291503) (lf 1450033) (lf 1450033))) (node (node (lf 22541666164741) (lf 44535120453701) (lf 3252619) (lf 22541666164741)) (node (lf 17593863946248) (lf 6376104027) (lf 3252619) (lf 17593863946248)) (node (lf 99517145063557) (lf 9076843046387410583718) (lf 99517145063557) (lf 99517145063557)) (node (lf 1482805) (lf 974947) (lf 1482805) (lf 1482805))) (node (node (lf 9731940485) (lf 1679437) (lf 3178785) (lf 9731940485)) (node (lf 1810593) (lf 69825498701911) (lf 125355600674856) (lf 1810593)) (node (lf 11745419427) (lf 860233) (lf 11745419427) (lf 11745419427)) (node (lf 16510140566) (lf 974951) (lf 16510140566) (lf 16510140566))) (node (node (lf 10805715081) (lf 123709085556881) (lf 3211583) (lf 10805715081)) (node (lf 53330676293657) (lf 141302345490653) (lf 123157382692916) (lf 53330676293657)) (node (lf 8560118009301034107016) (lf 1958123) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1581121) (lf 2072701) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1409359877) (lf 11953940561512800755716) (lf 140204243271902) (lf 1409359877)) (node (lf 17044108140563) (lf 122610110881943) (lf 3244369) (lf 17044108140563)) (node (lf 29139809902627) (lf 1062977070778040516) (lf 138553498501216) (lf 29139809902627)) (node (lf 35737416572945) (lf 139654017663150) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 40134926016521) (lf 44535120437257) (lf 3350935) (lf 40134926016521)) (node (lf 119307280507029) (lf 8389369947) (lf 1245208) (lf 119307280507029)) (node (lf 810740302977712260) (lf 7047274597) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 32988906012708) (lf 1007699) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 385041) (lf 6241755205) (lf 3326241) (lf 385041)) (node (lf 2214846487) (lf 12913153249393756520478) (lf 1474612) (lf 2214846487)) (node (lf 1384489) (lf 128108608659657) (lf 1384489) (lf 1384489)) (node (lf 12953526441) (lf 7986798679) (lf 12953526441) (lf 12953526441))) (node (node (lf 7674638256168252833928) (lf 679955) (lf 3350935) (lf 7674638256168252833928)) (node (lf 10805780625) (lf 6913040483) (lf 139650057355316) (lf 10805780625)) (node (lf 15704899746) (lf 8389501029) (lf 15704899746) (lf 15704899746)) (node (lf 35738221944865) (lf 68727664771132) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 4630814725) (lf 56630687899719) (lf 141304224555201) (lf 4630814725)) (node (lf 14429659287) (lf 8191327264458147414166) (lf 3211615) (lf 14429659287)) (node (lf 55528894308389) (lf 1892455) (lf 139653278580836) (lf 55528894308389)) (node (lf 11215908654132681310224) (lf 7449747505) (lf 11215908654132681310224) (lf 11215908654132681310224))) (node (node (lf 84122371432581) (lf 7969930299079227113608) (lf 3211535) (lf 84122371432581)) (node (lf 119309428007061) (lf 8389369933) (lf 126454038577176) (lf 119309428007061)) (node (lf 25841275035683) (lf 860263) (lf 25841275035683) (lf 25841275035683)) (node (lf 12349513892) (lf 679987) (lf 12349513892) (lf 12349513892))) (node (node (lf 1187857) (lf 1712209) (lf 3211559) (lf 1187857)) (node (lf 6375596055) (lf 17047486687) (lf 1835104) (lf 6375596055)) (node (lf 468400752277372936) (lf 128108541542568) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 864792845361676440) (lf 16577781975) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 1220629) (lf 6174687300) (lf 3211591) (lf 1220629)) (node (lf 15100813457) (lf 13060772241828668530722) (lf 125357211287616) (lf 15100813457)) (node (lf 4228243495) (lf 139104127639781) (lf 4228243495) (lf 4228243495)) (node (lf 35738154827808) (lf 16980476124) (lf 35738154827808) (lf 35738154827808)))) (node (node (node (lf 13221798021) (lf 127008023060679) (lf 141304157438144) (lf 13221798021)) (node (lf 18143619768329) (lf 123709622509721) (lf 3228003) (lf 18143619768329)) (node (lf 10773348927598900822020) (lf 4353900032388126785574) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97318457376912) (lf 60480387940400) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 92919001391241) (lf 876635) (lf 3211543) (lf 92919001391241)) (node (lf 7969822190145161576596) (lf 16980353229) (lf 105564391079976) (lf 7969822190145161576596)) (node (lf 1324114368627269666) (lf 860261) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12349390998) (lf 1859795) (lf 12349390998) (lf 12349390998))) (node (node (lf 3288604689) (lf 53331750363153) (lf 3178801) (lf 3288604689)) (node (lf 53328528793625) (lf 53332622934096) (lf 2080894) (lf 53328528793625)) (node (lf 128105521160359) (lf 7449960547) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823350956079) (lf 8389615723) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 1677893637) (lf 1761367) (lf 3342663) (lf 1677893637)) (node (lf 1008911880453030032) (lf 15504007331) (lf 117661166649416) (lf 1008911880453030032)) (node (lf 11879702695) (lf 8523735143) (lf 11879702695) (lf 11879702695)) (node (lf 140750441873584) (lf 572024230805094494) (lf 140750441873584) (lf 140750441873584))))) (node (node (node (node (lf 141839281831940) (lf 6778593349) (lf 141304358887647) (lf 141839281831940)) (node (lf 12147925125) (lf 122610110882003) (lf 3342667) (lf 12147925125)) (node (lf 1368227) (lf 486445941139456036) (lf 126458199326806) (lf 1368227)) (node (lf 35737416622121) (lf 140203773485287) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 40134925950981) (lf 40136939708425) (lf 3285391) (lf 40134925950981)) (node (lf 17593863929864) (lf 1810525) (lf 3187075) (lf 17593863929864)) (node (lf 125906229469349) (lf 9076870068535266164902) (lf 125906229469349) (lf 125906229469349)) (node (lf 33538661834789) (lf 974931) (lf 33538661834789) (lf 33538661834789))) (node (node (lf 13758505101) (lf 5436448837) (lf 3211553) (lf 13758505101)) (node (lf 1810581) (lf 69825498701855) (lf 126455112319016) (lf 1810581)) (node (lf 15503515811) (lf 860201) (lf 15503515811) (lf 15503515811)) (node (lf 12953526453) (lf 974935) (lf 12953526453) (lf 12953526453))) (node (node (lf 11879456905) (lf 1728595) (lf 3244351) (lf 11879456905)) (node (lf 53330676293649) (lf 141302345474265) (lf 125356405981236) (lf 53330676293649)) (node (lf 1433763) (lf 1941613) (lf 1433763) (lf 1433763)) (node (lf 35738356260913) (lf 68726792364093) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 2483101701) (lf 112713432342661) (lf 141304359002337) (lf 2483101701)) (node (lf 1252017190694215698) (lf 122609976631447) (lf 3178845) (lf 1252017190694215698)) (node (lf 55528088969251) (lf 1062977070778040484) (lf 139653010145376) (lf 55528088969251)) (node (lf 4362477609) (lf 7449976937) (lf 4362477609) (lf 4362477609))) (node (node (lf 40134926082057) (lf 468418346611163204) (lf 3178761) (lf 40134926082057)) (node (lf 88520954929289) (lf 6510321741) (lf 105563317338136) (lf 88520954929289)) (node (lf 1026919682362613922) (lf 7047274597) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 32988906012692) (lf 1007667) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 148437157003280) (lf 7315497029) (lf 3178789) (lf 148437157003280)) (node (lf 4228128799) (lf 12913288357382577635358) (lf 1572928) (lf 4228128799)) (node (lf 26940786647049) (lf 128108608659625) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526425) (lf 17114783975) (lf 12953526425) (lf 12953526425))) (node (node (lf 1543675923) (lf 1753299) (lf 3178821) (lf 1543675923)) (node (lf 12953329817) (lf 7181475939) (lf 109964048269376) (lf 12953329817)) (node (lf 1433647) (lf 7315693645) (lf 1433647) (lf 1433647)) (node (lf 35738289143856) (lf 68726725247036) (lf 35738289143856) (lf 35738289143856)))) (node (node (node (lf 11074084997) (lf 179226167279687) (lf 141304291885280) (lf 11074084997)) (node (lf 14362542231) (lf 9076770979996205891734) (lf 3277151) (lf 14362542231)) (node (lf 55528088969221) (lf 61029808136231) (lf 138553901154406) (lf 55528088969221)) (node (lf 106114751783081) (lf 7315529777) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 110510650499205) (lf 8560226109437932765320) (lf 3244303) (lf 110510650499205)) (node (lf 119309428072601) (lf 12839492374438441861196) (lf 138548666662936) (lf 119309428072601)) (node (lf 56627600613411) (lf 7047274537) (lf 56627600613411) (lf 56627600613411)) (node (lf 12349513876) (lf 549504032302579762) (lf 12349513876) (lf 12349513876))) (node (node (lf 2214731785) (lf 53331750395977) (lf 3227943) (lf 2214731785)) (node (lf 6375858207) (lf 17047478486) (lf 1867876) (lf 6375858207)) (node (lf 468400752277356552) (lf 1925227) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 68723839311925) (lf 2023655) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 29138736029715) (lf 6174687252) (lf 3227975) (lf 29138736029715)) (node (lf 15101075617) (lf 15504023779) (lf 126456722931776) (lf 15101075617)) (node (lf 7449468967) (lf 139104127590605) (lf 7449468967) (lf 7449468967)) (node (lf 141300197695665) (lf 2089087) (lf 141300197695665) (lf 141300197695665)))) (node (node (node (lf 7231862348606289805445) (lf 15436677319) (lf 3162371) (lf 7231862348606289805445)) (node (lf 18143619751945) (lf 119311441666201) (lf 3244397) (lf 18143619751945)) (node (lf 99517145063587) (lf 131407143297191) (lf 99517145063587) (lf 99517145063587)) (node (lf 105564995911824) (lf 60480119504944) (lf 105564995911824) (lf 105564995911824))) (node (node (lf 110511187435657) (lf 181426532859980) (lf 3227927) (lf 110511187435657)) (node (lf 7969822186296669536392) (lf 138553499295948) (lf 109962437656616) (lf 7969822186296669536392)) (node (lf 11342766243) (lf 7047258153) (lf 11342766243) (lf 11342766243)) (node (lf 16510288038) (lf 16510632146) (lf 16510288038) (lf 16510288038))) (node (node (lf 5436088337) (lf 6510223377) (lf 3195197) (lf 5436088337)) (node (lf 53330676293663) (lf 53332622934048) (lf 105565196386356) (lf 53330676293663)) (node (lf 97318121808009) (lf 549499634927362146) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956063) (lf 8389615707) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 3556974613) (lf 531476438915366982) (lf 3195211) (lf 3556974613)) (node (lf 2617548835) (lf 1876069) (lf 125357748158536) (lf 2617548835)) (node (lf 16040468655) (lf 8523735087) (lf 16040468655) (lf 16040468655)) (node (lf 140750441873568) (lf 572024230805094462) (lf 140750441873568) (lf 140750441873568))))) (node (node (node (node (lf 1335429) (lf 6778626117) (lf 140754603131118) (lf 1335429)) (node (lf 98966248267908) (lf 119311441748167) (lf 3178833) (lf 98966248267908)) (node (lf 1859747) (lf 468429893160960036) (lf 138552827412566) (lf 1859747)) (node (lf 3288719401) (lf 140203773452463) (lf 3288719401) (lf 3288719401))) (node (node (lf 22541666230281) (lf 44535120453641) (lf 3293443) (lf 22541666230281)) (node (lf 84122774184073) (lf 6510321755) (lf 3219847) (lf 84122774184073)) (node (lf 125905424130181) (lf 9076870067985174806694) (lf 125905424130181) (lf 125905424130181)) (node (lf 33538661834773) (lf 974899) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 13758472325) (lf 6241787981) (lf 3244321) (lf 13758472325)) (node (lf 1810573) (lf 69825364451415) (lf 138549740404776) (lf 1810573)) (node (lf 15503581351) (lf 7047028777) (lf 15503581351) (lf 15503581351)) (node (lf 12416622761) (lf 8523800679) (lf 12416622761) (lf 12416622761))) (node (node (lf 11879587985) (lf 712787) (lf 3277119) (lf 11879587985)) (node (lf 10625612834976808763408) (lf 8302034753247350751392) (lf 126455917625396) (lf 10625612834976808763408)) (node (lf 1925295) (lf 7315742821) (lf 1925295) (lf 1925295)) (node (lf 35738356260897) (lf 68727664902236) (lf 35738356260897) (lf 35738356260897)))) (node (node (node (lf 4630585349) (lf 125907571875973) (lf 141304359002305) (lf 4630585349)) (node (lf 1252047977422454807) (lf 122609976533143) (lf 3244381) (lf 1252047977422454807)) (node (lf 55528894275619) (lf 1044961022799544484) (lf 126459138850916) (lf 55528894275619)) (node (lf 3288670225) (lf 7449976913) (lf 3288670225) (lf 3288670225))) (node (node (lf 9740205143287027277828) (lf 468418346611163144) (lf 3211529) (lf 9740205143287027277828)) (node (lf 101715631349911) (lf 8389402717) (lf 123155503644696) (lf 101715631349911)) (node (lf 1026919682362613892) (lf 57731273498697) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 29140413874196) (lf 811091) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 1433745) (lf 15906480325) (lf 3195173) (lf 1433745)) (node (lf 6375612447) (lf 140202833862871) (lf 1638472) (lf 6375612447)) (node (lf 468400752277372964) (lf 128108608430249) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12416524441) (lf 17114783959) (lf 12416524441) (lf 12416524441))) (node (node (lf 3422740499) (lf 5570600981) (lf 3195205) (lf 3422740499)) (node (lf 15100813465) (lf 6778806307) (lf 117660629778496) (lf 15100813465)) (node (lf 4228259887) (lf 8389501005) (lf 4228259887) (lf 4228259887)) (node (lf 35738289143840) (lf 17181941996) (lf 35738289143840) (lf 35738289143840)))) (node (node (node (lf 11074117765) (lf 179227241021511) (lf 141304291885248) (lf 11074117765)) (node (lf 1253401) (lf 9076798002144061472918) (lf 3318163) (lf 1253401)) (node (lf 55528894275589) (lf 4353927054535982596166) (lf 139653412798566) (lf 55528894275589)) (node (lf 106114751733905) (lf 60480388137040) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 110511187370117) (lf 8560262138234951729288) (lf 3260687) (lf 110511187370117)) (node (lf 6789122479188201341064) (lf 15101305037) (lf 1376296) (lf 6789122479188201341064)) (node (lf 56628003282983) (lf 7047274569) (lf 56628003282983) (lf 56628003282983)) (node (lf 12148048020) (lf 2023651) (lf 12148048020) (lf 12148048020))) (node (node (lf 3288473609) (lf 6510223437) (lf 3309863) (lf 3288473609)) (node (lf 1318945) (lf 1843297) (lf 1884262) (lf 1318945)) (node (lf 97318121824421) (lf 7449976939) (lf 97318121824421) (lf 97318121824421)) (node (lf 173731159212093) (lf 2023639) (lf 173731159212093) (lf 173731159212093))) (node (node (lf 1677893651) (lf 5503483924) (lf 3260743) (lf 1677893651)) (node (lf 106113677861009) (lf 15772459235) (lf 138551351017536) (lf 106113677861009)) (node (lf 7449600047) (lf 1957999) (lf 7449600047) (lf 7449600047)) (node (lf 141300197630113) (lf 69827243532351) (lf 141300197630113) (lf 141300197630113)))) (node (node (node (lf 1122313) (lf 15436792007) (lf 3195139) (lf 1122313)) (node (lf 17593863946260) (lf 123709622395033) (lf 3309933) (lf 17593863946260)) (node (lf 125905424130211) (lf 9076870068535266394310) (lf 125905424130211) (lf 125905424130211)) (node (lf 3557187619) (lf 59380607877168) (lf 3557187619) (lf 3557187619))) (node (node (lf 110512261243017) (lf 1925325) (lf 3277079) (lf 110512261243017)) (node (lf 7969822190145161576584) (lf 1826911) (lf 117659019165736) (lf 7969822190145161576584)) (node (lf 11745435815) (lf 7047258153) (lf 11745435815) (lf 11745435815)) (node (lf 16510288022) (lf 2023543) (lf 16510288022) (lf 16510288022))) (node (node (lf 5436219409) (lf 12396644407632368042000) (lf 3244349) (lf 5436219409)) (node (lf 35736342700049) (lf 53332622835744) (lf 109963242962996) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 16040960235) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1432179870104141854) (lf 8523833451) (lf 1432179870104141854) (lf 1432179870104141854))) (node (node (lf 3556941829) (lf 531476438915366934) (lf 3244363) (lf 3556941829)) (node (lf 3422855203) (lf 57731139018789) (lf 126457259802696) (lf 3422855203)) (node (lf 1433767) (lf 69826438324327) (lf 1433767) (lf 1433767)) (node (lf 140750441808032) (lf 572024230804963390) (lf 140750441808032) (lf 140750441808032))))) (node (node (node (node (lf 1327236) (lf 6778560517) (lf 140754603131102) (lf 1327236)) (node (lf 1237015) (lf 119311441748119) (lf 3211601) (lf 1237015)) (node (lf 1351717) (lf 486445941139210276) (lf 139652339056726) (lf 1351717)) (node (lf 4362477615) (lf 131407344877742) (lf 4362477615) (lf 4362477615))) (node (node (lf 40133852274697) (lf 57729796874309) (lf 3326211) (lf 40133852274697)) (node (lf 101715094462613) (lf 68725987057755) (lf 92369177608216) (lf 101715094462613)) (node (lf 125906229436549) (lf 1908841) (lf 125906229436549) (lf 125906229436549)) (node (lf 33538661720085) (lf 1007715) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 253969) (lf 7315529805) (lf 3277089) (lf 253969)) (node (lf 120957017686156) (lf 69825364418591) (lf 139649252048936) (lf 120957017686156)) (node (lf 1035923583082487970) (lf 7047028777) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12416622745) (lf 8523800663) (lf 12416622745) (lf 12416622745))) (node (node (lf 14027202705) (lf 745555) (lf 3326271) (lf 14027202705)) (node (lf 10625756950164884619280) (lf 9445746397716005126304) (lf 138550545711156) (lf 10625756950164884619280)) (node (lf 1925283) (lf 8389501035) (lf 1925283) (lf 1925283)) (node (lf 35738356162593) (lf 68727664902204) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 2483200005) (lf 1630279) (lf 141304358772929) (lf 2483200005)) (node (lf 1252047977422446610) (lf 9076798002144061571270) (lf 3277149) (lf 1252047977422446610)) (node (lf 29139809902597) (lf 1062975421309026468) (lf 138553766936676) (lf 29139809902597)) (node (lf 4362477585) (lf 7449976881) (lf 4362477585) (lf 4362477585))) (node (node (lf 9740205152083120300036) (lf 8560262142083443769540) (lf 3162383) (lf 9740205152083120300036)) (node (lf 119307817394327) (lf 68725987057741) (lf 125354526933016) (lf 119307817394327)) (node (lf 1368103) (lf 57731273498665) (lf 1368103) (lf 1368103)) (node (lf 32988905898004) (lf 811059) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 1425552) (lf 15906611405) (lf 3309861) (lf 1425552)) (node (lf 4228112407) (lf 15034212566) (lf 1753174) (lf 4228112407)) (node (lf 468396903785332744) (lf 128108474212521) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 106115288604825) (lf 2089207) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 369322658711633939) (lf 6241689621) (lf 3227973) (lf 369322658711633939)) (node (lf 12953329809) (lf 6913024035) (lf 123158187999296) (lf 12953329809)) (node (lf 7449485359) (lf 13429788191944845590604) (lf 7449485359) (lf 7449485359)) (node (lf 35738289045536) (lf 17181941980) (lf 35738289045536) (lf 35738289045536)))) (node (node (node (lf 11074183301) (lf 179227241136199) (lf 141304291655872) (lf 11074183301)) (node (lf 18143619768341) (lf 123709622509769) (lf 3342687) (lf 18143619768341)) (node (lf 10773348921001831055364) (lf 4353927054535982596134) (lf 139654889193596) (lf 10773348921001831055364)) (node (lf 105564995961000) (lf 60480388137008) (lf 105564995961000) (lf 105564995961000))) (node (node (lf 110512261111941) (lf 8560262142083443753096) (lf 3326223) (lf 110512261111941)) (node (lf 7969714099905612644488) (lf 16980386013) (lf 98967321215016) (lf 7969714099905612644488)) (node (lf 1324083581899038754) (lf 7047274537) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 101167217803412) (lf 2023635) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 5435957257) (lf 6510223433) (lf 3326247) (lf 5435957257)) (node (lf 35736342749209) (lf 53332689952801) (lf 2064508) (lf 35736342749209)) (node (lf 92919941079177) (lf 7315742819) (lf 92919941079177) (lf 92919941079177)) (node (lf 173731159187508) (lf 8523849851) (lf 173731159187508) (lf 173731159187508))) (node (node (lf 3556941843) (lf 6174572564) (lf 3293511) (lf 3556941843)) (node (lf 123708011454617) (lf 15772475619) (lf 139650862661696) (lf 123708011454617)) (node (lf 1450159) (lf 8523735147) (lf 1450159) (lf 1450159)) (node (lf 106115221553312) (lf 69826438225983) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 13745036271621) (lf 1646665) (lf 3227907) (lf 13745036271621)) (node (lf 13745371906056) (lf 123159866687688) (lf 3285391) (lf 13745371906056)) (node (lf 125906229436579) (lf 9076870068535266394278) (lf 125906229436579) (lf 125906229436579)) (node (lf 3557187603) (lf 1007735) (lf 3557187603) (lf 3557187603))) (node (node (lf 900812294652502148) (lf 1917132) (lf 3326231) (lf 900812294652502148)) (node (lf 7969822190145161560200) (lf 69825498701915) (lf 123156577386536) (lf 7969822190145161560200)) (node (lf 15503532199) (lf 57731139051561) (lf 15503532199) (lf 15503532199)) (node (lf 135252279607446) (lf 1040503) (lf 135252279607446) (lf 135252279607446))) (node (node (lf 11879456909) (lf 114912724066449) (lf 3326269) (lf 11879456909)) (node (lf 53328528744465) (lf 53332488618016) (lf 117659824472116) (lf 53328528744465)) (node (lf 8560118005452542083208) (lf 1941739) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1432213954964602910) (lf 8523833435) (lf 1432213954964602910) (lf 1432213954964602910))) (node (node (lf 10268876933) (lf 531472590289027094) (lf 3260747) (lf 10268876933)) (node (lf 11208532131) (lf 59930162274341) (lf 138551887888456) (lf 11208532131)) (node (lf 1958063) (lf 69826438324271) (lf 1958063) (lf 1958063)) (node (lf 1613893) (lf 572024230268092478) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p1488060 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20c003414f8056053a309c2a505b518460e181b28c1f0374051460d848a090c13b40218042028a305c2090a61182612582768c0f0614015825702a205cc1cd448f804200440a9448b84aa0aac16c424984e6092413a44238846123c159404b8bfe012c21a848b09260b24132853104e6092415946058022180e15d84508c03035c068809c8bff099c15082728bfb0b04047452584ca09a4292808e8bf7032c06683fc860f17cc183820508b5006e0ff801a8bf3114c09c45f786f20f141fc45f585ba0e441ff45f386ca0bac18145f184ce0a9413945ef86ee0d941cb45ed86e20fc22f5c12f010e07022f4c2c3011d179e0ec81db08490cbe174832f060517961b985e386e208fa2f0c07700fa146a2edc2030609175615282ab0905173e12882e68adf0964129856e8a930f1c2a44295878a0a522dec42508da08522d9c33f040616022b7c2bf058614b206fc02501be028a290c02b068a054a252c021029d100e134827285270a44149840307720c72251c2550a5912860c581ee893300ac2b744978a42085a24ac3cb07060c72240c18706ce14b221bc437092d11ee17a83ba88ef06740cf841e88d30f4c2d9442788d2109a233c46908cd117e234845e88af11a422b444988d2112221fc469087d08ee24a823a800712540014473892a11da178c4a105e1114e25084528877128421d446d894211ca22dc4a508f50aee25282ba88671294236442f894a116a025c4a300950bc624c82f08477120411d404b885e012a212c4330095000e2128002884f109c00145b3838a149a2d7c1cd0b79157e195855e8b2f05fc2d7455d86f20ba418b4435886a012a292c0030aba10e224fc2ad0ba910761e784088827067c0ce810f083d06361fd8397030a063218dc269076506361fc839701a6063424f81dc85c701ec2d942bb883a000a14ac37907f5090615e8408847b0ab41f241f3855a16420bcc2ad07d1031618d81c081830c0c1d781ac80c7132c15180c5018212a403d85d1020e018c0bc40c1818203140f981f503020a8c0c984b502f2149420782e306a613641eb83430bb20db42ed4179818a03040f983e108260f3c0dd82bb02f2040c11e8168818b030415185dd095201ec06284b5048214942078353052a1362062c1c903ee03540778597009d030606080c50af7064c25a40c581820a8c2f084a900f61744083824100c7149406180c502ee059c027800700c615ec00d4241854612a403d83e1057609042e783d906ce0f922f0c0eb039607ea2efc3cf0381177607581cb03ed176e1f485cf00e2069c2c2c585017d17661eb83e4818303040fe45d780f606aa2eac59507520f941b683670b9d174e03d85528ba301ec2c845658aca054a2e7c59104e6043c084826904ce146a162c2c7058a14b22e6c26d04e1172e107856e885308ec2148448876f0edc025422185b2088413d432585e60f441924441809603941dbc42f0946110214ac3d70b2209cc13b83e500220424134826706da146a148c291076e0a52226c451094a11322e4c3d104320a522b2c01d016d127e2b2804a886b127c21a45c78222134a2e2c07b04e50c2e179830a8b8704440d645c187520f92136c3ad04da0c122dfc1a704e516f62a281ba8b7704f40dd44fd86620d0427e4515877e14520c9c195032516e61f483a904e116de132827e8b6b095c1ce45b3874a06aa2d8c3d707d116be1b081688b5b049418545538aa606aa2d5c3d707f9106e251841b000511be250846e8b53072429b42d185a20a5222cc4590355169e0e984f68907120c11d45a580061074252846103bd168e088833b02a51686151859f86c60fc22cec2590459166e03880a28b3301ec05145978ae214da2cac2ad04e5164e1d482728b2306b422cc3b104e506460c88459009510c6218804a8b1f08442c6c2e9062912160258485094610ba2c5c26504e5162612b82de88fb11f411d458784ca09c22c2c01d02a5160e070809c8b030c141d682748aff080c13b457d812206f22bdc1ff04ed15e601580a28a2b0f0428a4577812207340de457580f609d20aec0ab02b911fe09d81ba884708ec211847e8ae700ac04f4571810e02720bdc2f3069605ea2b7c34504ae08b22b6c091037d15ae17983d104320d241904569878e0f5c2a4412d80f606ba095c12b000a04b22b3c04b03be159621a849f08c9158e1b483e682f70474185406580ca05ec027456186f20b041ff455f85d20c0a2aec4a50839156e0c7825b073915661eb83e687130d740bf83888aaf015402981ee8aab099413e440183560ec413a43ff88020e7c1ff455387560fa22a8c3790729153e20683ec88f711ec11d454d8816152e16683cd080d10a621484828a930b041fe4547855a0b7a2a2c13d009d150e0e984b28a83074c26b415f823a057a29fc3cf037914f609f815e88eb10f424f847486370c6c204453b879e101229cc2e906560c1229bc13d037114d609d81b88327064c0274533823606c2298c26504e914be10c83208a5b012c11d8431094a11ea18fc2f306960c7a295c18b0a530de41cb4527827e06ea292c2b5047d048e09181b08a47012c017842f094610aa290c479086f012c21484368a3f03840f64421810206ca20fc0030842107a28ec0710369146e001823b083e128423e4459885e128c22c40f181e2013a28cc20304e1) (ReplayFast.packedGroup 6 0xe160e6813f03710c8619081ab00ee0c8e1db832286df0edc100847c81eb03d4027432387d20aa4191434d81d2013a19fc3a3074209d40d3830486470e7c330812708f90c860e983a503510be621480e682bf04ec0af400f874a06ac0d4800f00ee18e201dc03b009d0b8e1678408851f062c32842398742080c19f8304832b150c25540d9877a065411c80d9081e0a3c20383ca851f0be411c40d9847203641de836f0a2908e6171820b032a03641df809509b2102c2a5828e832b03641de819504710196206806485f303641de836e847313441e084d5012a036414782f901b20e8c19084eb0c6a08e4278432180f6036409f83bd01c219f217cc0d9027e1acc1de834d04320c8c24a8321070a0be40b4449986e20c3a1e5c3c10786140a1b7c13f0d490a3e1e183c1077a140c09f8093038108e61a586b481b30efc11c80d9098e0f0c25e828f081e152a147c0d9097e0dbc06c8239077e131c1e084c3098a103414783b9849e08fa06cc23901b21acc1e1840f0a96133a1c1c043018d036626880d906df01ec1d1859481b3036403d83a50a3206b2186c3c109a9036606c823909ae10342a7824f0bc5036603d83bf01b21abc28840d9877e142c03d83c307820c3406c8500861b1adc28a40d98796036424c428f870614ea06cc0df0af2036424b4239874a08e425c807b0d7208e42b886b3078612f42a684c4847315c435980950342074411c807b051e13ac1de8573010e06f2147c3c309da0a5c1de82cd078213cc10c828f077201ec357830d09e108e604a81a103a215c416a807b07460e941de818b06861abc0d581d30c1e17142ba8249047200ac2b98151010e04bc0df4239891e10cc2378487091a126c12e82b3073a08e41b746bb828606ea2b8c57109a11ae60e981aa8ae3132c04a81a103a20ef4070807b0ae206f2186c349061916d61f883630b6a133235bc3490d6b0bcc186406580ca14ea359c3bf09b11ac609781b88a33171c25a425f831607c211bc2ad0a31082e2a084ca806700cc105825f046d169e2d385168b0701ec2c146af874a170a122c2db048a0b72186c3a3074a01ec2ba81ad03fe0c3231ac2030ae903f62eb812d076203f413a80110cce063c31a457787aa15da356c18f03dd1aae07186a9831e07c2353c12f010e06e2352c1c90375048e0e281228d470db41f545278376149c0dc46a180ee06aa34fc3a90bed1a7608581388d370edc23e4281810e0a0234cc66d08611a5e0e381b28d2b071c210469387aa15f2348c2b9047d14a62638529098512760e9863c847708ec24e836e8d1f105c1f644fb83a6156219dc18b097d0ca6194833b06661432194c4c10652130a1a2c33b068a13ea127c3ed049e0fba2cec0290b39160603c85808d1701d4201464588a204e20dbc071020e06da303c3fd02ea0fe22edc3ab03510ede0878109083d066e1db80e6832f065c026819a8903063c24043c7878e1a2a1e5c3450c0d0ed60e483b4832b07240ca429387960a4a2c7c3290b1d14be1ed864484670d3c1194161869e058224ac2f709290d6e199832d83160532146c2e9065a176a144c39306b508c614682890461149e1ea8092876b0f4c09f834d0a5e0ed4293468d84b2038c16f468b858215241d4827a8c830f5c1fc427f8c8209fa119c037041a08ca0cac1bb027a1a140ca804e87030f140ec838107f5058601b812502c11a261eb82948d0f0da42ac468581de07da341c3690abd1a061748329062d0d6e251839106b50476092811d000d19fe0c581ea87a30f4c0a3432387a20d3410c832287cb164c1f2463f85d618fa33ec571038114f60e6853c80ab01542b3467b827e0f4c0e681ba8cf3043420f40ef81de013a032c1fb00ca07e233bc05700a60b7233ac21104f50c36083830c880f0b34203429384320a4a339c0e10ce30ab416d466f86d20e5a336c07500f20aea335c2a90a5919a60c480e303e1199e2188425057611dc03981aa8ccb0cec088814c8cc707640ed852c8cc30d9c3304481830e1204296866187b20f9a32fc37b06ee14b2209c1af082606aa035c06b0115163619483c506f216322aec3290ab9163e1e383790b1d17e60a880fb0bf119761e981430381196e12b82dc862b0a541d383148ca70f74329465984ca09ea32bc1d9030e07ba32ac06d0115194e1ef852c8c37186c21844a384b6128a197c111065d178615282ab0bc1194612b83450735193e06d81ec8c9305f4324464d802215d2325c1150359192608181688c8f0f1c16083f88c8b0aa41f446438192034416d417382e605bc0a64641875a0c62317c41b0c5d18fe23e82ed083d18f615685b0858f060c0ec81ea842711f4236852d058e084a31dc1750a59160610381130b0118e608482ba8c6f062431ac0dd03e118ce15e83610811049e158836d07c9047e093811f000d123e247820882170bb4085463184d201ba317c44b023118b606e84248c57109c05040fb82a603ec0a845f382e605422f5c13902a1109e2f58150860f17cc183836b08b5022603a808901390d961b5836505fe120c213826900ea09d2242c48504b918a61e185548c4f062c07081f08c4b062c26540c182220302311c47708f9042e08583028c43070c0d8461f81b21876067809c8c3710bc0eb460f804a183a30cc5ff04e6108e12484228c2f053400581508c2b)) (q (ReplayFast.packedGroup 6 0xb04314825301cb162c16d82d90c8601ac02d843b088a0392037c4d109b201bc0cac091010e00a4267406f80de13420c2c053033501b6059806c80df01bc26c4147811601b20a1c56104a6036a037c06f0167059c34882248163194c21a8249087a01aa037c00100de02340a381b8811b05f40dc406f80de02cc0588001012a02340b98165028505ce00382ed047d050e0b4835f07e20a8c26780db83b60b042c5862905b601ac071843b0bcd0236267856109a901be03783d50117040c0e0406f80020f54036c1c102fa051a014c2c10c51008e043862880031a5433d8000803704fc1e981ba8003000406d84ef09ee136c1888095003613ac14d84ed05820e0c314821508e211e421f83930192033c1a282448037036c277800109ee12e426d863d09ea087c1a38299053e006c278400181b613bc27b84b909b60c440008023043e0a6c27682c1070618a410a847108f2091423383dd0a92181c06781dc8047036c26d84b9000213bc27580290046096416f82a3055a089427a402981b613bc25c84eb068e136c27b829909e20a7c16182db055a006c27a402381b613bc25c84eb068e136c27b829909e20a7c0008023086a11940ee801b09ea0f5c156823d0b560fec16f83550add006e1e9809105220bcc1dd8285032a050c003807f0035008e1e984ef09d6000404a802309ea0ab42c4402389de13ac1a3829909e20bcc14f827905d60eec22e8263087602340148185004500a60d381a300de0eda011c34702e5000627784f706220254011821f053613b41608265070618a410a80c908e211e4219843f00d6022c1248531000201b42e18208804713bc188829f09d609e41a3802300920164014859d01f608e40a8402389de13ac1a384f7053e008c16180cb0b560a4c27a4023868e09e418880e5088a110c223844908da10bc21a821705d613d41eb823d0c0e0afc16b822d0456008c100847709060dfc1ab83fb076605b40b88269076e0532175c3e103a905ce0b9865081b7036c26842398272085c239845481b70c4404a8239043e0a6c19f84e9096e137c1608265070618a410a847108f211b421f82af048a036c07182eb058e16f2122c2db048a0a9422d42af87ba191c2a4835903b619541d942a780ee092c34d81a8818b0a9c157835501890cfe11c833f09b20e7c14d821f062202541c284bd05820e0c314821508ea0e4a1cfc1db0c9d0e4e035808b00da06aa1c2c2c70536087c188839303e207b40c481db07090e4e163821f01b6038c1c2c5bd099e0e0e1608658867f08e419f84d8868b0f742a4433f812a0c4410f829b065b133c16082650c5209ec10a847108f211b421f82eb05b60914152845b07ba191c2a4835903b60ecc0cf808a85d7099406d81e500d615242f8824907ba11f20c1c4250bce060c0f742538546089620b83ee83d30b0434682d905b6094c0f480db03ca15241e383ff0ca608942f9423985d613a42638501068e0a4c2d3851702f20ab42dc83db040208e2149c41707da095c14942eb853e024417580b100fe0f4c0df8143000d0bae1758325861e18f426b430f8a82132217bc4b703a61312176c2b9008b011406342eb861e02cc14f80910cba0baa0cac325082e0652175c01b000d0a660888203060a0a642d982eb05da178214cc2030b9a15fa00dc2990082031c15182b9047e0bdc00d812b06470dc4347432181b60b6a187c29f01220f4c0de430d80fe001a00dc3d307760a6413180310082006c1384299809e05161e9814503810a4605981bc832b0e241f6400f861a0f2c1f48091001e0e1425a4033853600ca007c3cb0786003c0e584cf077a15f206cc1cb00c9007615c8382801f1acc06c839f074a003c1f4801d053215340ca82910965007600e84ca852306ac03b8323035108e612f867f0d560a3c33080db0c750316355852c803b031400e8344818b0bcc00e8343074a06a4084810f020e06ac1e183c101b2097c33f80cb00ee13440c586ab0472095c1478293018908e620d82bb085610c4016817102a10316187817503fe125c115401d84160fa400783cb05360ef41d18343012213440c585b5065a0a8c2df400f8d660f0c1de83cb001e007406284ec803b0f2c00e800f077a1acc11c80c5859a0244062829084730f0c282839f074a074c190401d801e1acc2a683e8801f003c00e84f102220e940d4800f003a13c4088833f047213aa19fc01d09de003c2788111067a0f2c1e184ed01220e842e482bd0d5e01c419f830304de0b6c16c80d50726159200ec3e9001e0f2c00e8345874a171c0d4401d89a202441de801d068a134c088832d838204bc196401d812217241a182bd09a60444357833f00e209bc16d80d503d21592007c39f07d2003c2778407003a05e427a401d87d2003c27786b3079600cc00e84ea880f1acc1e5803309d6082c00ec091068e0e8c12b829307e20a8c139858905b201c406a82bd016e0a4400e85ca85270d8c312839c801f0fa41e580910526003a019c219069215ac24a81450286001c0278033047d003e1e083a503160d0c12f81ab01aa01c405b801d0cfe003c07d815102e21912149c3cb07d20a4c10543b980fe00c407480b68527024435984d105260e8c1de818b068616d41518273034e053409781c08527024410c8349052612541dc43e98786133a1e5c0d90951) (q (ReplayFast.packedGroup 6 0x62c1ad8153026a02f6012802b090902863308112808f099433a402f81ba10c2000c00109a1008e237848e80030fcc0f08000804306cc0d884b5002e008a004c07900410006000802f0286031402384a909ae0ab40a48008808f02f407080e501c2028415582a5008d03160008143018a12a426b82ad07ae03840ec81db047a048416f8367094503160008143017a038406284c501cb0f5c11e83fd06da0afc02340c581c2128205ec4b307ae0ab431e823d01ca0fec05e80c5023903e615c811a80df071403740a58846164a050c0e105be031405e81ef03da02841fd816f0c3502861d480a507ba0f7c0eb845f090500260ed80e10cae0b6c16f868b0b120b0412d85e70876023c050809d0012148a023c1ef031e011a026c04d01f1050e20b814187da093c1af823e823b0db432f402f805e132a08dc37307e1044e2a981ab0552188a05bc20504ed011e32b81ef016e0b0c2fa402f808e0004089802f095a142403d81ab07ae174c1d8819d033e0aa415881af0aea13ec00882ff08ee106c23e844b06aa045c1fd86370bcd00be08d807b005e0aac22c411b893a12ca089c047041504361e9813f063d01ae0cf86a0808f01ac268402f81c216642eb812d0b0607c40a5802f008d01ae129806a808f0ec40ce819f0aea003415d841b087211ac104822904460b741c185e8805f0ec40ce819f0c6a15d410382bb085a10e401780470bfa19da035c0c5000201ac25484d301c216642c185d10b8a002c086852481d31a2c1db85d081cb0f7c15f822b07f9038e1bc831481b70bd424c40cf85ea0dc42d640c585860c8205ec0e303de017416f40bb80fa192a05cc23f0bda134a05bc65f0ca60fea059c07708050186089806081630f5c093865e814b090c138407f80b6066a030c207060900e608f81b4805310b4016400180021362011c533000d0006014802309a200a40e68001005219ec030807f005207340588039007a029404382928163018403f80b1054d029615382c105ae00d426e849d09fd01fe2bb80288003006c014800109e615dc27682c102f20734160803509d600f403f408d8696047429e406180c200a405982c10c52021c052808c81670f54267403b80761432052c039039a013c29b80a5015605ca058c2c10c52021c046c029039a000403fc29f017901ae11282b9064608fa030c029000207342dd804f007203a405f807f08fe001a01dc34f02be08d41068006806b0cd4108828104f500a601484d08063033c13e4029899600a40408325016200a634b8035096e00c425e82c10052131417b83d709f616c40628640805300d401884bd058200a42618001012a0e0c1328555010e051403584bb042a00ec2388479016e10fc06a806080d70b0412982650442161a018c035096e00c424e84c4806300040184061855e091201ac697006a018410f811b09cd018601484c9058202542aa8061073e0b1c1c9843d0cd210d2030c279065a0d1c12981e8806b000401a84df0062096201ac001043e133c018c091006a051402780e9016e00c432e80068053134426580b300c200a404a869300d60254040808c81670184058c07f0166001a046c4df04d2139a035c1a1093a0a9c03584c480c300a4000808d03661a4c26f82c10aaa021c030408d800200a40584061817602e40468061009d02c634980b1097a0b041c186290422021c25d80bb011a00ea058c693012a01ac267406d858209f201ac3d500d900a626584b50052071c2644029812a01ac24e8029014e135c26783d5062201b2014c0350162021c048802909d902c601a8311012a02c427682c10c52077407282ad09e902c61ea8146806b00d40e38095023602c40a184e68163025425a806b87060b0431482650ac2076c0ec80db02820aac152806b0cee02c4148852c80d70a94155833704220b040a981510222043c18983f907ba175423e843f08de01ac305414183b606240f182170bcd00d601a84ce82430afc309403580020c44090821b006a0f5404881408437000404880b701d20f54027817d0381050601d800702820702090c09107aa086c16840018002136208dc2c1047101be03781b080030004268406f823604840034001800201bc011c1cd08410006037800100460b042bb84ec804700040118087012218a4276427b84f60eb43588318804701bc0e68535037204f4003807f0046013a148c37d0c8d03161cf8607018902d634f827c804700e407480b480030004148829b054e0b040118298854f137c24e8504853f03a4149429980de00f40e685370a6a0c341a680b480030a4414c80010536021c16b80af01520a9c14f804f02e7058c0b2817285af00a428142a78582133a14fc05106f217dc24583ff07ba0f7c331429980de0a4401e81cd052603a405a80c304490a4e2a281b8852301bc2bb829e80df1a5403742398c7a0ab411c4179810e1552037c06f02f2136c27b84ef09ea082c31e428585b217ec02d844082f31344037817904b213a2134c569055a036a12cc4e7061e18f211cc5ab0457079416d417980de05e426382f70c7a131210bc43b072505e60378217043e169c28b850702f20ab42a983ab07b20f6c2c382a707d5087e24e84d6842f0a6c03782170b4e145c2808179055a154c1d583d907b616e403b836f0351085e192806f80de132a0eec4ef09ee) (ReplayFast.packedGroup 6 0x6c0c58343005200ac012802f09a60bcc1dd8263004601c401c402f8316179c229800903b2076c16a801b03420f8408581f1056e167c01740298c56050c22981448043008426a40238c1e09d412480230bcd00861a1818b003607640ed800105aa00241f08379072e0e6c0b78247018a194c083851d0c1d00261df800880370efc0008009003612a4014802100b200f402d818f030e02241f082d5008e134c07c82b70171016e00084a90052006c01e805b03dd00f619883390682134c26684d5007a023202dc2d500b602260e6813280b70de414a839b072e0ffc1ee83df048e016c06682f880b3006c00084a900520b5404481eb030e063c0f681cd09aa0f4c09f8059033606fc06480910c52133a044c01b016100862548029029200842644029801200040c1802880b307b40f580590295011e1bc82e9052a011c1ff83dd07be02240d38303051a0dac109409b879e16ba03bc3d30d7501861eb8118808f0f1407140458792011a01dc3cf077500a60008009003612a409884b5056e058c0c581ef00020b5408886650b46155c01d81ad017601dc05285fb074e0f7c1828307040600a201dc3ab075e067c2fd8061014900860e3802080370114004800107e6026c1988339014207342bb801b043a13f414e803d0075028608682b707120fc204dc11b00020b5404d81e3056e12a40e6801b07c2058c0bc84d50bde099417480a10bee0ecc0d286188137046c0a484a9039a15dc00d84cf09aa028404d407f856e0fc2022c00900fe12d40008183008a0adc076816303c6168c02b859f073903b600082b70bce114c0768163817203e426940ed83c60764332859f065e1a72022c3e109520adc076810b00a2013c0b18165061a001c022823e8217076c0ec861a80ff0004004818303b60764085806b00fd060e1a1833909820adc0afc0f90bda08fa03fc2d5096a062c0f8807f030a0e6c07d815102a60de409c810f0c0504de0cf81aa8217076c0ec80090002042c098c6950991042e16a84a7056e062c1a183f106c607c403f839c81fb0e5c1cd824704b902f608c83fd0c02042a05ac07b01f9002e03d809d013e07940d5812d0016057a058c00105aa0de41ff81eb03da03340c781870335002600484d681430de41d383f5062e1a9c05a409b86620de413281db03b2000416a813700fa01dc04d818f0bce11dc20f82ef0765002609881d3017a04c40e980a1026200240e981d903b602c42d882a909f619841eb812700020b54241845b030610fc238849106820e2c1c9821507f216dc164418387ae074c27d836903b2076c05885b10552198409384830902198c21f81f100b60e4c1cd837507ee155408681cd0aee006c281410d896204342574179895205ce2bb84ce816316c415483d7024e1204058415f833a057a09bc265035606bc1d7819d033e0c5c09b860504e904d606e86ac8267006c26a4131801201bc264411b829212a40e680210991002600484d682330f741ef808882170fec1fe837b009502960c280e70262107c222408987520292004c0090112074c05ec3d70b62049c15481eb03da17ec24040a180f606ac2e983b105620284326812c8113022425a40b180020b541bc8331013707c403f839a8113076c0ec81d3011215641b3836d026a174a044c18b03b607640e9800105aa0d0c2ac836706da07c42d88185055201fc1cd83790286116c22840098012135a017c10b073a04e408e8150801312d409983d70112000416a811b0686002425083fb07fa0dec06e80d7031600bc05885ff013603ec336400986860bec0c581d903b605cc0f28009017a05440a980fb0232113409c40bd87ae049c0c58025005602f40c1839d073611bc1f1848f04e2099c058417383b607641eb81270b62198409ac6370cd5046e1f981e1082a046c1eb812703160d0c00084a107f60ff40f580d501ae03741bb837b057a04d41b483e3071a14b40a282c504ce17fc237849704e2026c116848e82370f5c09384d30686062c08d41358bb20e7415185ce823717bc0ec818b06d21764085839d0552120c22b813902a2015c08d408980020b5404482fb026604d426284e70666062c1bc839b072e091c0b783dd07be08ea0b7c3790666062c1cb839b048e0a542fb838103b602f406280fb020e05bc0f2859b036905be31b8699009504d625a837907ae0bec00082d50666062c14a81d903b6049c1cd8397017a03141b380fb026a07941f180090d1618ba09ac6370cd616c2099c173099102260b7817906220ca400082d5098a143c0c583790b0215742f7839b072e04d4099824703120f7c23e845b06ca107c01780890189062612382950bee076c06282ff06ca099c150827082f30c44194818909a60f5c18883f306d206c40bc852883630da4295418987ae1a1c26083e70cfe16c412f836706da07640ed82a901ba14b20b7c31106520d44000816f098a143c25984e703160de40e3855d073604bc12881890a0a0f542b641898b1a083c132858f09fe0a7411781ff0a7206dc13a416f82de0c4419483d706f205e40b9866f09c505e60f1829482e71a54254416f87ae05bc34a8563095d05be2b184e2805f035c017415f88ee199c0a286a8829703340cd414581ae18b20a1c0fb0bd5047604d860d0179046e0c585ef0cc5044e015815081cb004423b40c58666)))) (q (q (ReplayFast.packedGroup 6 0x1352019c03309a901361da84d48097086426a4049827e1352023c3d309a901161a484d480830bcc26a403f8622087201ec2a900ad00e607a80af0b51004603e8401002206ba006c65f001a0e5a018c1ff01b500be039813680530f3c0dd40278bb60f9a006c3f907fe05b4329400b81fe06ea002c1150cf1000e00084d9000603840028095008e00a2001c003001602540f08001000a00a413c854d09420f3c26884c9001e01ec0f781350b06061c043800d0bbe034409782dd0722009a014c093005d002e00283cf0052102c00580e109a1002e001806f094212d2002c005061e002a002c005079e134401881b50202165c20482bd01c219c426b403189a2038403a4005812a0b54002402182fe1022005c00b003f000426c400b8062002a00cc2ab016d002e00f80190016138200fc019000619fc28f801e8033008400c4031800607ac0c381ed01ae02d2012c03f062d006626b80030031007e03784be803307b40f580d70049002e28f800380021364018800b00f6000c00f827904ca00e407081e50356116420082490032123415982a10c52021c0174039801601ec00f8031013a021c13c802f8bbe0f3c01c8409080a102c167401f8062000400f81e703ca038406e80d7001601ec0d5845907620a8c2ba82490ace0064244859f005d007e26780010062002c03d81e1009201140f185990be20f3404a81a1013a021c007801f02ea05c4013c03d0a7e177c0a3808b09aa056432480070d02033c269401f8086159c06f801f004e148c12d82df00820a8c19c8162808b011400540498062011e2a684d0808b01ec0008048804f196c013804c8063002c2a08047001601ec001800f04ca00c40d0800103c202540d58459075e06740cf812d0802092400880190836118c246846b03be05d40b8816d03e2038415982a10c52021c01e8513062e011417e8208808f000c005807b0002011c28480e1009307c40b6804300aa1662023c0030a0a0f3c005807b05aa0b3420481ab06ea0ec40ce819f0aea092409680430032004405a84890576106c0b6802f087211ac17f808f0412027c1a082290735002e1e780590016008413c804680830e6c16e803786ea0902005c04100b202540f0800b03c6079426f854d09c20f34024806907e20d8c1af8397073a08fc1ba825104ae093420484dd0c92012c0e081bb000e08c401b81d080930c9c198834306820ce427284b709ba138c10c85e505e605ec2cb831c808f01841714041801601641e78003008207940f1806f09a2011c0ba8049072e0d8c1f8806985460ae416d8633047d011e000806f03c2025402480690ace187c069807105b606d4151810107e2001c1af8015008e05a2024c32706620d0c19c84c30092130408f830a80eb01c430a809d010e022a034c25b0ab6168416f40418a9a0102026c4370595012e045810505160eea023c04d018d002e023805900161322014c405049e01d41f6400b879e09e4010800b00d218a2005c087037a071400580e10051002e25f804b0676002a03ac35d047d01a615e840900c309ac1b0817f077604140b4405b86c205fc1c340598006135a02bc26704e5012619c85e50981011e264804700020124037805701ae037407081e7097e159c1a1817502e205341cb810706c606d406183f080af01bc014404b84be12fa024c0030a1203841e781e10832097c20284c506c205fc2348386801b10d424985f101460b2c16e865b0a46003413a83a9075a0a22023c0030082152c20584d680831414010c40b0281000e01081d300f600040d58553075606740cf82b1025a010c20083e700220bfc15d800308361184227846b03be08240b8816d008e045a01ec03d008100c606980308087032c30e402180421322020c1d10a7d008600084d9004201040f283cf0086040404581b5010e01c404e40438b2e107415e86728083000426c84d1012a001201fc3750839001600282790126177c0be80f1008100160f0803f099e0014166817f083900fe26884cf079a0b34204817f01e1008600084d90002008406a80e101ba035c04a856702d600fc13c80930081002e04b80990686002a020c4d1079e177c045804f00720104003403f81aa03840f08095000b134426783cd059a1024027803906c2165c293823f000a071415a82610086065c1728069052e00fa023c3470225010620e84050106010417080c680730d84324402f809205d41cc8397044e0972010c0210c3a07c4012c52f004a1202010c07900ea07c4010818b096900a612f84b48043008401482b1040a16e2014c0210a5e00a41b4826f07d500a631f836906720c02012c2b10d45008609184d280330394096400b884e027a004c019000d0006010801b0002009403d84c880030efc00d80010012076c0ec802900f6002c01781e303ca02742cc808705aa0f8401e84d500c20cc401c403d87a604fc0e0403986f217dc1cd8057009500be05a801a8017006c014809503b2076c01081e103a20254293817d02060f440de8087001500a601084c8804b006c1df813500020b5400483e101790086010806f0969008e00b800680430efc00082d5068600842508023062200941b1807f0011009600d80d703160e741cb837b028a04742fc40238002002415b818b068600241f88363072e0de426a402180420f4c18881d90002) (q (ReplayFast.packedGroup 5 0x1a241bc85f701a606341cb839502da01740c8401b87ae003c0c6401980ca135a001c00106860cc404984b48003022c00c801d0416132c00184d301f2006c312801f000213641e7815f047e0a8c23d82f5007600dc13580330999007e26980f900ea02e200ec0190036132c3128343003a054c087867f02a205c407d867f04be032c000806b0b490076265800100360064265825f00a619fc06586250686159c0b88175029a185c084801d005e189c01582bb00b5007600c84cb003618941a1867f04be014c065856702e205340848617003a00b4216806b0575007600c801b099618941a1867f04be014c065856702e205340ba828f003a1114073401d80d60eda001c01b0032132c3128665025e068401380030952000426c83cf0052177c0438091014e02b42678629057a10740108361009e007411f401b81160254265801f0036136200fc4b5004a04ec097817304f2007c2698089007e073404d853f000e021c0308056804b12d40e6802909b2025400d84ca803f12d404484cb003e12d40b982e90656073400c800f005214fc09780870c520af4012401989921a5404540058992078403184d70546003c15c8075047e0d4c00284a90072036425a84d9006201f404c809d09a6146419e826d04e2081400c409d89920a8c0f0806309ae0ae411f82f5013a07fc04f409d8992078403184d7057208fc2f282f5001e0a8c03a80050952036426c8099007200c403e84b506a6036c1848107013a027e2c38271099e098c1ea83ba813b0d0c00c820104aa092c26685510089026615f83df0242181c142401988fa120c23b845f03aa06a2002c0b306a601ec2e885f104ee041c0ff80db09a60064002847c8063164413b81070062146204bc4c90c2a1842013c02709ad00de12b8651006e0b62013c4c9061e009a02bc173012e015a030c16100ce08ca02bc0990a0201842bb808709f218a415e80570839026601c800109d501860e6853e8073018401c815b039a026405581f68073018404e80230072073407580be813b0404030408385a6020a01ac035099d026603081cd02ae06e204bc211066a0f0413f4061839a064c0304039832600e404b406180c207da04bc1cd03ed024e0e48132811f17742934035858200d2046c06f03f9022e25480038006132a01ac3c5006901860e7806081070b94268407f85ce134203cc0f709a101de14e84d080eb0adc2684073881e1342037c0f309a101a620884d0804f0da4088802680c303d409e815d0b51010602083ba80b7121c07e403b8076059c02b816504d6001c20e804f01220a0c1dc4059855a0da42e0823680af0c4402d405580ee) (ReplayFast.packedGroup 4 0x6400484cd04ae001c26c83cf003e0004005803900b2151c26980d5023e00140948017002a031a003c023000e06542544007804206ec097801f001600242668107000e009425a8049024a0a342694025868e053a011c1bd00430024266804707aa00d2004c01f000200240dc80ff012e06840014009810e00242678021004a008c001402584ca0f0c1e7806d09b1008e00f80010016004e01186108013007c00083d50016001c00480170026009402681bd0c22012c0958045046a0a1c020402587820f5400f8107004a0cdc0dd812f029a000c08f84d305d2157c1c78316804b0f5400f8001096a06ec0aa813d0d090086010801f020e00040128017004e132401481fb00d2135c08f800709a61a0c02a402980de0002013c01f002e06840424025800618440004021803e041c000803900ee01e425a834303ee06042c280810005007e00f800380021324010802503ee06040c98177096a009c0cc84d7000a017c0338003018e01c401e849f00e613641eb8127005204bc3248103029a185c1a983d1021211f40de851b08ee021c31840298372149c04880a90105009e0008021004a07dc0c984b50302132403284d9000a058c0348665025e06e40ca8526804b07d4077817d011d00860fc81fb02ee03ba00fc621000100761eb800103c2))) (q (ReplayFast.packedGroup 3 0x1ec1a180090182058a004c0010006070c002859e800f000400181c30992072c254807b000a0fbc26b803d039212d400380090ba21a2c13b83b70496002e1b3847c8013001c0018001038613240e584a900f600f415883e3035601ac008819d06ce146a003c0030002070c264800f039612a403d81c9007a001425a83e5055a0ac4037808d030205dc0278343072e0144033837500fe14ec15e84d90b56010c0064003800e12a42108002800f0024266801f020e000400381f7030214842bd40078052007c000800709b20f3c00580150026132200ac0150952000400384d9003e041c03d81f30031005600384d90002) (q (ReplayFast.packedGroup 2 0x1c004800b05621822004c07b08260f8c07440078002000c0e184c9039612a403d800f000a135c01e81c9096a001c0f083e505620ab403984d90686006c2ac83d7018200741bb837b08fa114c004819d034611dc09c84a48013003c0d68109076e0bc418d40058002000c0e18005039212d40e584c90952) (ReplayFast.packedGroup 0 0x400181c90386072c25a84c9095201ec00284d7007a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1488060 : (runProg 5 (evenMask 217) (s1488060,get4 s1488060 0) p1488060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h27 h28 h44 h56 h58 h60 h64 h86 h89 h93 h94 h95 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3902 u22 22) u86 86)
  have u78 := (R (R (R Z3961 u14 14) u22 22) u86 86)
  have u91 := (R (R (R Z4000 u22 22) u27 27) u86 86)
  have u33 := (R (R Z4003 u22 22) u86 86)
  have u97 := (R (R Z4004 u22 22) u86 86)
  have u39 := (R (R Z4006 u22 22) u86 86)
  have u103 := (R (R Z4007 u22 22) u86 86)
  have u42 := (R (R (R Z4008 u22 22) u86 86) u106 106)
  have u13 := (R u77 Z599 77)
  have u79 := (R u93 (R u78 (R u77 Z628 77) 78) 93)
  have u73 := (R u93 (R u78 (R u77 Z631 77) 78) 93)
  have u109 := (R u93 (R u78 (R u77 Z635 77) 78) 93)
  have u21 := (R u85 Z1023 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1488060 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u42 Z1723 42),(R (R Z3236 u64 64) u191 191),(R u1 Z5 1)⟩,⟨(R u78 Z478 78),(R (R Z2195 u44 44) u171 171),Z3668,(R u78 Z478 78)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z2562 u58 58) u178 178),Z4113,(R u85 (R u65 Z843 65) 85)⟩,⟨Z1182,Z2824,Z1182,Z1182⟩⟩,⟨⟨Z155,Z1819,Z3322,Z155⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 Z2278 37),Z3854,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z904,Z2644,Z904,Z904⟩,⟨Z1288,(R u57 Z2920 57),Z1288,Z1288⟩⟩,⟨⟨(R u78 Z284 78),Z1905,Z3469,(R u78 Z284 78)⟩,⟨(R u78 (R u77 Z682 77) 78),Z2388,Z3993,(R u78 (R u77 Z682 77) 78)⟩,⟨(R u91 Z954 91),(R u60 (R u56 Z2664 56) 60),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),(R u60 (R u57 Z3001 57) 60),(R (R u91 (R Z1393 u89 89) 91) u95 95),(R (R u91 (R Z1393 u89 89) 91) u95 95)⟩⟩,⟨⟨(R u71 Z365 71),Z2052,Z3608,(R u71 Z365 71)⟩,⟨Z777,Z2464,Z4027,Z777⟩,⟨Z1022,(R u101 (R u85 Z2742 85) 101),Z1022,Z1022⟩,⟨Z1606,Z3158,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1735 u33 33),(R (R Z3263 u95 95) u125 125),(R u1 Z37 1)⟩,⟨Z494,Z2203,Z3691,Z494⟩,⟨Z866,(R Z2588 u122 122),Z4151,Z866⟩,⟨Z1199,(R (R Z2856 u103 103) u120 120),Z1199,Z1199⟩⟩,⟨⟨Z160,Z1831,Z3328,Z160⟩,⟨Z576,(R u42 Z2335 42),(R (R Z3941 u22 22) u86 86),Z576⟩,⟨(R Z911 u86 86),(R u56 Z2648 56),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2924 57),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z305 7),(R u37 Z1910 37),Z3475,(R u7 Z305 7)⟩,⟨(R u7 Z710 7),(R Z2404 u39 39),(R (R Z3999 u22 22) u86 86),(R u7 Z710 7)⟩,⟨Z970,Z2676,Z970,Z970⟩,⟨(R u91 Z1425 91),(R u57 Z3013 57),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨Z386,(R u57 (R u42 Z2074 42) 57),Z3613,Z386⟩,⟨(R u78 Z795 78),(R u57 Z2490 57),Z4033,(R u78 Z795 78)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u86 86),(R u56 Z2764 56),(R (R u85 (R Z1072 u69 69) 85) u86 86),(R (R u85 (R Z1072 u69 69) 85) u86 86)⟩,⟨Z1620,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1773,Z3306,(R u1 Z45 1)⟩,⟨(R u91 Z529 91),Z2218,Z3752,(R u91 Z529 91)⟩,⟨Z879,Z2594,Z4157,Z879⟩,⟨(R Z1203 u22 22),(R u56 Z2869 56),(R Z1203 u22 22),(R Z1203 u22 22)⟩⟩,⟨⟨Z178,Z1866,Z3384,Z178⟩,⟨Z588,(R u42 Z2346 42),Z3955,Z588⟩,⟨Z918,(R u60 (R u56 Z2652 56) 60),Z918,Z918⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R u57 Z2928 57),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z334,Z2011,Z3500,Z334⟩,⟨(R u7 Z723 7),(R (R (R Z2432 u79 79) u103 103) u109 109),(R (R Z4010 u22 22) u86 86),(R u7 Z723 7)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2695 u120 120) u124 124),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R Z1446 u124 124),(R u121 Z3039 121),(R Z1446 u124 124),(R Z1446 u124 124)⟩⟩,⟨⟨Z440,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3644,Z440⟩,⟨(R u78 Z799 78),(R Z2511 u33 33),Z4073,(R u78 Z799 78)⟩,⟨(R u7 Z1146 7),Z2784,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1799,(R (R Z3316 u120 120) u124 124),(R u65 Z71 65)⟩,⟨Z551,Z2256,Z3769,Z551⟩,⟨(R Z889 u22 22),(R Z2618 u179 179),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R u56 Z2883 56) u64 64) u184 184),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩⟩,⟨⟨Z184,(R u37 Z1885 37),Z3424,Z184⟩,⟨Z595,(R u78 Z2375 78),Z3984,Z595⟩,⟨(R (R Z943 u3 3) u27 27),(R u60 (R u56 Z2658 56) 60),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u95 95),(R u121 Z2942 121),(R (R u91 (R Z1388 u89 89) 91) u95 95),(R (R u91 (R Z1388 u89 89) 91) u95 95)⟩⟩,⟨⟨(R u7 Z342 7),Z2029,Z3545,(R u7 Z342 7)⟩,⟨Z765,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4016 u22 22) u86 86),Z765⟩,⟨Z1005,(R u37 Z2712 37),Z1005,Z1005⟩,⟨Z1562,(R u57 Z3110 57),Z1562,Z1562⟩⟩,⟨⟨(R u42 Z455 42),Z2170,Z3651,(R u42 Z455 42)⟩,⟨(R Z809 u79 79),(R u121 Z2529 121),Z4106,(R Z809 u79 79)⟩,⟨(R u71 Z1161 71),(R u56 Z2811 56),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z3232 u64 64) u191 191),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u42 Z1726 42),Z3245,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u78 Z483 78),Z2197,Z3670,(R u78 Z483 78)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z2563 u58 58) u178 178),Z4142,(R u85 (R u65 Z849 65) 85)⟩,⟨Z1187,Z2843,Z1187,Z1187⟩⟩,⟨⟨Z157,Z1822,Z3324,Z157⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2329,Z3866,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z905,Z2645,Z905,Z905⟩,⟨Z1293,(R u57 Z2921 57),Z1293,Z1293⟩⟩,⟨⟨(R u78 Z288 78),(R u37 Z1906 37),Z3470,(R u78 Z288 78)⟩,⟨(R u78 (R u77 Z685 77) 78),Z2392,Z3994,(R u78 (R u77 Z685 77) 78)⟩,⟨(R u91 Z958 91),(R u60 (R u56 Z2665 56) 60),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u91 Z1421 91),(R u60 (R u57 Z3002 57) 60),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u71 Z366 71),Z2064,Z3609,(R u71 Z366 71)⟩,⟨Z778,Z2473,Z4028,Z778⟩,⟨(R u93 (R u85 Z1060 85) 93),Z2753,(R u93 (R u85 Z1060 85) 93),(R u93 (R u85 Z1060 85) 93)⟩,⟨Z1608,Z3178,Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1751,Z3293,(R u1 Z38 1)⟩,⟨(R (R Z514 u3 3) u27 27),Z2209,Z3742,(R (R Z514 u3 3) u27 27)⟩,⟨Z868,(R Z2589 u122 122),Z4152,Z868⟩,⟨(R u56 Z1200 56),(R u56 Z2860 56),(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨Z161,(R (R Z1839 u44 44) u164 164),Z3351,Z161⟩,⟨Z577,(R u42 Z2340 42),Z3945,Z577⟩,⟨(R Z912 u86 86),(R u60 Z2649 60),(R Z912 u86 86),(R Z912 u86 86)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2925 57),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u37 Z1911 37),Z3488,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z713 7),(R Z2408 u39 39),(R (R Z4002 u22 22) u86 86),(R u7 Z713 7)⟩,⟨Z982,Z2677,Z982,Z982⟩,⟨(R u91 Z1426 91),(R u121 Z3036 121),(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z2112 u73 73) u97 97) u106 106) u109 109),Z3632,(R u1 Z389 1)⟩,⟨(R u78 Z796 78),(R u57 Z2493 57),Z4067,(R u78 Z796 78)⟩,⟨Z1129,(R u56 Z2765 56),Z1129,Z1129⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3311 u120 120) u124 124),(R u65 Z64 65)⟩,⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z2220,Z3754,(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z880,Z2613,Z4160,Z880⟩,⟨Z1213,(R u56 Z2875 56),Z1213,Z1213⟩⟩,⟨⟨Z180,Z1867,Z3385,Z180⟩,⟨Z591,(R Z2353 u14 14),Z3958,Z591⟩,⟨Z921,(R u56 Z2654 56),Z921,Z921⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z2022,Z3501,(R u7 Z339 7)⟩,⟨(R u7 Z725 7),(R (R (R Z2434 u79 79) u103 103) u109 109),(R (R Z4011 u22 22) u86 86),(R u7 Z725 7)⟩,⟨(R (R Z996 u28 28) u148 148),Z2700,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1513,(R u121 (R u91 Z3040 91) 121),Z1513,Z1513⟩⟩,⟨⟨Z443,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3645,Z443⟩,⟨(R u78 Z800 78),(R u121 Z2516 121),Z4074,(R u78 Z800 78)⟩,⟨(R u7 Z1148 7),Z2796,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1650,Z3211,Z1650,Z1650⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3317,Z87⟩,⟨Z557,Z2258,Z3813,Z557⟩,⟨Z892,Z2639,Z892,Z892⟩,⟨(R (R Z1234 u86 86) u120 120),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z1234 u86 86) u120 120),(R (R Z1234 u86 86) u120 120)⟩⟩,⟨⟨Z185,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3425,Z185⟩,⟨Z596,(R (R Z2376 u106 106) u109 109),Z3987,Z596⟩,⟨(R u91 Z945 91),(R u56 Z2660 56),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u95 95),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R (R u91 (R Z1389 u89 89) 91) u95 95),(R (R u91 (R Z1389 u89 89) 91) u95 95)⟩⟩,⟨⟨(R u7 Z343 7),(R u56 Z2031 56),Z3599,(R u7 Z343 7)⟩,⟨Z768,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4019,Z768⟩,⟨Z1008,(R (R Z2722 u21 21) u181 181),Z1008,Z1008⟩,⟨Z1563,(R u57 Z3111 57),Z1563,Z1563⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z2191 u44 44) u171 171),Z3663,(R u42 Z456 42)⟩,⟨(R u1 Z814 1),Z2541,Z4108,(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),(R u56 Z2815 56),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1655 u94 94) u95 95),(R (R Z3233 u64 64) u191 191),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u42 Z1729 42),(R (R Z3259 u95 95) u125 125),(R u65 Z22 65)⟩,⟨(R (R Z490 u73 73) u106 106),Z2198,Z3689,(R (R Z490 u73 73) u106 106)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z2565 u58 58) u178 178),Z4145,(R u85 (R u65 Z856 65) 85)⟩,⟨(R u56 Z1189 56),Z2850,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z158,Z1825,Z3325,Z158⟩,⟨Z574,(R u42 Z2330 42),Z3868,Z574⟩,⟨Z906,Z2646,Z906,Z906⟩,⟨Z1294,(R u57 Z2922 57),Z1294,Z1294⟩⟩,⟨⟨(R u78 Z291 78),(R u37 Z1907 37),Z3471,(R u78 Z291 78)⟩,⟨(R u78 (R u77 Z687 77) 78),Z2394,Z3997,(R u78 (R u77 Z687 77) 78)⟩,⟨(R u91 Z961 91),(R u56 Z2666 56),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u91 Z1422 91),(R u57 Z3010 57),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 (R u42 Z2067 42) 57),Z3610,(R u71 Z368 71)⟩,⟨(R Z779 u14 14),Z2483,Z4029,(R Z779 u14 14)⟩,⟨(R u93 (R u85 Z1064 85) 93),(R u56 Z2754 56),(R u93 (R u85 Z1064 85) 93),(R u93 (R u85 Z1064 85) 93)⟩,⟨Z1609,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1754,Z3294,(R u1 Z39 1)⟩,⟨(R (R Z518 u3 3) u27 27),Z2214,Z3745,(R (R Z518 u3 3) u27 27)⟩,⟨Z873,(R Z2591 u122 122),Z4153,Z873⟩,⟨(R u56 Z1201 56),(R u56 Z2862 56),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1843 u44 44) u164 164),Z3352,(R Z163 u3 3)⟩,⟨Z578,(R u42 Z2341 42),Z3953,Z578⟩,⟨(R Z916 u86 86),Z2650,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2926 57),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1937 101),Z3489,(R u71 Z321 71)⟩,⟨(R u7 Z714 7),Z2414,(R (R Z4005 u22 22) u86 86),(R u7 Z714 7)⟩,⟨(R (R Z992 u28 28) u148 148),Z2683,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨(R u91 Z1428 91),(R u121 Z3037 121),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R u1 Z401 1),(R u42 Z2126 42),Z3633,(R u1 Z401 1)⟩,⟨(R u78 Z797 78),(R u57 Z2497 57),Z4071,(R u78 Z797 78)⟩,⟨(R u7 Z1137 7),(R u56 Z2767 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z3206 u94 94) u122 122) u125 125),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z3312 u120 120) u124 124),(R u65 Z67 65)⟩,⟨Z546,Z2221,Z3756,Z546⟩,⟨Z884,(R Z2615 u179 179),Z4161,Z884⟩,⟨Z1225,(R (R (R u56 Z2880 56) u64 64) u184 184),Z1225,Z1225⟩⟩,⟨⟨Z182,Z1868,Z3386,Z182⟩,⟨Z593,(R u78 Z2370 78),(R (R Z3980 u22 22) u86 86),Z593⟩,⟨Z924,(R u60 Z2655 60),Z924,Z924⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R u121 Z2936 121),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R u56 Z2025 56),Z3505,(R u7 Z340 7)⟩,⟨Z758,Z2435,(R (R Z4012 u22 22) u86 86),Z758⟩,⟨Z997,(R u37 Z2703 37),Z997,Z997⟩,⟨(R (R (R Z1524 u14 14) u22 22) u29 29),(R u121 (R u91 Z3041 91) 121),(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R (R Z1524 u14 14) u22 22) u29 29)⟩⟩,⟨⟨(R u42 Z444 42),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3647,(R u42 Z444 42)⟩,⟨Z801,(R u121 Z2519 121),Z4077,Z801⟩,⟨(R u7 Z1149 7),Z2806,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1652,Z3227,Z1652,Z1652⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3319,Z141⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2267,Z3816,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z894,Z2641,Z894,Z894⟩,⟨(R u57 Z1244 57),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z187,(R u101 Z1892 101),Z3427,Z187⟩,⟨Z597,Z2382,Z3991,Z597⟩,⟨(R u91 Z948 91),(R u60 Z2662 60),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u95 95),Z2999,(R (R u91 (R Z1390 u89 89) 91) u95 95),(R (R u91 (R Z1390 u89 89) 91) u95 95)⟩⟩,⟨⟨(R u7 Z344 7),(R Z2033 u39 39),Z3601,(R u7 Z344 7)⟩,⟨Z775,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4022,Z775⟩,⟨Z1017,(R u101 Z2729 101),Z1017,Z1017⟩,⟨(R (R Z1574 u27 27) u29 29),(R u57 Z3116 57),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z2193 u44 44) u171 171),Z3665,(R u42 Z460 42)⟩,⟨(R u1 Z819 1),Z2557,Z4109,(R u1 Z819 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z2817,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R (R Z1656 u94 94) u95 95),(R (R Z3234 u64 64) u191 191),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u42 Z1732 42),(R (R Z3260 u95 95) u125 125),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z493,Z2200,Z3690,Z493⟩,⟨Z864,(R (R Z2567 u58 58) u178 178),Z4146,Z864⟩,⟨(R u56 Z1191 56),(R (R Z2855 u103 103) u120 120),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z159,Z1830,Z3327,Z159⟩,⟨Z575,Z2332,Z3940,Z575⟩,⟨Z910,Z2647,Z910,Z910⟩,⟨Z1305,(R u57 Z2923 57),Z1305,Z1305⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1908 37),Z3472,(R u7 Z304 7)⟩,⟨(R (R u78 Z704 78) u94 94),Z2401,Z3998,(R (R u78 Z704 78) u94 94)⟩,⟨(R Z966 u67 67),(R u60 Z2667 60),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u91 Z1423 91),(R u57 Z3011 57),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R u71 Z370 71),(R u57 (R u42 Z2070 42) 57),Z3612,(R u71 Z370 71)⟩,⟨(R Z780 u14 14),Z2485,Z4032,(R Z780 u14 14)⟩,⟨(R u93 (R u85 Z1067 85) 93),(R u56 Z2755 56),(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,⟨Z1614,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1765,Z3300,(R u1 Z43 1)⟩,⟨(R (R Z519 u3 3) u27 27),Z2217,Z3746,(R (R Z519 u3 3) u27 27)⟩,⟨Z878,(R Z2592 u122 122),Z4156,Z878⟩,⟨(R u56 Z1202 56),(R u56 Z2863 56),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R Z164 u3 3),Z1865,Z3382,(R Z164 u3 3)⟩,⟨Z579,Z2343,Z3954,Z579⟩,⟨Z917,Z2651,Z917,Z917⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2927 57),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u101 Z1939 101),Z3495,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u7 Z722 7),(R (R (R Z2430 u79 79) u103 103) u109 109),(R (R Z4009 u22 22) u86 86),(R u7 Z722 7)⟩,⟨(R (R Z994 u28 28) u148 148),Z2689,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨Z1437,(R u121 (R u91 Z3038 91) 121),Z1437,Z1437⟩⟩,⟨⟨(R (R Z410 u13 13) u137 137),(R u42 Z2135 42),Z3635,(R (R Z410 u13 13) u137 137)⟩,⟨(R u78 Z798 78),(R u57 Z2503 57),Z4072,(R u78 Z798 78)⟩,⟨(R u7 Z1139 7),(R Z2778 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z3207 u94 94) u122 122) u125 125),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z3315 u120 120) u124 124),(R u65 Z69 65)⟩,⟨Z547,Z2254,Z3757,Z547⟩,⟨(R Z887 u22 22),(R Z2616 u179 179),Z4167,(R Z887 u22 22)⟩,⟨(R (R Z1230 u86 86) u120 120),(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R Z1230 u86 86) u120 120),(R (R Z1230 u86 86) u120 120)⟩⟩,⟨⟨Z183,Z1870,Z3390,Z183⟩,⟨Z594,(R u78 Z2371 78),Z3981,Z594⟩,⟨(R (R Z938 u3 3) u27 27),(R u60 Z2656 60),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R (R Z1340 u94 94) u122 122),(R u121 Z2937 121),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R u56 Z2028 56),Z3506,(R u7 Z341 7)⟩,⟨Z764,Z2444,(R (R Z4015 u22 22) u86 86),Z764⟩,⟨Z999,(R u37 Z2706 37),Z999,Z999⟩,⟨(R (R (R Z1525 u14 14) u22 22) u29 29),(R u57 Z3106 57),(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R (R Z1525 u14 14) u22 22) u29 29)⟩⟩,⟨⟨(R u42 Z450 42),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3649,(R u42 Z450 42)⟩,⟨Z803,(R u121 Z2525 121),Z4078,Z803⟩,⟨(R u85 (R u71 Z1158 71) 85),(R u56 Z2808 56),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R (R Z1653 u94 94) u95 95),Z3231,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩⟩⟩,⟨⟨⟨Z152,Z1818,Z3321,Z152⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z2270 u106 106) u124 124),Z3823,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z899,Z2642,Z899,Z899⟩,⟨(R u57 Z1245 57),(R u57 Z2919 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R Z191 u67 67),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3430,(R Z191 u67 67)⟩,⟨Z598,Z2385,Z3992,Z598⟩,⟨(R u91 Z952 91),Z2663,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R u60 (R u57 Z3000 57) 60),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩⟩,⟨⟨(R u71 Z363 71),Z2050,Z3604,(R u71 Z363 71)⟩,⟨Z776,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4026,Z776⟩,⟨Z1020,(R u101 (R u85 Z2736 85) 101),Z1020,Z1020⟩,⟨(R (R Z1579 u27 27) u29 29),(R u57 Z3117 57),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z2194 u44 44) u171 171),Z3666,(R u78 Z477 78)⟩,⟨(R u65 Z840 65),Z2560,Z4112,(R u65 Z840 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z2821,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z1712,(R (R Z3235 u64 64) u191 191),Z1712,Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1488060 ok1488060)
