import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2479482 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422420040) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 1744981) (lf 1859795)) (node (lf 1695903) (lf 106114751766673) (lf 68725718605853) (lf 141304291885280)) (node (lf 87971199107208) (lf 140750441922736) (lf 15772442787) (lf 3342661)) (node (lf 35736342732825) (lf 745551) (lf 16040943787) (lf 125354526933016))) (node (node (node (lf 1122439) (lf 15302516836) (lf 1122439) (lf 1122439)) (lf 3288703019) (lf 51682885648454) (lf 8255266875)) (node (lf 14026940553) (lf 549473243359428634) (lf 53332690001951) (lf 3227913)) (node (lf 120407060603027) (lf 1459221260487163973) (lf 61029942616103) (lf 3277149)) (node (lf 123708011454623) (lf 6241787981) (lf 68726792233005) (lf 138548935098396))) (node (node (node (lf 13490069641) (lf 138552827412566) (lf 13490069641) (lf 13490069641)) (lf 3288719399) (lf 123709622509781) (lf 8389607516)) (node (lf 945853788618670227) (lf 4362592287) (lf 9371954918371161129118) (lf 3227927)) (node (lf 10738704538) (lf 1630279) (lf 9076843046387410583718) (lf 3252619)) (node (lf 352291) (lf 909391) (lf 8523735147) (lf 13087752250))) (node (node (lf 918828891648401540) (lf 16040583343) (lf 6241869907) (lf 69826371108926)) (node (lf 5838725143) (lf 140200686117023) (lf 1153045214564909216) (lf 3326247)) (node (lf 10805829787) (lf 114912455614661) (lf 15638257865) (lf 15033491552)) (node (lf 1324114368627269666) (lf 941365585509941392) (lf 60480388137040) (lf 117660629778496)))) (node (node (node (node (lf 1335429) (lf 123158724870216) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 50583239802948) (lf 17114783975)) (node (lf 2214731785) (lf 12550824083) (lf 68725987057741) (lf 3162371)) (node (lf 972865490711134344) (lf 140750441808032) (lf 6778806341) (lf 3342663)) (node (lf 53330676293661) (lf 1695949) (lf 8389501035) (lf 94568469331996))) (node (node (node (lf 1122313) (lf 16913129596) (lf 1122313) (lf 1122313)) (lf 486415151055323148) (lf 423386199232135190) (lf 16980599019)) (node (lf 7674638256168252833928) (lf 855786745484361882) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 120409073868947) (lf 112713432342661) (lf 61029808136231) (lf 3244383)) (node (lf 106113677893777) (lf 7315497029) (lf 139104127639725) (lf 13087637548))) (node (node (node (lf 24740957921293) (lf 138553498501216) (lf 24740957921293) (lf 24740957921293)) (lf 4228243499) (lf 123709622509721) (lf 140754468946156)) (node (lf 696339) (lf 4228341807) (lf 53332690051105) (lf 3244315)) (node (lf 1302559) (lf 1468229559387799623) (lf 7047274597) (lf 3309947)) (node (lf 11476983971) (lf 1958095) (lf 8523735087) (lf 116560715481146))) (node (node (lf 647185) (lf 3288719405) (lf 6376087579) (lf 141304358756543)) (node (lf 118208171548823) (lf 1144019871287591070) (lf 1859683) (lf 3326251)) (node (lf 12819095707) (lf 119311039013061) (lf 7449976939) (lf 17046757502)) (node (lf 1035923583015338118) (lf 6107603027) (lf 59380607877168) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 118761551708356) (lf 2056315)) (node (lf 5436088337) (lf 507926) (lf 68725718556701) (lf 3252619)) (node (lf 32437539397651) (lf 1859779) (lf 130307766132933) (lf 3260747)) (node (lf 53330676293649) (lf 1794255) (lf 8389501029) (lf 109961632350236))) (node (node (node (lf 145140366901257) (lf 123159530176596) (lf 145140366901257) (lf 145140366901257)) (lf 130304007577741) (lf 122609976631495) (lf 17114816731)) (node (lf 679955) (lf 1126002723126591642) (lf 140202833862875) (lf 3293455)) (node (lf 1286173) (lf 125908377247941) (lf 495453140528185382) (lf 3309923)) (node (lf 123705863905425) (lf 15906513101) (lf 139104127393965) (lf 116559775957036))) (node (node (node (lf 95117487743109) (lf 139653278580836) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 119311307448473) (lf 17181941996)) (node (lf 1243039678521868306) (lf 69823216705567) (lf 53332622934048) (lf 3277089)) (node (lf 6375612447) (lf 8486466157489704943750) (lf 7047274569) (lf 12483354682)) (node (lf 368675) (lf 6510223437) (lf 140203773485231) (lf 126456320278586))) (node (node (lf 1216014783430770704) (lf 3288702993) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 1253401) (lf 4362584112) (lf 7181492323) (lf 3326257)) (node (lf 14966841503) (lf 8560262142083443769540) (lf 8255299691) (lf 105563317338136)) (node (lf 11812520072) (lf 12470404365078758055954) (lf 8188084306) (lf 1695939)))) (node (node (node (node (lf 9463472261) (lf 14362992726) (lf 9463472261) (lf 9463472261)) (lf 129205167022243) (lf 52232641470535) (lf 8389615675)) (node (lf 10805715085) (lf 67074370527274) (lf 1826911) (lf 3326211)) (node (lf 10404369013426501148690) (lf 55531042054213) (lf 129757741859012) (lf 3277139)) (node (lf 106113677910173) (lf 1925339) (lf 8389500973) (lf 117658213859356))) (node (node (node (lf 10268778629) (lf 139652204838996) (lf 10268778629) (lf 10268778629)) (lf 129753983303820) (lf 9076798002144061571222) (lf 2072701)) (node (lf 12013723795) (lf 35738356244527) (lf 122610245099679) (lf 3227925)) (node (lf 414348759850500108) (lf 8412670172896167502018) (lf 131407143297191) (lf 3244399)) (node (lf 8264866511433774596240) (lf 1695823) (lf 1135037413930401964) (lf 126455380754476))) (node (node (lf 95118293049477) (lf 12819226795) (lf 1008925627905540248) (lf 69826438225983)) (node (lf 2080579607) (lf 106115691405487) (lf 123710025179297) (lf 3309861)) (node (lf 4228112407) (lf 360328107062231048) (lf 7047258185) (lf 1105999)) (node (lf 1368103) (lf 6510223377) (lf 1144045712428351662) (lf 109964048269376))) (node (node (lf 1695889) (lf 106114751783085) (lf 53332555817045) (lf 141304359002337)) (node (lf 2214797321) (lf 141300197744817) (lf 15772459235) (lf 3350935)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 16040960235) (lf 13892780056)) (node (lf 127555161342088) (lf 14698602707) (lf 2023603) (lf 15302418532))))) (node (node (node (node (node (lf 17314365458) (lf 13893173320) (lf 17314365458) (lf 17314365458)) (lf 10994736874783114616866) (lf 6241820755) (lf 1859763)) (node (lf 1695919) (lf 12953460881) (lf 53332555767885) (lf 141304291885248)) (node (lf 972865490711134344) (lf 140750441922720) (lf 1876069) (lf 3211591)) (node (lf 53328528777241) (lf 876623) (lf 9224444023324234498218) (lf 126454038577176))) (node (node (node (lf 1237127) (lf 15435874383) (lf 1237127) (lf 1237127)) (lf 7315234859) (lf 51682885648406) (lf 8255135803)) (node (lf 11879587985) (lf 105015911276699) (lf 69825498701855) (lf 3326217)) (node (lf 120409073885339) (lf 1459221260487196741) (lf 61029808365639) (lf 3293533)) (node (lf 88521223381137) (lf 7315529805) (lf 110016824868412175078228012) (lf 139648446742556))) (node (node (node (lf 13490135177) (lf 139652339056726) (lf 13490135177) (lf 13490135177)) (lf 4228259887) (lf 119311441764553) (lf 68727664902236)) (node (lf 204819) (lf 8523358271) (lf 9371950412022486253726) (lf 3277079)) (node (lf 87971467575436) (lf 56630687899719) (lf 9076870068535266164902) (lf 3187075)) (node (lf 811043) (lf 1712335) (lf 7449960495) (lf 109963645616186))) (node (node (lf 918828892453707908) (lf 8781505959783715651750) (lf 8255152219) (lf 141304358953151)) (node (lf 10256777031044749778962) (lf 140200551866543) (lf 1153045214564843680) (lf 3195179)) (node (lf 10805829783) (lf 119310502125765) (lf 15638241481) (lf 15301927012)) (node (lf 11745419427) (lf 1008921229322190992) (lf 60480388137008) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 125357748158536) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 119311307530437) (lf 17114783959)) (node (lf 3288473609) (lf 102266595197074) (lf 53332555702301) (lf 3187075)) (node (lf 118757994471560) (lf 1614019) (lf 7315693637) (lf 3162443)) (node (lf 35736342700049) (lf 1679555) (lf 7315742765) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 17046683727) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292621) (lf 122610110881991) (lf 16980599003)) (node (lf 1204243) (lf 1126004372998078634) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 837756402579759250) (lf 125908377215173) (lf 495453140528414790) (lf 3277151)) (node (lf 123705863938193) (lf 7315628109) (lf 139104127590605) (lf 109962706092076))) (node (node (node (lf 1207006483456327693) (lf 139653010145376) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 7449468971) (lf 119311441666201) (lf 140754468946156)) (node (lf 237593) (lf 4228341791) (lf 53332689952801) (lf 3277083)) (node (lf 2214846491) (lf 127008023060679) (lf 7047274597) (lf 10201653272)) (node (lf 12013854883) (lf 1712209) (lf 69826438291503) (lf 117660227125306))) (node (node (lf 385055) (lf 4362477615) (lf 4501428942933745877018) (lf 140203773386943)) (node (lf 711652314142883974) (lf 1144019321196232862) (lf 6913040483) (lf 3178801)) (node (lf 14966579355) (lf 114912455598217) (lf 7315742819) (lf 85772107743256)) (node (lf 11879637129) (lf 5704933395) (lf 1007715) (lf 139650862661696)))) (node (node (node (node (lf 1597587) (lf 14227767375) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 14295908548) (lf 8523849851)) (node (lf 5436219409) (lf 311318) (lf 68725718491165) (lf 3260675)) (node (lf 50031738724379) (lf 1613893) (lf 1062977070778040516) (lf 3293515)) (node (lf 87045020344130017658339344) (lf 1925327) (lf 7315693645) (lf 10469629980))) (node (node (node (lf 84122371432581) (lf 125358553464916) (lf 84122371432581) (lf 84122371432581)) (lf 96768634470540) (lf 122609976533143) (lf 17114816699)) (node (lf 1812127763) (lf 9224227823600260169882) (lf 140202833862871) (lf 3326223)) (node (lf 2214830107) (lf 117111747289221) (lf 131407277777095) (lf 3342691)) (node (lf 123708011454617) (lf 15906480325) (lf 1135037413930598604) (lf 117659287601196))) (node (node (node (lf 95118293082253) (lf 138553901154406) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 123709622395033) (lf 2089087)) (node (lf 1237015) (lf 8523341871) (lf 53332622835744) (lf 3178789)) (node (lf 2080595991) (lf 1646665) (lf 7047274569) (lf 12886007872)) (node (lf 827427) (lf 6510223433) (lf 140203773452463) (lf 138550948364346))) (node (node (lf 1187975) (lf 4362477585) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 2214797335) (lf 4362584096) (lf 6913024035) (lf 3244351)) (node (lf 8191210140627843104918) (lf 7969930299079227113608) (lf 7449960491) (lf 13087473688)) (node (lf 15570698406) (lf 14430150867) (lf 2056439) (lf 14228676692)))) (node (node (node (node (lf 13221568645) (lf 15033172047) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 52232641470487) (lf 8523833451)) (node (lf 11879456909) (lf 67074370527258) (lf 53332690034775) (lf 3350935)) (node (lf 102815008792731) (lf 55531042086981) (lf 129757943210180) (lf 3178845)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 7315497005) (lf 123155772080156))) (node (node (node (lf 110511187370117) (lf 123159664394326) (lf 110511187370117) (lf 110511187370117)) (lf 129754184654988) (lf 9076770979996205891734) (lf 68727732019293)) (node (lf 14161207443) (lf 35738356244511) (lf 140202699612319) (lf 3326229)) (node (lf 88521223397517) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 3285391)) (node (lf 8265006124671624741008) (lf 663631) (lf 1135037413527748780) (lf 138550008840236))) (node (node (lf 112710479093893) (lf 16040452267) (lf 1008925627771322520) (lf 69827176546398)) (node (lf 5838675991) (lf 106115691405471) (lf 141302345441441) (lf 3211559)) (node (lf 6375596055) (lf 468414498119122952) (lf 860233) (lf 1695879)) (node (lf 3154436131) (lf 123709085556937) (lf 7449976913) (lf 12885549120))) (node (node (lf 1302663) (lf 12953460911) (lf 68725987057755) (lf 141304359002305)) (node (lf 17593863946248) (lf 141300197744801) (lf 15369789603) (lf 3178821)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 15906726115) (lf 116558433779736)) (node (lf 15570698376) (lf 14430134419) (lf 2056419) (lf 15436636262))))) (node (node (node (node (node (lf 1106053) (lf 116561655005256) (lf 1106053) (lf 1106053)) (lf 10994736881380318601250) (lf 5704933445) (lf 1728691)) (node (lf 927837191354318982) (lf 864788446912544912) (lf 68725987057749) (lf 141304291655872)) (node (lf 118757994471574) (lf 1153027620231053472) (lf 7047258211) (lf 3227975)) (node (lf 35736342732817) (lf 876635) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 1368199) (lf 15436734566) (lf 1368199) (lf 1368199)) (lf 3288702989) (lf 47834259308566) (lf 114248139091603012690067514)) (node (lf 14027071633) (lf 105015911211163) (lf 69825364451415) (lf 3178765)) (node (lf 102815008776339) (lf 117111747322053) (lf 61029808365607) (lf 3342685)) (node (lf 106113677893785) (lf 5436448781) (lf 139104127639781) (lf 102266124582956))) (node (node (node (lf 7379382255801213173892) (lf 125359358771296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 119311441764505) (lf 8389492828)) (node (lf 5704458259) (lf 69823350956079) (lf 1843297) (lf 3326231)) (node (lf 10537353356) (lf 1468220762757857351) (lf 9076870067985174806694) (lf 3219847)) (node (lf 2886000675) (lf 1695943) (lf 8523735143) (lf 12482895930))) (node (node (lf 253969) (lf 1450033) (lf 6241869851) (lf 141304358887647)) (node (lf 87421443301523) (lf 140200551866527) (lf 9445746397715736690848) (lf 3244331)) (node (lf 12819112095) (lf 110514274869385) (lf 128108541542600) (lf 15436144742)) (node (lf 15503515811) (lf 1728595) (lf 60480387940400) (lf 125357211287616)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 118761551708356) (lf 16577781975)) (node (lf 5435957257) (lf 4228177943) (lf 68725987057693) (lf 3195139)) (node (lf 1269787) (lf 1630403) (lf 486445941139456068) (lf 3195211)) (node (lf 53328528744465) (lf 1794253) (lf 68726792478821) (lf 105563585773596))) (node (node (node (lf 145137145610249) (lf 17047347326) (lf 145137145610249) (lf 145137145610249)) (lf 130304007577771) (lf 135804653084887) (lf 16980598971)) (node (lf 188435) (lf 1126004372998078618) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 981871590655615122) (lf 117111478853765) (lf 495453140528414758) (lf 3318163)) (node (lf 123708011454621) (lf 6241755149) (lf 139104127590573) (lf 11543371820))) (node (node (node (lf 1207006484530069517) (lf 126459138850916) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228243495) (lf 123709622493385) (lf 17181942010)) (node (lf 696345) (lf 8523341883) (lf 53332555735073) (lf 3326235)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 57731273498697) (lf 10470088732)) (node (lf 15235113123) (lf 53331750395977) (lf 110621361574202983892762670) (lf 123157785346106))) (node (node (lf 647199) (lf 35737416605713) (lf 14967070931) (lf 9445881521099734106334)) (node (lf 963857191877664902) (lf 1581121) (lf 7181475939) (lf 3244337)) (node (lf 12819095703) (lf 128107668906181) (lf 7315742763) (lf 94568200896536)) (node (lf 15637815463) (lf 6107619411) (lf 1007699) (lf 13423370312)))) (node (node (node (node (lf 1597603) (lf 14228774996) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 14497259716) (lf 8389615723)) (node (lf 2951695242168969035784) (lf 1531963) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 50031738707987) (lf 46734412161093) (lf 129757943210210) (lf 3342667)) (node (lf 87046200935750735069642768) (lf 1794243) (lf 7315693613) (lf 13892812828))) (node (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 129754184655018) (lf 9076798002144061571270) (lf 16846250171)) (node (lf 5570224147) (lf 1564735) (lf 140202833862815) (lf 3178773)) (node (lf 6241361947) (lf 125907840311429) (lf 131407277777063) (lf 3244397)) (node (lf 123708011454609) (lf 13758931085) (lf 1135037413930598572) (lf 123156845821996))) (node (node (node (lf 112710479126669) (lf 139653412798566) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 1008925627905638600) (lf 69827243663423)) (node (lf 1677910035) (lf 8523341855) (lf 53332488618016) (lf 3195173)) (node (lf 4228112411) (lf 44535120453701) (lf 860261) (lf 1597575)) (node (lf 827437) (lf 53331750363153) (lf 1076488969238724782) (lf 139650460008506))) (node (node (lf 1302673) (lf 11215908654132681342992) (lf 16846119067) (lf 9445881518900173848766)) (node (lf 1677910025) (lf 35738289045536) (lf 13060772241828668530722) (lf 3277119)) (node (lf 1318945) (lf 8560226109437932765320) (lf 7181459499) (lf 109961363914776)) (node (lf 127555161342088) (lf 14698586323) (lf 2023651) (lf 14362894422)))) (node (node (node (node (lf 13221601413) (lf 15034081376) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 47834326425623) (lf 8523833435)) (node (lf 10805715081) (lf 549473243359428634) (lf 69825498701915) (lf 3178761)) (node (lf 120407194837147) (lf 1459212463857270853) (lf 1892455) (lf 3195229)) (node (lf 106113677910169) (lf 1679437) (lf 68726792429645) (lf 125354795368476))) (node (node (node (lf 13490004101) (lf 125358687682646) (lf 13490004101) (lf 13490004101)) (lf 1433647) (lf 9076798002144061472918) (lf 68727664902236)) (node (lf 12013756563) (lf 69823350956091) (lf 140202699579551) (lf 3162391)) (node (lf 87971467575436) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 3309935)) (node (lf 1335331) (lf 647239) (lf 1957999) (lf 139649520484396))) (node (node (lf 112711552966797) (lf 12819226791) (lf 1794139) (lf 69827176546366)) (node (lf 2080563219) (lf 140200686117051) (lf 1153045214564909264) (lf 3227943)) (node (lf 6375858207) (lf 468418346611163144) (lf 128108608659657) (lf 14228185172)) (node (lf 6912532515) (lf 123709085524113) (lf 7449976881) (lf 13893107776))) (node (node (lf 1433735) (lf 12953460909) (lf 53332555816989) (lf 141304358772929)) (node (lf 119307817394327) (lf 141300197630113) (lf 15772475619) (lf 3195205)) (node (lf 53328528793625) (lf 647245) (lf 16846266603) (lf 117657945423896)) (node (lf 1400875) (lf 14698569875) (lf 2056403) (lf 16913031292))))) (node (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 6241820741) (lf 1126035161941164210)) (node (lf 1187857) (lf 12550824099) (lf 53332555767837) (lf 141304157438144)) (node (lf 118757524684936) (lf 1153027620231053472) (lf 7315693667) (lf 3260743)) (node (lf 53328528777233) (lf 1486246157188972620) (lf 7315742821) (lf 139648178307096))) (node (node (node (lf 1630343) (lf 16912449615) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 51682885550102) (lf 17114833147)) (node (lf 14027202705) (lf 102816351084699) (lf 69825364418591) (lf 3195149)) (node (lf 120409073901723) (lf 125907840344261) (lf 56631493189671) (lf 3211615)) (node (lf 123705863938201) (lf 6241755205) (lf 130307900350637) (lf 105564659515436))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 3154468903) (lf 123709622509769) (lf 141304224768237)) (node (lf 237587) (lf 69823350956063) (lf 53332690051153) (lf 3195163)) (node (lf 10738704524) (lf 1468229558850879559) (lf 1908841) (lf 3277179)) (node (lf 6644097059) (lf 1827023) (lf 7449927727) (lf 13893058618))) (node (node (lf 385041) (lf 35737416622125) (lf 8255168603) (lf 141304358887615)) (node (lf 118207768879251) (lf 864796144299262110) (lf 1153045214162190496) (lf 3309867)) (node (lf 10671579287) (lf 128107668906183) (lf 1925227) (lf 16912539772)) (node (lf 15503581351) (lf 5839167571) (lf 60480119504944) (lf 126456722931776)))) (node (node (node (node (lf 1335431) (lf 138551887888456) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 14497259730) (lf 139654554501334)) (node (lf 3288604689) (lf 507942) (lf 68725718556749) (lf 3227907)) (node (lf 32437673631771) (lf 1728707) (lf 130307497681093) (lf 3244363)) (node (lf 53330676293657) (lf 1925325) (lf 68726792478765) (lf 13087506460))) (node (node (node (lf 145140366835721) (lf 117661971955796) (lf 145140366835721) (lf 145140366835721)) (lf 130303739125901) (lf 122610110881943) (lf 17114816747)) (node (lf 221203) (lf 1126004372998013082) (lf 123710025195735) (lf 3260687)) (node (lf 981886983952621714) (lf 125907571875973) (lf 468430992672604198) (lf 3342687)) (node (lf 106113677861009) (lf 14027432133) (lf 130307497500845) (lf 13892943916))) (node (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 123709622493337) (lf 16980590828)) (node (lf 696349) (lf 69823216705583) (lf 53332622934096) (lf 3178785)) (node (lf 4228128799) (lf 8486430125394151096454) (lf 860263) (lf 11543830572)) (node (lf 1017911383730471075) (lf 5436448841) (lf 140203773485287) (lf 125356808634426))) (node (node (lf 647215) (lf 4362477613) (lf 16846151899) (lf 9445881521099734106302)) (node (lf 963857191810515078) (lf 35738356162593) (lf 6778806307) (lf 3260721)) (node (lf 14966579351) (lf 128107668906121) (lf 7449960547) (lf 102264782405656)) (node (lf 15637815433) (lf 5839151123) (lf 811091) (lf 1597519)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 1761367) (lf 8389615707)) (node (lf 9731940489) (lf 34088820228122) (lf 105181121517887267174711324) (lf 3293443)) (node (lf 10404368998033204142098) (lf 55530505183301) (lf 127558718603460) (lf 3227987)) (node (lf 88521357631641) (lf 1925315) (lf 8389501005) (lf 116558702215196))) (node (node (node (lf 110510650499205) (lf 138552693194836) (lf 110510650499205) (lf 110510650499205)) (lf 1062946280693907596) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 10403111059) (lf 4362592315) (lf 140202699612375) (lf 3195157)) (node (lf 6241394717) (lf 125908377182341) (lf 131407143526567) (lf 3211631)) (node (lf 7084274890716363292816) (lf 15906480269) (lf 1067481769849749676) (lf 125355869110316))) (node (node (node (lf 112711552868493) (lf 139654889193596) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 1008925627905638552) (lf 69827243532351)) (node (lf 47830433718291) (lf 96114251527134608856825886) (lf 141302345490649) (lf 3227941)) (node (lf 6375596059) (lf 468418346611163204) (lf 7047258185) (lf 13422878792)) (node (lf 160535408902178) (lf 5436416017) (lf 1144045712696787118) (lf 13087801408))) (node (node (lf 1433745) (lf 11879702701) (lf 1126021967331868826) (lf 9408965512754617893054)) (node (lf 18143619768329) (lf 4362469408) (lf 15504023779) (lf 3309887)) (node (lf 35736342749213) (lf 8560262138234951729288) (lf 4501501009324950700074) (lf 10201194520)) (node (lf 15570616456) (lf 14295916691) (lf 2023635) (lf 15033983072)))) (node (node (node (node (lf 107761535877253) (lf 15301640271) (lf 107761535877253) (lf 107761535877253)) (lf 1417261) (lf 52232641372183) (lf 8523833403)) (node (lf 11879456905) (lf 67074169061402) (lf 69825498701911) (lf 3211529)) (node (lf 102814874558611) (lf 1459221259950293061) (lf 61029942616135) (lf 3244381)) (node (lf 123705863954585) (lf 5436448837) (lf 68726792429613) (lf 126454307012636))) (node (node (node (lf 10268844169) (lf 126458199326806) (lf 10268844169) (lf 10268844169)) (lf 3288719403) (lf 9076798001593970114710) (lf 8389607532)) (node (lf 14161240211) (lf 4362592303) (lf 8265145767599913156766) (lf 3211543)) (node (lf 87971467575436) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 3342703)) (node (lf 319523) (lf 778319) (lf 7449960551) (lf 105565599039546))) (node (node (lf 918820095555379332) (lf 16040452263) (lf 6376104027) (lf 69827176415294)) (node (lf 5838659603) (lf 140200686117039) (lf 1013431976446263456) (lf 3309863)) (node (lf 3468267126628559306774) (lf 468418346611146760) (lf 15638257893) (lf 14362402902)) (node (lf 6912598055) (lf 1008921229322191048) (lf 7315529777) (lf 116561118134336))) (node (node (lf 1433759) (lf 11879686289) (lf 68725718605909) (lf 141304224555201)) (node (lf 119307817394313) (lf 106115624206496) (lf 15504007331) (lf 3227973)) (node (lf 53330676293663) (lf 745549) (lf 15906726059) (lf 123155503644696)) (node (lf 32438613270563) (lf 8043744303020015894674) (lf 2056371) (lf 17047249022))))))
set_option maxRecDepth 524288 in
private def p2479482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139221bc4370bee10f2518c1d70db61b563a286d4945f034c082496585ae259403846af8e761aba157c28d08490aa615785ff055128b60ec81f49457127c4f54a2980a604f2513c2b50609289616e83049447008c010874d124e1d2a510c6350735287e322850b1415287607384389437034c49a4a198a9e156c4064a1782da021250ac0430215284e2fe866c91970a0c4654a1187ba139233ac03f015119ce33a85f30ce5283e27c8514941b008c010810083db07b417f4a0b8c8228262f68408940f0f9c2124a05803607c2501c3d30bd128060f385d30a7927fe01e81f693fb166432249fb8c2619024fcc751010927de0698499087127d62c0821a93e7083411949f1841a073a4f7c11f028127b61f6849b084127ae309865e93d3014c0d1814693cf1d0c34480028dff1d0437f49e58482178a4f1c04303f11a863a086a093c315441a1835693bf09f418049dd882610541f9845893b718644ecc48d0c81275e38a838693ab161432749d3856e26ca4e8c5f70819273e1f989cd8886103a4e5c44d082927261ea835c938f18042a249c58b2219124e1c04306ed27062a889bf0a5e14ac0ee85bf10e526fe27884f310e526f606c80d510f126ee18c899293730f4c1af49b7893210fa4dac6350c6e0e6a4d9c0db052126c61a1852e935f0a0413c8084935b107c1ae46eb84ea1bac03848fd92fe191c313882d0ffe261441c88fd0bf60cc428c46ab8d5601c24d5c26f133d25fe313882d0ffe261441c88fd0bfa25fc428898d8662104a4bfc6270ffe20b447e897f131926a61a189a789d614aa4d2c16b025d268e2d8897c93430adc147499f83120bda4cec2b705e1266e1da851893330f4c26a470f8e1e0e1a4cbc18105e526561f38408932713ac2864977816e25da4c8c2b705e526360ea87bc930b189c4c280cf0f4526164c286470c4e1ffc416898d11f9263e0fe829e931b263c3f585fb019a1e1c0d2898c931f17ec1768685019a1e1c0d3898d828e0ed402e851913171ef44c4c1d510a1261631387ff105a23f406780cd0f461e1c4c087eb130a19424c3c26f05ed261631387ff105a23f41db85b1028e1ef44c1c26f02ea0bda4c0c1a50ca20edc0a3497f8b621942390c27d04751c463908695870e1a54388497d80ba08ea4bdc5fd12f30c94221840c92ef059c0974975865e145a4b9c211047125c627b855f0a2925be4ab81f70a2a145c1d9801b067522460cf889092db13dc306834b0aba15024b5c59910dd25a62af81f292cf17ac31f49658d5e1cec37a49638b2218fa4b0c0a30109257e00180d10d121d0c35a495d87ea104a4adc4f70656157428b49598ab61e424abc3370a2d255625783f90869254e0ba82f292a30b0c178494f87ea103201dc03b065a0dda4a6c01d020610cc1b9470b81460954042468b8d161c2c1c3494b8b8a127c330494985220a3c06f81df03ba21e24a3c273128b0f642f4494386a215841a64941855a11c433b493f8c2618fa49ec5790bae098412d82aa9277022c04482f4927315a42b7850c926f05ac23884c0926b0f9c211493386b602341ab493189d614b2497c61f053124b60d281a70fc524ae166829091b306cc46c492984ee07c2493c4531215244e1048912924b09ec17f825d03f1248e1958512924317142f0491f8bf6193a48ec34b087d1c363868386923715843f3491985c60b9404249178cf22456259860b0ce1244e08d808492230834158490f856a0b0c48482ac921b0fcc207490b834e040a484c62d0c66215a34dc69b0e29241e2e285e6919f0b644674905893e197a481c16111e70ab4158816511e5240613b808491ff180420748fd8c5218ac1cd48dd8f361e843d1867911b923ee33d830311f30b7c170808491ef121426a48f585120a1c00b48f384b20212478c4f70a2523be2d6851491db13dc28b48eb81160bda474c5fd0c9d239e1d986488e0f1cec38348e58696183421d48e38922238630c864091bf17d428a48dd8c4e193246dc5f30559236633f830891af0cac28b48d5802e234e185830d06ed23461198235076e017a467c2db0109233612981650109232e13d808491930b7415648c787ea103a19fc37906ee0ebc19f48c58366040a461c601082123062488644917f182c21c46c78d7e1d1436348bd8b5a192a45dc56303e922e622881068dc71d1437148b784fa07c23f9c7f3002d22d63ae881501091f063e08751002d22ce33c87e291631f940d988448a4b149432e46bd8e861af2457c16b025922b6166865e9157171c2df88a980e20e1c35587450e19229e313864a914b0fcc21d48a38c5a181a450c4f70abe14f244fc167016e03aa44ec3f30871226e1fa860691331614325489787e610d244ac5850c7d224e1fb840e912306c4042488f805203ea446c071005e1aa43a1869c91171c24359c0710d361aca444c48d09a1221e0ec81f0910b07240f44883834206d40424881831e0bca43fc2b710fb0624179487b87fa181a43cc00300e21a343a286aa90ef000c348c6910d1d21d603a807705cd21ce00183870d1e1d04387487180061a6c34c486f8c3218fa375c6a90e861baa436c1ab033602121cbc397002d21ae06d842490d3077c2e3852c90cf0384432c2c10521218e1e8848b09a9218623e849b09a1217e195840c90bb15542a7884c90b70adc42cc26f05e1) (ReplayFast.packedGroup 6 0x1d063b287408e771d3439d47318ec61cc2396c7690e591c8e3a787228e3b1d5c38e478f8c5625ca3b9c3c5126d0e6e3ad839a8df31d6437c430d804e0c323aac02511090d461e28350869b0f141a6434f878a0d3a38cc75b0e310d261de8348868f0ef41a34345877a0d121cdc7550735005600a839a8017002c1cd401380260e6a00bc7f7002d1d263fe80168e8f1dcc00b47458fae005a3a1c7f5002d1d063fd80168e771e3c00b47318ff2005a396c7ff002d1c8e3d480168e3b1fb400b47198fe2005a37cc7ef002d0e561ca8016861b0c3400b430f861e005a1c5c38b002d0c2e185801686230c4400b46f18df21bc2370c6f90dc11b3637c86cc8d8b1be436246bb8df21aea351c6f90d450e1e396838680e31cb403840038e5a000a38bc72d0e451a4e39d869287e31d041f846dd8e821b7236bc7410dad1b063a086c08d731d0435c47058e821c12386c7450e191a363a2868c8e271d1438e46fd8e8a1bf235bc7450d6d1a9e3a286a68d531d0c35446258e921892358c7470c4913d639884f487e31c5c1f846ad8e320fc21c3c713070d01c635880708d531aa403846978d5a01c2001c69700051a4e349800292df0c544e0494d803225324a0c00b12dd24f61e4893c920718dc4a048d38102240a19fc8d3067d28063048a0093eb157c478497387ea11da01dc4510075250e2d48972926f0c344a145cd87821732256c3bf095912a61df84a889570efc255470b87921c2a19dc30b06750116010804487c30f0c1f043e387860f8a1efc3c307bd03be01180ee81d7008c07540ed804603b2442c257110917561e485d483d300940f444c1878e13021ffc30f07fd0ce61858338867b0c2c19e45d78792175a2ecc3c90bb1130e1e384c2897f0f1c25f4351861a0d421a6c30d06990d3e186834e913f096c4fa4699878e24da2bac023113d064e34c81930ae929d61ee8084926317144984a73896613822bac0cf0f2615d43c54a718cfa0c1a0c9c699032629be06787948327033c34c819314db03343b54a6b8c1a0d2c29d4a6987ce036c211419394d2064a4e1c34b138529a617f82b5119e221e147803f110d298e36186af8d5e01c247ac5bd0ced1a6634c88f514af03343bc4a1f81b60a4a476c55f11d91ba62fa85188d331a6437488f514c6064c182867d0262295c53482cd143d29a647a8a5c94cf079c1314a6581b61f2a346c68d0005298e15a8131143e297234cc19311ea1a62530c0930dd51ba647a81930d321ba452ec0cd0edd1ba64da88e110361ba234cca5d0d3203343b94a5f8c26288252ec527119d23d60c988f5077204c452e85750f8d29761e383c314ba137c27184531006156c33e882d0c26112440c82ff056a0a3c14889eb0cba076420f85c503e607c4412855f0052208418c835a94bb18e418482ff14b70b743404a598b8a197247ac19311ea0bfa52bc82b0aea1f52529c151099d294624c86769443121431e48f5832627a447c88f5144205040b482eb04b208d2510c2b50b0a05040868a210c320a6a510c93f0fa925f60ec828e9203131434048f593d2233a466c0a3119907ae0f581008e2b1214320469b84fe240234cc6990d36051a293c0530a4d1a2600181d70d121d0c36946e9891e11fc06484030c3217c431f81c30ad621ca0c9c193019e1e320c9c1930d1d1a6e02e8a508d3308d44be823b041a084402c8017073623d408f863705591a3e0668770832704c40c9868f0f7e1f6c2bac61911c2100c2ba85f08d1f1f5c3ee87530dd21a3c0a380a3032e2402347c05d0456016451045758192070c001868f0e821b2434c86f90e2a186423f848f0d360e1c1658575022e0a7a374c7db0dd2294c3df4a5581a607641494a538c3223844b1847f091e032420185f10c7e070c4df85890e67000c27a86990df21cca374c7530fba1ba40d18197010a0824154813b0465244e10682aa8dd31d4c3ee87d713d2244c02e86e91226294602c822f144323d415482ab02462882489c143122608ca374c23b00a61ba2527c63505551ba611d823512fa0164104820d042223d404280170736046c07283fd0181064e0c982b502621ba450f87be948f083c0e74a1f91c211fc34d49b5890a2382374c2530ea61f743eb86e90ddf09fc04246e982ca05a40a1805d0456016447a89b505611a6e30c829105320a6c0e080b302a61a4608b80030d221b220c9c69b0326291a34dc2b50fb6087c23f848f03261a6c3df419383261d4c3ee863913d22464341469b8d360a3a293c143054a08ca0c9c6e9056a064c5278a46832704c410f828f03b203c40f881f30052010c2a387d9143e1f941e9899912d2133c1ae81510fce149c43485290bce023c13a81930dde1cec36846e9856a1f6c10f848508fe123c147869b149e1efa34dc619053218fc0e082470ada080c1c3869b0dd1293e49687e3056a1d4c3ee828f052207640f881f3005200fc02185470fb2293c4f589190fd5293e24c84e109c611241e589ad0fc127e63e389f8949b18d410882aa9497184c3214a4980720402523c8e10f7d291631a85790afe29043374a43807e0402520c5f9055528fe16e8672894f129c25288a8947328e40384355899e0d542104a3d8c1619da51dc071032628e635487430d9d28de30688a0946b01dc03a82ea9467173c33744e58b7a179a21ec3c70786)) (q (ReplayFast.packedGroup 6 0x1a325fec189133215644cf818905e61f1423e848b07a6090c269835f02ba022c454858716812fee0d4819901092fe6045808d0bd12fde0d28308979b2f3431f4bf581be0d0c43b81c30a5d2fce046808909a52fc62e085e497c307445e54a9585822a5423d8be097df18542c7863e952b1904322861715292fb62c8893e80ef01dc0224a958b2e2a525f5c72709552fa606d80fb029e26ca5f3c47b09121c325f2c4b3086a10dc2fe83fb01d605b43384abd86962af25f1c0c50d1925f64be854097c312245e34bdf88f62f7630b864097b712245ecc5970c892f5e320863f075611ec3874bd585e20bdc5ba82bf032222a25e9c19105ed2f460b780ee979f128424d88a8979b17ac2864bcb8d56030c3464bb1976214325e4c31308252f162c48bc4978f09ac54a88a9178b185431f4bc38656146a5e0c5c90b8222a25dfc0fb177b00a40fc4bbb87a6154449048898306222218ac31506ad2ee62a885c70bcd2ede0698a06976b15441a1835c976715242e289a69263152449849a98b8a26a25d8c5eb0c852ebe2428644975b193c2fd85149757132c2f34ba994b217ac2954ba787a6134a5d2c27305ed2e6630d8b9897470f9c2104ba183b22e7e161828e95d7161c5754b9d87e610325cdc5c514b2198430d8abe973318744544b9784ca07c25cac5ef0a552e4e30e865a97230cb42084abb87b22aea5c7c341084d2e362ca85e2971718ac3264b89955e1e925c3c5ed16a52e160d48b8385060c225c0c86913792dfe27b854096fb034c24c8a8296f718142074b7988a210425bbc469009a04e25bac2c116e705fc1794b718d86038a5b7c25d04be19ba5b4c25716d12db65b5874912270a1c4894b6b8512047c1564b698392086a5b3c2c305212d962ed835696c70d145b0c7050e1d2d7e05c80ee94eb138427384b514e92d761f683ef10e52d6e10c81ce96b30c7437e869e91870cac461851696af12cc44b4b558ba219ba5a9c49f0cb52d4628685ef081115be2b785f0915717a42f183d907a222aa5a7c2cd15a92d3616582c90d2d2d2e32d85f1093e1ab25a4c81b11512d1e0a6815b09a1052e15d814b05e52d161f585f08297052c14d4b438b9a179a5a0c4ed0a192cfe06c8b16967b17bc2974b3b8e1e13bc43b4b39859a197259bc2cd05412cd614f829902aa045a599c18b05ed2cc60be80d901f52cbe0e185f0965b170432e47118e221252595c48f1653165c31e4b2787760efc2674b2587760f042f04b238f5a22a2590c3f90c0d2476306891c963f062c34b4b1d89f6146258dc059003d2c660bd82f2962f0b2c1484b158e6e1732589c829002a002c00987488fef20543fb4ab18c5618a43bc800b15612c46314862b15691f5e3eb87a6961f063c17b4b0d85aa0b4c3554ab18ef218a43158ab09617061c26a4ac78bd22b1c1ec86aa961319ec33f884a916722cc3f54b0787760f042f34b05861e0c443034b03926e0c7a580c3bb077e134a57fc82b0cf61f6a57ec3d10906133a57dc68d0db52be60bd82bb05e52bde2d6864e88d70fa423c849d08d52b8e30f815b15c52bd60a781510cbd2bce1e083bf0cb52bc630f84a315c52b1e2f485e307a22b1a577c61f059f0b3c2e4865c923f247c28c4aed8b7a14f2575c5930e1d2ba624c8ae78b8a196a572c5c10b0e178a571c2d10cbd2b86193855d0a252b7e086849908ed2b7631485a50c9d2b6e0fe82288fef002c3fb4ab58fba2ad2555c00b15552b6616282c70d2d2b5e2bc85d495ab187c4824ad38c3e2962568c53b0a82097c2eb4acf84aa1752566c4790906275a565c2bd05e12b261ea83cd157d2b1e2e0870c958b0d041ab4ac38d2e1c141a34aad80162ab2560c16902e211da55fc49d094622a24e3c9c7087d2ace0058ab2956b0054009800b0e891f5e326862b0ca216c42d487dd156a00543eb4aaf8f8e2aba55ec4370876199455e4aaf956a2aba55ec6010a752aee1e888a8957312641a08436956f15cc373c0030dce080a55ac64d0ca218a431585b100152ace00980150e451b1e05981170d8e038a558c01500261d1a557c64d0ca218a431585b1155b005400987c095570054009873a8fef00543fb4aa9893219c2553c4690d211b26364811691170ef44458348954b09bc2f44aa38a2e14541d9833a954318242e7853a953f059c05b80ee953b014c1194a9b8bfa103a54cc84503a62a5e40d8878952b09ac2c488a8945f076451782929527184c4f582f305e219040a8845f0952023c359872e9523173c27e8582951f1be443c4a8d8522034c0814a8b84fa0bfa544c3370b6608ea543c20d149e0052526c289149a004a542c63708ed2a0e21b84390c1a0d3a540c4f90c0d29fe1448287072929f61da841294f70ecc2094a798c6e1fe41564a778c660aaa4e0c0350151232631988c884f309e414088d292e713b42f848db8bf2236a4a6c49d093e275c34a86ad10e224de27785f091a7233c042811b05512216322863f0902124c30a870e8fff0a1c15847fd8216040422280ee8ff71814209453f8a7e17d42a147f982520e523fbc0130e991fd630282870fe70c2c20947f18412083438c80848fdf007402f47ed93ce21dc369870f0b3a075a3ebc0130e891ea6225894c8ebb01ec46940178ec2005a3a4c7670e911d1e3a587468e8b1d4c3a2474d8eba1fca3a1c75f0e85) (ReplayFast.packedGroup 6 0x5a40424ccb8b6216a400a4cc98b5e0052663c141028a02640304cc5859a0a3a661c005001e1c72660c5ad0c56193a488c1230c6e29fc48845db8bb6172426a84cf031a2afa53bc2dd14ed32fe16c82a8997b26143264cbb866e1fea65cc01d0ff532de14f82230c7d32d609181429967016411d4cb18cbe094432d4caf85b2085c1554cad8bf619c23ffc6350ffd32ae1048232995318dc653c1230559293e2bf8a4e942f06a40278146813f0084184830304a6027c50b4a1d87f62872652c2c310a1328e2ce84890c8928e651c8194994316bc28c4c9f94a22e9a4f8c28709fe27c2576c1d915d9327609181449937048c5424c998c02144a544c333151126ee00689ba98370fcc60d4b5b8a022d6a64bc6330c5e18c45564c95804a009c29f4bc7878a0f2429f45bb890a27ea2dac5b5071e16ea4a6c3bf12992c1e1398bc691572c1c4554a89803a2a22564c3bf15912f061e08bc095770eec55d4bcf877e2f3a253c3bf094d29d621e8a74957f0efc55f4b63877e2d8a55ec60915792a1e41588a894f31e4c45449ff850e2a1a4a0c9ff128126a62a489a88feb0a243fa49bb8c6e29e22a6c54d137531162b18c44987f158c61f4b5b850e2d6a235c61d08d52b8627b8ae08ebb01d43ae4b09889e31ea459cb0911652a463178a90954313f45504ab38f5e2aca556c7c71559303631a8c0c8fdf0ed43f74773804e1dca1a8c02706a10d3e013834e9927051c0a08059023e1cb2399c63b0be2070c4df856b0e6532463228a0b0b0a0c4c3744c8f85e20bdc15c81910d2d31f6416800b18f932362fa8aa29917188c2f84c89980203ba643c211056132161a183d30aa20d5a641c3d306ad32062cc8c4a98ff03bc0844c7d905a0054009872c98f717dc2074c79875e0f82615c5a90ca129e609482890022001c1cc8a7918560ac263bc55106862e5263ac091011e17925cacb95084930f62b1832f188a30f428d4c2185063082639c9d50bc52d8e24f849d16c527fe2b189fe98e318443274c6f8ac6144a5bfc55f16fd31b631485a50c9531ae2cc884e869b009c1a64c69982e01140fb4c67893e2e9a632c301060609ec5fd4c6389fe079429e4c618626145a62fc3d509a5317608f81449363153427589b098b730245eb4c5987aa0d7a62bc31710e5315624f89050bda1082629c699087d3146309865a8aef16fc1008576989f013c09e4c4d8cde19b40b884be98930cdc6244c4b891a1912624c957188f18042094c45807a0cbc1ba4c4383a221da620c599127d172e16285cb0cb930fe01e81fa987b0ec41f14c3b8b0a24fa61cc5bd0a7d30de3f0826f0f6530d63ef826f0f6130ce3f3826f0f7130c63f2826f0f6d30be1a58376985b0b345694c2b84b2086a614cb0d0d56128c32f4c2787920f1c3364c25970e108a611c4eb0a9214b2610c04103f5307e0c882ef0532070411f887886cf14f41b38544983b114420a4c1b8882103a60cc4b10c6219c260bc1f3013e07da60ac0cf1827032c3bd4c118c262762555c7951555303e161865e92c305844b045438c1a15841a58542981b18b431b8b1284bb096412e81ce964318c43058b2094270f141e383c90c16284c21f499b876e266a605c0150026002c1cd828b1609302630a858d0c7d2f7623e849d09a12d2e38786ad0c3617c259dc3d3099d2abe2768b3a8b3f17f420944ef8b3e1f4c5ee87cd1812121c245847d09de1efc3e280c703aa074c34988770f4a1c3c55784ed0cf61f542e0861b1695302660584ef0f7e15542cf87d317ba1f3428181d503a6031c3d2868d04fa2abc33d87d51812147427585c50a5a07640f981f100861592604c7030fa2302401480430f860f4c267835d093e0d22604c7c503e207ec0ec8561051e1f0c58681871331167e5ee87cd091a1f1432286410c2e16342cf81d3018e1fb2282c6090a092f763e28c090fa6074c0638877110a16742c6870f090312045ee4c099812302e065876e981313bc3df88d903aa1e9246cc27d11b1301e2c28650951b11f424e84ce92a7279c37d831c8a0b174c16f866e89df14140e984ef01961dbc0218451180e254c5464c078f8a0b0415f80c710ee1a5c602c185174930060858163020d2ff636e869691d7022c1af4751848a090429644ef83a61f0c3e284ef018e21dc346875105e605dc0c2826b0d551d4612187c5058209cc34b44ef89de1f4c0ea81d30f8a031c43b82f7110a04dc2c68bdd0fd913be2ac899f0f9a074c27787c505ee06040c2876f05e2033c3e4844f018e2a6c20a887706262b6428687d50b0a19e43244505819e1f22277c4ef0a0a1d443e18559018e032c284868d0d3e0d7c016818511d51d4627587d10ac21d425d0c04303f51d4628284eb09da155460087390196141c3b785e10bd2010c12282650b9a2e840fa45058a0a0f2c27587d109d2033c06581d50f921dbc3d28bfd0f8611442b0804306f60c94196840f0ac21f1c3a8860507ee0fd446a8aad03ca291a5fec0cf0f92032c3b78c010a0e1ce427684eb0f8a0f4c1eb87cd089e10545fe82f10bc62b6412885cc97fb09ac5fe4bff83a62ffa600c4ef018e21da5fec31317fa1f342ac87c5180205dc2ef82f30a1a2f3415a815902ba0b1c2f787d308461f543e586790c4e2452600c0930626156460086aa9807074c43b4c018bbe14340e18bff818e))) (q (q (ReplayFast.packedGroup 6 0x8741e28081078e0e2460682ad0c0a0a24075843e853b087441483c5072202041e183c70aea10dc21f83fb07e604b466c845a839707641e2808301020f1c1e481e90eaa00440e580eb087e17f433b82ab19d220b210ec7210e661f742d98619043a1de431f81a50b0a16643d7827d151608d40a082b503fa043414e45b38e42238c40a8681105a1ccc3ee863901020e4c1c487c719fa325c16e85f916d629dc3ad81a50ffa16cc17f8a8b03de16e446f475b8d0220b43e387210e661f7467e85f914ee0e2464b82dd16d61fc42d9c7330fba18e43ad808100f20e4c1c488210b6607543d7827d19e11fc6340882d0c1617dc50988e3102a18e43ad808100f20e4c1c48a570fe216e4374832b08b2103a52bc681105a182c2fb8a1311c620541e283c3188a0cdc22c8410843b284c40e87330fba0ee40418393052a18645e286410c7e122423d85850b32275c3d7827d046a08740de8a3f818621c2390ca13103a238c40a8681105a1ccc3ee80790f2a12344ed8cfd0bee19142c2859908261ebc3f787209427238c40a8681105a1ccc3ee867d14261de4227843c94271a0441683c7079219cc15a89b3052220640698a1291c71a0441687330fba318451f8681105a1ccc3ee80810be6182c47187c705ba03343bc8a6f034a2dac0778104947f1004340882d0e661f7452b88e30f8e33f451f860b0cfa115a630c8e319f92fd61e283c91a29238e30c88e30f2a1904340882d0e661f741e183c7090a207433e8cd694af1a0441687330fba2fd4410859118c220943048cfd0c32288452b881c98c32fd441085910a9a200c2298baf10392fd65fa881d090a1004340882d0e661f744708cfd0bea182c40c8455132a158c6304bf58d0220b439987dd14af19f468b46818e661f7431c83c507860f1c1e486531a121a045fa8a570366344426f844908a620644018d13104a13dc2af853b178e07641498c8d01a6292252bcd1114ae205268ac4f70abe14ea688cbf51a2a0dc44018d11104a344c486881886e30f141e1856306e134565fa86530c7234243408441089a20644018d131a29346613e81929a2f0f0c1e381b309c5342668480cf0f2a346468b87789a33342430987330fba0f0c1e381a509c61c5440e4d17819a342640a8d0910320fcc2078d091032346430688250c26296415a85c50a9e1ccc3ee84410886207440183d31a2e179a68cc3f30e661f741e28083010201e41c983c7112e10fc222844301a615d4075800700220114495829105261f1c15a81d9055207c413e821a9a2f09941804d159a222092684c6131a2a20946848d118c260f141e484f70abe344429d4d159a26200c2e2861307860f1c5a9881d089a1372689c5c50a9e184c1a18c770a620a3452c4d11912a237a687c63f0b2e343614d82f1029619042328b069a1701140f84d0992c62082683c08906bd34161a18420961318644b147338e6620b41618b0899bb11ec4fd4b098e6620b43098a59104a24fc147859103b22c244104bf597da2082584c55f178d27be0ba839107260e2409b89ef15551cce399826b04e609941dc8c910582337454a86ab0d2e1824305881d104a20642a78bf5052606fc3468bcb01921de4584881497eb2094041828d015a036c5fa868d0ef2200c0de81d3008607a445d882099230ee41798291051e02b40a68879837e21e2399c2ed0c720ee41e383c905e20bdc15a82bf0582337433986090c161a1c4128819098a153c68287791a0e02442f48b090b2e164440a882101920f9c648847f0e65341e5e283b90d661abc3688195090204dc5ec89d69a0b0ee40c58d0381e634065e581bf052533fe02c81448927165c249864499fb0e4c1c88389155a0f1c1e48c9705ba19da4e3c3c5078e0f244e34cfb878e0f2415a82cd19a220b245cc8b9102933e624f8934839b0f141e481cd0392151267bc059028d33d62f68ae699e718b43274cdd878e0e241e48cdc99df18b431387c719de20b2678c23b00b21fc2677c3b9183f2bc415e861f05360bc417980af183d2f4e1368bd299db06443594ceb8eb6020403c87f1046933a666287c699cf10742974ce5878a0f1c3068ce3888a225a5f2c60b17c910f60d9843c99c302b41494cdf84da22a266ec2b5056e325c33b4cdb8e1a099c13686aa86e30cac1b84a3f878e0f2451f4cd581aa0a4a4e3c60d138d333e300843e94c31f744128ccf0fba083413e8a61046a16b44104ccf8f5e0f241e38cd3105a0f0c66c8cd50c5a27546674cd98cfe335e0d684e299ab1ebc0ea882099a70b74668c67b0ce5333e40e854f19a1309e3ee8ccf104218b4613882d0a9e193c32685850b5a19fc3d7881d19a317141dc82870bc61784132827104d20f441e98b9b10060ad42b182ab039207ca667ca6103aa1eba613c67b184d2986275854f0fba0ee43168287043e0834489827d14ee0ad411a882d0b0a171414888690cc2178c2f0815b14c133361378950970b2e144678c6493ff0f4c2f049f7906603343c049f193ee197a488c2550bad2336064868c8fff279c34e469b83ca27c212ec20d001e0024488825d13fe0aa402e811b001e1a6c4f946ef8c5a193212ec00f04ba1ffc4668253028605a43774cc98b4e332212ec20d001e0024488828700ba014c12e47ff841a003c0048911050e27cc54e805d04bb005428087ff04ba) (ReplayFast.packedGroup 6 0xad410e882907720f1c1e4826f04d61ebc2d6864d10421a1433b85f70582074c5e5840f08a21de214ec36f01fe072c03c87dd043a20a41e183c7089a0a721c9c21d1052189c316882d057a1f1a1c4c8e9081d0dbe07f82b500f21f7410e8829078e0f241b782c3105a19e4339436f83960874414880301fe0ad403c87dd078e0f2440e8cef0c9a1a141b78677103217dc3048413104a0c4c642429d89ba19e41c941cb80f21f7410e838903961f1c606829d103203fc15a836f07270b0c416439197960dd61398b3286df0f1c1e48a3c81ff01e407f87dc853b08741c4881503961f1c60680790fba20a41f3829d019e1e541b7840910b21ebc57b88210aaa08744148389181a2bdc41082f105e609940ba89ef028e016438c8ceb0d3616144c9882486df033c3ca80cd0ef208741c481cb0f8e303403c87dd05e209bc3d780790fba0874414836f15ee20821b7c29101c2034c18983c507720f0c18c880300860dd44938561103a20944a4819104e60bd214ec29d10290bae2ad85e8853b072c3e382b5043a0e2460680cf0f2a2dac06480790fba20a41dc83c707920a7441686730cee19e430482bf05822074412854f05f21aac175868c85f306445d242eb878a0f0c0de81bf09e6074c38c852f10420d0c6228802853b01e416187dc839b187c14d41cb80f21f7415b80ff85e209cc1358c9080f308744148079105a031631380838cf61932040c3d9161501e603c80830102194c1758079018a206415a821d07123034148828f01a607644e388250a9e171452c81df03ba19842f584670c36056c07f80d3138e20942e283c7078a10dc1c481f103e60dbc2b281cb0892111401c881d06762aec49085850a321ba466741cb900600a41dc877901aa2e0443883d713ae17841d4835e81ff0874414826505f222642f140c5843a20a404080790ca6020c17580c50cfe0a72062c079056a0874414881d120a127c4a586110bd617b430d861d104a108c06f828f03b22f1c2a3855f0ac2208440189d5077214340e98c5680f3087441480790bee072c41680ff0ef2031433f81cd1032183c06d829303b22f1c2b085b2839b03fc3bc8079039620b430688250a9e087441480c50cfe20742f985f70c9e161449083d3100627340668814818b17cc10e80c481ff072c07f882c8397087441483c70792334207fc079043a20a41e183c701fe1f1c67d86810c3e24ac56981d90cbe034c41289c71032127c40e8cd90cfe10f43ca844f0e6503fe2f985f905da08744148391010602041c982ab055a03fc5b4821b002204b40d28a6105fe2f1c30681ef01de040207fc21d10520e440408a8b11b205d40d2881d0f2a04b405b80ff1032127c5d384d11006121c02188b881ff0f141e38437088a112c40a880301d7121c4cc4079843a0f140418393078e0e241e481cb01fe1f1c67e8c0d105a01e407581cd055a0aa43018605050e151421f821b104a1fc440c41cd843a0e246068391010207341558287051204b438c81a51491073610e882901060e4c3ad881911c62f1c2b081cd1006086c54588d902ea319c40e48e3843a20a41768391010602041c988250fe2086c0088a6102591fc62e2821d10522a2c46c8175034a20743ca894b093e2d4c5ee82d505a6134c30d8aba8eb7087441482ed078a0e44041808107260f1c21f89c707f620940968c27034a2a2c10d40eb843a20a41c48c0d05da0e44041808107260f0c1e380eb153e02dc0968cd9034a207454582ff04ca1d6c155821b039a29823adc3c5078e0f2430186050a8a10d4412844b0a9e171440183d30bcd03ae10e8389181a0f14041808107260f1c15682a90c0a0a1c5af8435043603f45454079843a03fc3e38389181a020403c857501d602e4156407981fe33f4416821d10521f1c1c48c0d03960f141e48079104a271c5e385450ac218042d9867f0c9916ce40c8779103a116424f8a69081e205203cc1cb01fe1f1c67e882d0eb6171414981dd00f220642d9881d093e30922d9c0ff043a20a43e3867f0ddd0a7610e8389181a0316326882880f31de4176821d10520f1403c83c7082e16cc21b843f053a0fec1f98353088e205461380c50e3230f443888210e120d145d9475b8ef20bb410e8829078a01e41e380db01aa20642d98437087e271c14e83fb104a0d4c22385c5184e1c6461e88211766308c1a281dd03db21c438440ff8396087441483c5078e0f2467d80ff0ef226cc148881901a610fc4e385fd104a19dc569882c81ff08744148cfb03960a44069821d105233ec1e283c903da03fc18182ff0cf607bc416853f15a6209207fc0431006156c01480d3078a0f1c0ba81b301fe207421b83d3174e26b440c4721834a2a2a0f6c21d105233ec1e383c90202041c0d981a5103a1e54067881503e2111417e88190ce62b5441641cb83b2072c34087c68397072c1c981ed16d22a2c0d287950eaa0764147872119ca1cce067881483db08741c48c0d078a0e44041808107920aa41558603050e0a240f4812d0a7606940f647219032087441483c9078e334c41682d305aa0bb41dc83930eaa2da45fa821f151623644108175034a20742aa8795093e2f7426983d915761bac57241cb83b21de434087c70396287c40c41cb878a0f1c1e481cb0b6615d414e843f0ac218045354681843a20a467d828e8b67)) (q (ReplayFast.packedGroup 6 0x349419c827713451c1e2258417058635640678b67173e034c0ec893b0e0e307c4944707973e2d9c10f80f1019206fc161893b0e0e000c2ac86d903ad24ee1e083bf0cc124a63c887c304ba0ba4661871d007233dc4948d248e0f0b0c38384a302fe2e9a383c0e30d7e1b0c360868d0e0e076c0ee83490d2e24ec4e44d858d0a19426acc0f11ab21f7c3d882c316ce21f405681d112bd35660788d85199a361c22a87e11ab22ce60ea87e49237127c1478661167214a448d4d59893e24d407080cf18aa1f6c2b18b39059a0b4c3df8d591a2d2ce624f828f0cc22ce429487e69b0f361c6c4c2cd1a4e1efa6c3c291082e03c406481d10d261b0c0718af1168e35643df4d858f4e1eb460f8d270f49360e6c0808481fb03f46928d8184ee32aa5e9c68d17a61aaa6bfcce505e2099c13686ab03a223326bec49f167527c64f8829096fb2df432f468184ba18142fe83f507ee0c3c15586810422002a6bdc62d0c0a0fd41fb8d6d0422193c2d88aaa9adb0aac6b682b09af32acc56e87b69aef13fc14388a2981f127c1618c0f0c36187414788670cc2134c1278aba9aeb0a445be89ea9a3b184c16189fb1a3a303a6a7c5c51a9d35ce5e08b990cb935c6330865f0b922bf45cc4d6f87ce0fac0714d6d82d204b26b5c0e9086d21ee144887a96730a3c62a8b390cc10ba63168289023e2dac158820905d205026b4c289023e321c0094d678c5a2bda6acc4851ab13596120828e9ac7093c1474ced82fe33b26b0ccd71abf2b742fe862b1abb271c2094d5b803a0cf26accd270fd1345e2688d17099d325e14480e7192d07b60f6834685d305941744d57824605026aac091147134d60478d3496c3315448283bd068e186c30e8b610e06120c3864d538f6e0c643d546558be219542964d51823e2dac2fe80c098a70fec62980c0992f0fec64b4be797ce1aaa075c18901d5353e29685eb15cd35362de87729a9716ec3a44d499a4620ba6a3c021020d351640b8c1f0f95350e35c80d09a830f942104d3f812e018269eca9b19ad34ee0ac84229a731fa462087a687ff11cc1ff435587ce0d544ca4d158236345269bc29d10c222a269ac09309a534ce196801e9a6316ec3f44d2f981a1f1a696c3ef015a1092694c1bf0a5d129e2538ae69a4b34946944d2b837e2a5a690c0391a4134a60cb808499eb33d421147f3861e1fca693c62d19ad349601f81a30201348e2dd88409a430404605c1971815347e2e286609a3b13241794d1b996213442678af51a2f024451d4d15832e04f2689c4a1084d34460448a389a130d0c3c84cfd8f32033c4174cfb8be6335a678c26d05ed28a6006811f14520212677c2f3031233643cb4c5f830e317a675c177030a1a5a674c4d1053a11e43864ce5858e2dca62ac49f17452b0e1de8ac296c3127c4828c55132a133c30d861d068e0e7c5b04cd98b761e8266bc6850c99334e02c874c99a3016c0a34ccf8c5a192a665c3f51935332619a801e992f047c0604c9186b624cc016405580aa051a612c00b002a3092633c0330346040a632c337082131862ae834b064e0dda519c62f1465311631884b70ced30f63198b6a98730cdc28c4c2f807e042255ec1af033a02121c9c55f08960d2c021896d157a0ddc0f280e70725309e222890c984b004c3a34c23820a042c074803f01091d6e15f875a9817068c0424bfb8016004c00a8730952308445484bf58f6a16a44f74be58ba61dca0e4c1c90b052f1e2d68518970b18c44e348f591ea17925c0c2b50b7a12643394b5f8abe250259cc1d9068230e251ec44714791dce2a287730a792c2e2ad835695cb173c27e854493ff16f42ad89fe9573034c55c4ad58b4a1462537c62f1501298620783630825295e1d38356949b156c2aa880a949305040a28163013206ea4bcc3f312f128f61a58be49427002c00980150e8527be009800b002a005a4e6c013002a1d024e3c33706620e6c4d7c013002a0c2a4d6c013002a002c3a049938b56229a4b0c3310b5e146a4a5c32d0829249e00a871c9233008c013843a91f725fc32648f982b203ea479c31306bd23a605e847691c712645d348d9866e1cea469c289002d233e39784ac9197135422f84ac9173261454d883887870fcc1e1407980f22e1204fc079013d226603c88ca912301e4665488380f2332212ec07904b921b603c8960905b01e4632482980f2302a412c07917f5002e03c800a802701e4009482180f2293240ec079135d09e603c8278903301e4469401580f2005240ac0791231200e03c88f88fe301e444847dd80f2220a3e3c07911e51ebe03c88fa8f2b01e4467408580f202123bcc07910d91d6e13582f08e6700f41948c2e8e3316a463e4681866610522d9c1d30fd911be13281fa887b13dc56e8ad08793028405381f8878f11bc30343c38886217a1dcc3f919350e4e197830a86e30cac20a436f907a16b43d9429d89a20e84269421d857a0bca0e5c61f167103fe2a8834301b62e5203cc1cb06de0dc403c87dd01fe0e4c10e8829053a193a1b8c54f0aaa20944ad8820853b161414e881d06de0d4c07f821d1052072c20080790fba251c1e185e30bd209441e883b910420dc42d684510f5e1de41e2c18f130d0ee62c287dd07260ad410e882907720f1c1e4864d0d0a19dc30482c1104a1aac27586fd063a14321e1c7dd0726) (ReplayFast.packedGroup 6 0x2c7a6b4c2991abb07140f044a98e5e12a26accd690c6a004a6a6c14d0231352e01f810a9a9309bc5c64d4581220652508c453142134f6045835c9a730f9c6824d2b88fe1902693c1a7021534960c586aa95db3314576865c9493047c5248c5d018201742fe83fd1ad1348e32982ed08021c1a68ec22f05510cee00e833a9a370d641af855306912e26326862d1711345e31b812314fe0ab2683c24d0a591c1e3838cff809a1a3e34787de99fb16c455a4cfb8b56193a677cbf301f5337e1f885f08bbb197417885dd127d336e37f831c8ec318b412e876113de35a44a18059072d32ae2d48211046931ee24183d109a931562d8864e8e0f315463d8707106131ee62a804d18f603343bf4c7b952616ec3c24c678d1a1a7c0174c55809a2c6c607c77f17a703344184b1b952601343bb8acb983e349c3b74a9385862202292c61d093a197a035cb7519b62f52026cacb00d61fac2928857109601344288a93091211ec4158b7518122c1c5ea4a93809a2144425882b16ea19043228c090232185c2ce8a92809b212c415804d091a122423d87a316ea046415a82bf056e1f5456a87bd16362e7e2fe86370c6a357256acb7517de337c5ea404d90562dd447086410c8a1f5430886150c2e2b543de8119056a0afc58d87a30312031c02682f6963709745b5872d00720cdc58d4119852202b408c4ad5844e16845ea4acb80d6212c29288390fd6215c242882b01921c545058b750c8a185430b83a902322a4e3868bd5057e0bbc48d86aa827304e4503452580d6149441c87eb15260adc69387d4952720ac565890d15252b2e41584451527210c148886701be0462292c06b0fd6212c4158985019e1e8c5ba80c902320ad415f82b70faa2dac2e587bd04ba149439649eb80860ca400f45cb83a22f4a08cc2f105e60a3c04781188a4b01644a182e918fa16c46c241398e060d1a035c13900d62b5442487e315961494423861305861d8414889eb01a6172c41d841b0be213a463d8b9e8b970fcc4728d748a4b206c30982c30a4a0a444f585cb08362a4a5cfc2c3173e19740ec8d4c8a4b0b0c2f88525173d2ffe0bb80fc975317145d44b3d83ca07d256ac06b0fc604e45658d3d02712b2e161844510760a445cf80df01c20bc41798241011e34aa494c26f159521e6422822589f22b5209cc06b0fc620c4161881b01e20a445cf82f105e60904047814d019e28e2035c06b027208943f486130ea61f6c0788879181e127c608878d1456346c15a82cd091211ec3df8a9b082a24a4195832d0fca2ffc12e8b6b061524a63f48a2b059a1efc16a82b50c26127c6588b5318221e3420b87d9069a24a43f38d390d362cf2607c879121a1f825ffc1d50f4d21e63f486130ea61f6c078844508a230443f087d9069a1e3424f8d1b14563144658848908f60ad416682d512521efc69c825d10f2104c59ec7e70b7a1f6c1898b3d0fca15645318abb11522d8668384d2967b0cdc2af84f70e8a14ec2f98b6a90f30fdc205830f00722c6a112c1391b1204e411287e1093e0a3c482866103b217b42de8421068214a43f3853f0ac221e43ec4a638ab224e243cc139044a1f843ed806b080203c46c488789253154c1a1842708420a3459e4879893e0a3c1488661037e037c070824f12be1a3462f86aa844b309c035405f8b5208444a1823504fe017a09cc2c3173e2d9c49d8ce505e60bc405681910233090443c40fd97fe1aaa026c4d501261abc35486cb0d4a046409c83a5044a0132035c06b01fa1f7c383cd1d106d03f60358d3101fa1c1c5b08d228e0f31541618cef0b76303c5b3876714c6034c49440fd819e34c466c8c550e0e303c531800500b203f4633470788aa0d4c3838d4898cf336462a8c0f19ee298a607c5bb181d315616185bb104e35fc3dd4c0f904e307c3e94a63992e09746a545578aae16541e98aa48673155c28642e9824633fa035c33900d61f7c53182c310260a446078c1f01a606243e4879710b21ec41748c5494c720bc161881301e2307c3e48b6710fa034c3cb8c9718aa1ec40568a6298ab09743a68005125300e402c8c67020605d40cb82f5010a0994655406b9252362403549a78a96269a035c7db01e20a3c148806b093e033c62a890501c21984294861b049e345c5668cc38dc230a60df81e080d70a4414780f1037e1f6c064806a94c70bc45ba826d04ce298c071492985860ce45b3893b01a624a46bf8b611a8a1ecc67e825d05d21d0c01c80590206250c0a2817502460bd4005826513452d86161893b093e303c43381911ae124a6161833919f6335c2fe861113e1246e04984d48e0f0b0c24f8b6118aa1984294828e8673356438387df10260b0c60f87c916ce2e7c43e80d303b21e5c12e82e90e9a00e402c8d67003e250c19c844b12520ca460787f702ea355a19cc03900b2007c002833919ed1c1e6ac8707185211543f08043019e31543c6891b059a1efc12e82e90e8a016467f801f1286048c1948ab498531f6c078841708961f6466187e50ab20c640e980c900061a3403586df05220a4c1698b0d03c20f54499835f0a52022c2f3406b90e21a4c34686c301c601ac0328b471852186c5664cc38b5a3612383c70708aa35645cf81d9058624ec1a98929181e2d844338191129124a60218cfd1a8a0974174874300b2007c1b681f68673)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c00a800b00260c2c187840c9c93231c2078e478bee3672722c5fd0c5618a42098a7b00160cf25bec2cd16f9390e2d785a71569390630c85f09c7f00ac0c680fa99fb16a467e4e3d82d60ab25c0c0db13662e545c084269b5f18d46d74e3b8c2a163431e4e398c660aac6f1866e9c6f18d43034d4d85861ddc6a64e35893e109a719c33713b934460a78d109c63097402e805300b21e543f987f5195220820abc2d10536055c32f4e2f8bc617a42e38d549c5b089c2f34e2b97de38a632284890e1d36b62df8dac9c4f120417882f302ee2c1a712c795149d388e4128209197d388662385189b5311340d68da89c3f25fc31387069c3b0e341cc85b69c370f9c49a842101be07b270cc423084203845614e178cb619841218b989113063c2468b0f0486120432286411112135458083a30c2a057404988a89c2318b4315812e991332240834d478046351a5f2c1e717c92e16313864e94df104c5378b850c0d377e6048bef0f6d34363a0854b0e6133c61fa863108ed30de30c8d0c95530b2c539c15b052123e61a185530a5d23d60a788f8917f0f3c1eb8d728dc70eb411441b7836e1b8c3d980db0f5a194c6788b19098a0dd43ad8bc50d5e1cac539863f0c82165c70c8b228dc706dc3298aa9098a30da0dbc205036e0bb4371868707e612cc22088bf01a623d2680c3a70a1923d63d6837516321d6c68046e3840a06dc1768687088212cc305898702ea166431f861109be0f2c42c82b505de23d20dbc1b70dc61eec1e288488dc706dc32986e319e32aa43d68e110f692aa658c8919152a33c45544b1985822c62678c18f1602385a554c83b01b6386a54ac18b19e11b8e0db860b0dc62aa415f83c5152a261a554c91911020bcc54ac81b1c0e2c7a371c7b50f5a220458782b5056e2a543d28d350c662aa20dbc1b7104e1eec6ef86e31081377e42c82b5056e377c48a41b7840a06dc70e87ad0f660e4606d89b305260afc16081bf072138762628653186f261c0bd818b1c3a0bb461b88171a49387606d89191c37386c1de83bf084d386e35786b30e5629cc320863f1b6238661f6845f084529ce2f686170956108a48cc2bf0ef3099c17841b7836e1de415a82b7122a18cc3d2477985e605d453941b781e20bb422084b307e6182c48c85990c7e184453981b7122a19b41308778836f110425983f3117e29cc26e8163036d34963ad885905ee0b040c58be08dc7381c4d982bf163e261a102c0cd106e1ec440982ed186a25ac4c3817b10b20afc69286e30409385e0c782f704da2a544404a4985122922699c0591a65385602c801f151208441194a0f8b4e283a709c48d133138460c78d499a920bca6c2c591106529ce2208a729a6700f46994c17982e36140f94e0f938e14624dbc9b7174d06de05281b69c1b1c3c30b8bd69c170ae45f04e0987421c42703c0c3188538160df86889a932c3c599c2f9152908165f785990c8a18fc59983ad045207041024b5788822d5a635c26f1a9231ac2f14099828a02640a04e03806a007a700c24105e137fe3da8dfd83aa21126d9c3f9096e36ca6fdc16505cd37e60ad84aa9bef18cc15586710ce618246f14df5930a193a6f9c8e70b5623c26f8c54f0a5937be1de83bf174537b64a1800a9bd70adc3e64de987b213526f3c5e709a616f45284de58cf21bba65ecd911979378e2c0825b0ba936761cd80131b390ee625b83b89bc319e43264ddf8c4e18cc3e94ddd9a5621ca599c6170c2a2cca6e6cdcd0be1376e40b88a89bb316645d74dd7877a37565d1881696672c1c59988a89ba7063c58048af88e222ba6e8c48f1b9d012e02582289b9f16843224dcd838e0a4a6e5c48f0636282a5ecc48f17b134ae30b8d2a9b932bcc309882683ff07fc4974dc783c6073a643c635190d34be0a2814100ba014c6974d5998ba01746ac433b876a0cea6e2c2c31a99370e00081e09b83003400287469b7f2fb441b4dbd851e0a440ef81dd137931be2c28c6e9b771ee412e8d590e8136e66bb88a31b6f0a241864db583a221c46d84db3887e15d423b4db18b42163c4eb4a818c6a2a026d7c637138d36b6278852a96fb187c5be892a9b570fb42114da99ab6051a6d3c45f07da10826d2c26b163d368e19b84148fff00b40e987fe9b430fd44e384149b3f2244327459d8b3a14321ffc11f0e8102fe05f83fe9b3b002c00a8b049b2b36543d24d91858624ec6a647938f261e2c30f8d909b37355c6c64d99829a0a426b4c61f1ad233126cbc15305212b6e2c28ada91df157c4774d958a8e153c2aa87d111de1f3a6c9c76513d202126c8caef0cbe35c617982f1011e35c265bc619196d15de2c58576938715844e148b98c4e22e269bcb011a6d35ce49d8d728bb717042ed4ce9960233a26aac3bb1aa9017e1c7805e9927097464945778c4215da690c0051a4135461448d509387112c4e14b5f89ee2d7a399c5610e6528460d88a10972311445c84d8f8c5a0ab2521c1af148531163058c44946718245194ae58c122b926adc3b51ab523be27b88ee9b1b35e467d87b69b171e7457b8788830b061417b4d8985e603cc1484d878bba0b0c4138d4d96ce35341794d8584ee02122eec2c30c2617726bfc515154616bc2d3800a9a4b05ec6924bff85e20bcc139826b17fd35d62d58ab2924f004c00589269ae3054451c4b1f82f6) (ReplayFast.packedGroup 6 0x16543dc8cf30ca20e2432786850bfe17f42f98e790c56104c02e8325028e05141a781a5033204bc4bb8c5308b11d064118b410a1a07540e985eb0bde1ee406b83d306be17a42f0808b048a2afc5d3865f15ea0bbc37540d78ca6131440689cf107e127c48280d7056a1e0c390804c8e0f0694021844b021507360b3884d10fa214c09b879f08021d0426286530e0e03343c181a50282051c086884d03aa1ee402c805d0e4239b415a81cd0fa121f624289c48e8321544c2808302ce03343c18855109a075409b879f0eca1ee448f8e72826f04dc067883485d7300c34b41379d32309c41f82eb08a204dc40644f587a62a346be849f0916134c62f81791782385c2f341379046059c42684f50fce0f4c1688853018a21546be849f026e134a27ac189133e0be45d3826b094203f2175c167109a0b444298a9b118e07543dc864f0b5216c44d642d18b22312a0b3c2eb10a60b443cf816713b61f420b3c2eb10a60b443cf887d02ce20d43b28b9f09ea104c19b83310fea276464086131cee1ee442a8a771192244c1088e7e89eb1e7c300860507ea0fdc64087b91ada08444d689c719410b4643e82eb10a6059c41a850310460b441958c1d0ff6104c3c183e50bfa13d43e887410f7216647038e811c551d063b283ff035220943ca8209055513d64708619091211ec5e285f1070e070c27a42d190fa0bb4175885302ce20d428184c510461d944068a1907a626343dc87410fa2238430c848908f62f145eb89d70e1a1bfc38286f106460d7c1ab834905a208f44128141021a0a6c124829e85a31cdc5e28b150bce173451582d10cb22fcc3554b15811609d24c6c5990bd2178413488919d022f1449f864509121c3458a47418eca38c462e83ff04ba0694719874090fb0bac4298167106a208c3b287e711220cdc1958331101a3a6c10f82f9178a21f415a898d0fa21fd44e6879f195236ea4e6c1891c25263615d82b917ce238243ec7e702ce20d4448832b1d360bac429882310fa0bcc687879f02ea0ffc3e8489182ce20d417588531122131434384130c0217dc1fa83f311ae203450c89dd07a6013462685bd139a178246bc56311ad0bae0b3883505d61f9c4c68415082618045e387b91d360f142288782931b0bac0b38835131a0cac57b8e9b8fce286440683d3098a208c3dc8c3310b20f1455289870bce09443c1858b19da013439f86530b990bae0b38835131a2bdc3dc82eb0f3e031442a8add13aa33ec72689ad198e2574086812306561f444068a190c3e0f4c14f82210bd10bae0b38835131a2b7432785ab135a2574195880d05d63a660658782931b17f44c68e789d2f3934738c123198d167e56e8cc115ee271c2cf416782ce360e066878282cf033c3cf84c510461d940b387e7009a03245ba875b0b9639c43dc87d1123f27a468b8d151b05059e067879f0eca069448f810101a60a4415a814105fe059c44c491f819e1e7c0d28029008600e401f880d14320f4c1af8313028e3a5c429891f1cf22bdc030491f8b56247a74bc2ed1d2b208c3b28d1901921ee46e8cc431ba13a4e0f0828e9d232e9c747c14f1b313a36184830305021e52745c45106e10ffe12e814119ee0ffa744c11b1b1d3a1e01c81fa9d0b20947118209027608da741c4511185345e3dc876500b2014c02e8dbb102a345a351c6a30e7d3a0630b847b0c7939fe3fc89ac915b187c4564e7d98822152656c5f5195939ee3268e798c5618a44d64e778c32184c3e882dd10a939d613d83009113222443e4e738fa21f9c4118e71856e39be5ba811897fb208c0a5c619056e2674179828f0532052c120808f17fa3572736c1231b7539ae33e88550c2606b40a0810d028e0bb43b28193106a38c43e88e69859a0a6a733ce230285224630885fb11221f446d7863f139b161428c489191220cc42cf489191222154308863f0b32393a448c6310c5e26b2237c7e70c9e11bc40684511296224c3a08451118e1054448832b0f720754426446f8b0a156c1e98aa50f7216a42d882eb939a39341a9800b12ba231c00d844f108e15941e9846f05d5393656e833712ba002a4e6c9cd06a61d94426833d12ba104c2fe83f7061e367c0ea87b8939b2b744e6895d0c56231c189864f089e144442383d30ab60bac13281fb00520d7a175c62b0c9e16141754e0b881a2c7411283f51c9938262cc8bc50c7e19142f48617099a38226d2c8831639343e30c8d0e95b32154411862706ea2bdc3dc8859078a261c423817b0cf21bbc70587d086732b641798da505e107b62c8833881af108c21080d703d92e062a98343170139961928c1c93970cac4e54ddd81923772731c4030be13986021856103ed397e30c88e1181218fc1d587111cbb141c72dc4610be137465f78dd11a561c3a4aac3f9086a255425b804c934b11c44d24e598c3e17c272bc3fb01ce10ea72ac309060206bc3ca459d87de0fb45ae8c570b39394e2c285149ca3048c0a28d2f00b229fa724c67b0ddd038e149828f02b2038a167c2cf1c91393e16782cd1c9324ac662892f0cba02b40df8ab68fbb1f7453a4e278eb6124c0c282c11c4d06165e28481092622a45838184935f0cb419289ae96ab18bc5aa498b889a22e46f0844d131622e4327498b889a105420788b9064a1814724832b0b52262a726c5ab1c9533f667e87a69c97)) (q (ReplayFast.packedGroup 6 0x1cb40c784c90ea60b5c06288e10ecd0db64d980db052609341f7800f000a003400b8353084e0db40ee863d151e319c47a463d831a33ba1b6c24d06a60d1c661870886cf32541b684128373036c24f8e35084617b41498b530a5216f43b28561192904de06d80250bf617cc30881b9026e1da45a98e350b7a0d9c04f8529052504de2fe863107360c9420940d7801e001400680171a8e370409b80d70c2218f445c86410ecd18f601385fd004617cc21d875f00fa01ec039849f14d22a6c45a41b9801e0014006862f0c6a1da45a787c081af04dc0078d471b8200140068017004e008c06b875f086e1264268817503061cec31e860b037118f6013800f000a008c00688a50f3d06e634c814081af04dc0078d471b820014006801701b6035c0c780fb09aa023406d818f01f6219c3ac89b3057e266444640d7801e351c6e080db026e001400680170ea626cc149824d0fa21cb40dc809f03ba03143b388e101ae0fbc31e815d02fa134231ec2d710ee1bca06bc0db052607744d9824d0846128406b41b9801e001400680171a8e370409b87530fa21cb44d980db0526093415a87590c1206e42f684230932128424d86710cf61d9c470861512ca2aec0c684d48373003c002800d002e351c6e081370fa21cb420b807300fa01ec0dc88b513660ad43048027004a2b9446384bf073619c433d87670c7a16443b1833108291f464d980db0526093424f82d5099e108c2f683ed16a6170455d44c7918e04b20dcc00f1a8e03346e04137801e351c6e08005001a005c09b875f098e1f440dc85f7081e1e7a3e8c9b30ebd131e0078005001a2a6c3a6848514d21d9c24f89848373003c002800d1a8e37040dc88c70f3d06e600780051a8e370403981b9098e1f440a3864f0fcf0edc1cd85a900c11f460078005001a032c39d44c7801e001400680171a8e370409b875f01b601ec25f81b90fa20ad426387668fa30ad403d800f000a00343e0812f056e24ac3a9872d0ce219ec3b389db02821cea0dcc00f1a8e370409b807b097e0ad4002800d002e1d7c06d807d00e61d640ba81bb037203ec3e887c1025e24ac149872d0ce219ec3b38145090a122423d8619116a105420783b507ca20a42f88567038e030c43947d180f612fc15a875f001e00140068017098e1d9c7248769093e38d416a82d317e633d45d38ac2898f01f403d8073004e00940078005001a121445a88ff082a103c30283e50556108c263849f0e5a19dc6f185bd0b0215044e385470ec616442f04137801e001400681370f3f03343a64137804e008c21b849900fa01ec03988a50c161da434c88ad13f204dc15a88da8723151c189833d0a1a1584275809e82cf33cc2d48166859f02b421141678b620e6a09bc60d0c16027c68f876881af0b5c37980c310ed00d601a81f4813f0b3c3f3839101ae211c33f8167036604dc085809f02090e4642987d1072204dc06b884702ce0b3c3f381b30eca28bc0f8879f020a00fc2cc859101a60214149823d037e28c40f047d190a604dc06b884702ce0b3c3f381b3106a2154309880d0fa2393c42980d7108e0b3c3f38167036604dc41f480d81ae211c16787e702ce06cc09b883510aa214c16d880d01ae211c0b382cf0fce06cc545483f9cfa20d633e84b509c11e7e06b884702ce0b3c3f381b30c7e24fc73b8a7110a90e4616787e70eca226209bc16701ae211c2278835059e1f9c1c888530cfe033c09b879e8f73395418182830f290e460b380d7108e113c41a82cf0fce06cc74a42cf87221f441678bfd10a50ffe0648dd08723035c0b380f1059e214c176839102620ffc3dc8c3310462864021884708a6349a411c59910b21e0e17b85e30bd2053c1288d5487ff035c42381670722069c1ff47418c6619bc3388741113e0aac1548289115d1d060088287115e0ab21c8c79f059e214c4118e26859f0b3c06b884710461bbc33c8dc510a90b3e3e8885b11d6215431380d71bc2211a0b3c7831046247c4298167109a21742c881d30c7e17ac30b86150186143432283a710e5059e0b387e7123e214c3a080d7108e1e0c41185dd10aa0b3c1c8883e859f182c5ab83c3069d0af615e861f10b20b3a48fc1670fce247c06b88470cf221544118dc4923f1e0c4c08ad90dde1f44494891e930321340ea8b89123f23ec475c2bd0711059e3c180d7108e23ac48f827d02ce06b4184491f91d61d043c180d7108e1d943dc80cb01861e7c03c87d103a21a3436d8c1b107e26cc06d829305920782475c78302ce035c423867f10a619f442a86130c7e16643dc827d1cd5203662087b88e83360c41a446f8c3e393a1c4c61f059d0736044835c82cf032c3cf4137930239ea06bc0d7101a214c0e688350b0a2e141c440d7901a214c0e6883502ce217409b879f109a208c3b281d503a61ee423782ed018a09f442a89a31cf2193c2d489ad08ba257472883130fa21d04286861f15de2bc41e885ef01ae2b1c47586ea88df059c42681d310ba208c3f3894708de1e0c0c78881161e030c121868d17961a7c47a815d174e00ba237c1cd106a203442984c5009a189c237480d839a20d40b3885d026e1e7c42688230b223a040ea87b9127e258c5e2864510aa18442f5861903a6122428687d110e60c4c1ff8d1701861fec3ae8d811b261e0a1c4c1370f3e059c42684c50b0a) (ReplayFast.packedGroup 6 0x14741a840218a3a1592007c51d069d003628e860e800b1d640078005001a02340b3836d01ae008c6e2872d0042115c6f2874f00fa01ec03987590ece06dc1ff874b06ce22d2010c36d004a00840ba8b9705ed008e1b68759004637143b44023811a009c012800f000a008c0068ae5013e131c08c875f16ae12cc3a68437019a11243a54119804e00945728119013d131e305875f0233035c1b6808d00fa01ec0398759001e131c08c88b506ce37044d98b1903160afc681411981ae04c41b6808d098a1d640668a230eae34e41a1855302a2046415f8d111aaa0d72263c36d05ee0994012802103e1035e1b68167011a01f403d807300421d6400780050046003439d8dc5019e032c39688b50e96113c081817505e60ad406b863307532dec156439b84fa0c121b6c753011a00840078005004600341d4873b035a0e6c1b6874c8737059c3a98005001a003c04683a90e7606b403e8073028e0d9c6e0839b08821d7c4d982b5098e1d3c03081d5071e0ed43b1821b0ff62e7c15544c7801e0234002800d0ea60ea439d83671b82030c0b3839b08821d7c06d8293037e279c36989b3056a06b410f84570c6a084415587fb1b52140c0eb439b801e001400683a90e760d9c6e081ad0282048c0a38073082a2a6c48683b50ebe0e6c03089b304220ad45bd82aa86cf113c1b343a980fa01ec03980210046033c06588b50e96113c4624167801e001400681670e9a131c3a983a9019e1cea263c00f000a00343e08759056e053608c8291029a0bca1d4c08d035a003c006800502ce1d34010802306db0334080874a82cf003c002800d0f820db4002800d001e059c200808d098a009c0128759089e11342208dc10eae1d7c06d89d3136624ac3a982b50e5a031433e8767170218643b2863f1cbe2b9430485850ec6306427b8e0e86db0234002800d001e1f040b3873b121a1d7c1b38dc101b6274c49587530e5a06b433e84e1134a05021b3c0210046242a0b3c08d0042003c0028023001a032c3a5844f020605d40d989910e89035e03d800d098d0236007800d000a035c3a680cf001e003400280d70e9a0d9c04687670eb20ffc0b3872286cf003c002800d002e035c3a6808d0ece12143ac874506ce0afc160836d0e2a34ac322861507522f5445482ef12350db60078005001a0db400b4367801e00140068367002d0db606b874d090a282a1b3c00f001a00143a287591cdd02361b3800f000a003400b87450e76035c3a6875906da05d4046874f05e60afc16080c90b9502361b68175001e00140068745004a00840468b9705e90236046800f000a00343a2804d0c4e01f403d8073056a0adc4fc8c5509920e6c091864f1a3a0512264c5a919e50db6506808c86cf0014006800f0e7602340d28a0c82cf009401088b681af023406b800f000a003400b84450ebe0d9c1b6876702ce132439d416786da1d9c1b380d7011a11143af84510eae003c002800d002e009401087590046031c0b3874f03aa07443b18871020207dc0ba85470abe218404f8863068636b44eb4167801e001400681670f822d3c062872c82cf00140b3838d12ba359c19e44c980fa01ec0398005001a069406281470ed205045a78e1113f2193c6ab87e688af051c0a0805d02460e6a1b6c367011a003c002800d00f600841b6873b034a1ff21b6c36701ae0234222875f08a21d5c0078005001a005c012848d0902031c32286410bd60db43918457037e074c47c876304fa25a43b244578902031c246864506da190430a87590fd90db63ac8db486cf003c002800d002e035c04684450ebe1d1443384510eae1004078875906ce1d9c08c82bf06da0bdc4cf81910d561a5c35b86dd01a200040568d2d05260d0c0f0436d8eb22cca1b3c08d009a003c00680050e8a035c2288757002e189c327858507a6156c552872315ee16a42d8839b067a2572046c00f1b820014006808d0f3d04de2c28cf2811b02343af80d708861d5c1f98137001e0014006801706ce0db4046875f01ae110c3ab83f3001e00140068017004e008c5d384990c9e17cc21f4367826e003c6e0808d0ebe035c221875707e61004002800d002e1d643b380c306ce115c244847b0c762f1438788730386337a22bc027001e0014011800d09a227ec24c872d0c1610fa1b6c58506cf009c0118ba7093210fc306860b013e2eec3b441b98c1636ca09bc00f1b8203cc0078005001a005c6e08291052609340be818d018606fc547408d801e001400680171b82035c20b84590372115c06d83670846023407d818d0942036c4d984c9052502360078dc11366003c002800d002e370406d80d7082e116422b83670846126c24c886b026e06e4396840106a60ad40468765068e182438187050cee1bf42de8353004e00943ac856116fe15043b184e90aaa2bac28685e1073e0c72046c00f000a003400b8dc101b6035c20b845908ae0d9c21184a110d6153c14983530eb20934294888d011602342f34367801e0014006801703721cb41a980db07ca26cc149836d0942106434c818d01f6022c04684d506ce027c0ee87d11a1a203619584128fa317bc1f28759172a104c189832b0ec624e428683ab16b90d9e06b8027004a18241b38b7f0b7a1d8c37ac5550bcd1a6612687590d521a74264802f01f513263ac824d0d5e1bd40078005001a))) (q (q (ReplayFast.packedGroup 6 0x226a116c8490c5a28aa0bbc3a5045a1f341c787730f6a301442c817705720744518438f903621145ff80c7180a05dc51b422d874a0bb43778685045a0e3c1cc891d108a07545fa8b84845b33cc27b881b180a226c4228bff018e1d6c1608a9880e713dc3038903055a0aac0398537024e08b401ac0350109226e31685ab098e00944ab89ef116e226a1d2c3a5147a333c50c4a3d874a0bb45c2868482ef0aec0bb82f2946f0ae454c4a31818e2a5a1d2c54f1036161451887b503aa09bc42c884505ee178c2f4814f0b4a16ac2df8251012227bc22e83f511520f3c1d288090452217c22881c117961dfa518c5850a9e087c2d685b1108a2fd427581f98a1a0c4c4ae40bf83f2212405f8e1f0c991ebe3ca82ac83f32f4c05f88490efe28c444c819d000a1f3414182ed0f5e07e2518c83117ee28c20fcc84b185a07e2367c0cf01921b9c55382a0817f303c42480bf0fc622cc41881f90b8a072c3e6862d0d9e28dc51e87e28d9f17140e587cd03b20d9c498828f108a0ad436782aa946f17140e587cd0c5a153c1328c7292830ad4469c0d305211b3e30285f90b8a153c0e587cd050e0a2400b86cf03b2353c14985310932107c0698341087e20ea367c0390c0625040f8856305fa2264080810b01d211520fcc7e310621b3c30185f903f2131c51b89410ec616f40e588d2946f131c30181d903ce246c3b0804300722a8a3b0c29301a604020fcc7e303f207640f3828f0526246c15a80d303d60bfa0fcc8450aaa17e43018a370086115c3b081f902321ed413285bd171928de42285550fc620246ff83190ec200e451b88d38f9a22de14388d28ec322dc3f146cf8fc61b3c422876103b2079c48d828f056a2a2c0ea87b48ec31d8436788450fc620c44238809063228dc3e68dff04fa28f60f8803f0f2a0bfc0d28a30946f2bbc0ea88ad12561ed4554827d03e200a41ad835f083e0f5c445474b82362262367c831004a131c3678a330e962a8a519c77303b2331414787cd056a18b41558b69123b16942a047619062156c40486cf8fc6010c067879b125a1c1c0808a9f028102fe4188849019a348c3bf884b130a1d8427b891d108a00943b987b50d9e156c404839310b20ad45198607017e363c6f54a338ea615041d9832f0b4a37ac47689ee8d9f09bc066885905ee03240a780cf03a215044f385850d9e35142f44a31819e1e6a48ec8310ec2212469189851096033c0ea879b0f6a315448e8a190f6a0974144801705d2002c5fa8758923b212469181d50f6a033c3cd884b130a03343bf8a1913d2247440a811b055608240424761909220c43b0884503aa1ed45188a1990362862518c8491a462614067879b1457315412e8a2b002e047c144891c945701641748dec8ec31d843da826f05ee21640a78831019a153c69180cf1c5e16146fa4a238b8e341a3b0c8311a46261440d80cf0f361d8450ccdeb02991d8662a8cc10ec1283606d892a9403079c04249c9805627224fcc9ad1272067440e4213850e084c6e349f5850619d2008c011041a09746b645b5843e16d24e1c89905fd26be1f984c90c0d26063fd8a17130100ce01987fc8f73246c33a87951515001600287b8935b00147464991800a3a124c6c0051ccd26060028e2492fb00147284971800a388a4b6c005135d25a60028c0a8fbb00143ee495b800a2df249cc0051ca924a60028d18923f001460b491d800a34ba340c0050d010e4e00283929237001455e490b800a308a03cc00500f121b6002886c905b00144164825800a2092478c00514e923be0028b048ff300143fc48ed800a29fa40ec00510391fd600287f4861700141854311800a0c421cac0050729235600288d4872f00141cb430f800a0c3a13cc00504f10e2e002838a9033001440c48eb800a2a0a0c9c00503252056002881490070014401470b800a1c2a3f8c0050fe11f1e00287c68f5f00143d74795800a1e52042c00501092266002889891cb22140638c42918b07940b34779952a1de245ac6190c7e238465b84651b611de60e88af917960ae43bc48a189462bd4268486b888610d22d9cc090186075432086450c2e16ca42ec0cd10ab1d343f9c0050fe5147628e8ace90a714746f1409f97ca027a426c51d1c71211e730809e907f147456b48359be6027a3f3cdb9013d1f4651b809e8f832bb404f479f98c6027a3b9c8ef013d1da659e809e8ecf35dc04f43938726027a3b2cc61013d1d8e450809e8ebf28f404f47599522027a3abca33013d1d56572809e8ea723b404f474f9386027a3a5cb5f013d1cce3b9809e8d371ccc04f469992d2027a21ec43d013d183e48e809e8c1b1a6c04f45438a86027a304cb7f013d1416282809e8bb325f404f45d594d6027a2e9cad1013d173e478809e8acb2b8404f45619542027a2afca67013d1576500809e8a8b27d404f454192e2027a29fc95b013d14f64b6809e8a77239404f41e783ce027a29cc539013d07960f2809e86970d2c04f45358a6a027a29bc5d3013d14ce2e7809e89ff13fc04f44fd8a66027a27bc609013d1326306809e898f157c04f44578ac2027a1b6c55d013d0d9e28e875486a314742ea41e98a3a07a21a7c545013d059e29f809e823314f404f40d78a82027a046c53b013d01f628e885c80f714742ec40738a6e027a013c4fd013d009627b809e8047) (ReplayFast.packedGroup 6 0x16a43ac4527981238a212bc64f18aa1c620ddc681081d02fe1e6848909a9013616687c0806f013401b8771017e1fa467f80cb0f1a35843f281d50f4e335c588805d1346051c0a2827710d900de12b80370376087606587a28377005c5498256806f005c12b818f017e1d2c42b803719ca220417b82430a4d00de05f874b009a095c42b8017031e08743e987bb1492097442e8059193a00dc005821100b233dc0a2811b0376028c54e4037819a20dc3bf8059066633dc3fd89dd0eba06ec01b801e8eff17f4606833308251d2e3a5868511f51d2e58d80168a4f063c17b826d16022f8212bc017017e01343c2877715961e1a05fc04d017e095c6a6878684af005c05f812d831e2c046a440bf809a1fac67f80170ee2030c49f858513f60eac23d84010c261f6c4b18bc50fca1c3c2a085c516a626fc66f404b84fe09dc0424017817e095c3cd80170f9a1864025821f103618fc2c885970b121904240870f0dae186409a874b03ad005e29380170fc6012c13e877f1272067448d81af05f60824154804b0412005c3f182570f3609f406788311b0223443f78007025a11cc209477f84ae28c2293c0170fc6012c12b879b04fa149c49c891c8a4f005c3f1804b04fa0bfc00b87e3017e18e452d42578096005c3f1827d0262095c3e6877f0a4e0bfa3bfc04b0de720944b8813b1b01095e00b87e304ae20b405f86f3002e1f8c025827d046a08cc2c28053100624fc42546f3802e1f8c025825704fa0964412830884af005c3f1825705f61bca12bc0bf10de012c00b87e304fa0bfc02580170fc609f42c28cb30efe20940d482571012211212bc23504ae07cc0f88563008920262c880be8eff012c00b87e3026209f449687210a4e1f34379c0bf0c320ad40a0810d0535005e02580bf0c720bb4379877f1432013431988091076005c01c80591c2a34546c0827f0109005e025825d116e005c08f884981321f1c0a0483b817e206c713879a901320c417686f30efe013405f8a19103603245e28d2b17b21c3c36b8c031012161441d80bf0192206c5e28d2b17b21c3c60188450d821bfc37986410bd621cc0df80e3132a0c4c18f88f90a8920ee02580bf043e18ec2018b2f03ad20264188633009602fc460879b04ba27a440a8b6b002e016467b8d8112d11bce3798845017e206c40483530b6715542c880cd0c7e074c2f5850d018616cc411c3a712a520263798845017e206c40480c3178a258c0e985eb0c2e315c0f646f393ca033441886f30f730cac2b18c470a2d1bce066883101e20bb402586f30f9a09745248e33002d1ed610885a704711bce05f8375103618646878af911c21bcc15c8bcb08ca1d2e0e0829e8de702fc5e283751036343c57c886f0572165c5a444918aaa18fc2f5850d0c8a124c442849119b515f62b18974886306bc6a54429859a29621d6c219072d012e1d6877f017e1ed42cc804b056a18e440d81d5108a03340618e0703a220c443886f30862153c31f893f116a17ac2f686150c2e212c43981b710d219141d383a105ae17840ac815d052614a4214883b07860d5c4044431817e1ed40ea88450b3218e440d8025098e14fc2a089570a2e0ecc2dc893f116a15e42be884b0f9a13dc2b088b7150219dc218834c875b02fc3da859900960ad440d83ad0fc618fc47286190f361f340d282ff0e960502352ca4300c10eb605f80f10b320ad440d82ed1bd609bc16082bf009a18cc1d6826f0a9e389c41143ad817e18e41768687103613dc3378e270b7a17946aa82f6862313ec188404b817e1ed440d8291051e012c14781dd052216642a7863f11ca185430b80ad10e60ffc32283a112be17a41388dbc8097074405f8599103602b400189e70dbe1a940f0806704d2091c472822900960eb432245278f361e540d4852684f30094303422b84f22074115811b13190e961a58e568723180428c422d84d60afc17a4177888614ea05fc849017e05dc11683910c560e9432743b5871a3a5a1d2c7e307321ed41c685b7076a0e943dc880908ba206c0e8895d184e0c4c287851110760d3443c83431b5a0d5c69683cf10e521e61cc87e310f2031442548798ca6174c2fc8a3303e624440b347b9871a1ed41cc85b7076a16143bf81d10186032c346895d0f361b6c19b80c51ce2212c3e68903059a30b46b443b58ab620241d2c32b12b90e4611687b5017e21241c883a513de075442283310b56104c4ee856319310e9631483a4872308b442480bf0f6a0e441da89c71bf90ed631487b5074b193c2d28dfc87231ed41c889ef03aa21e21c8c7b5082618041fb8391071600e40ea801f133621121c8cdfd0b562c72116c1770fc6212405f83a5045a0e442fe862b13de16c4209827d076a08ea1c8c7e3074a193432788b30b6227bc1fa8af7108a193c2d8858504fa087c23787cd12ba0e445c8801d07be36043dc439187222e8419e422d909205dc3bf8a2b0c9a22cc1168a31923a1e6a515c8490c4e212c11689e581961e6a48ec0cb0efd240e16985c913ca0a3a116c849017e05dc3f183a504fa268c4f7862b1982193c42285850aaa07e44248177074a1f8c13e89a313de330442281d309d608b43e68aef1137331449581e101aa2bea1d2c5a9071f18a4327417785da02fc42483a502ee1e6c50c86ef0c5a1a1432784f7045a1ed40ea884515ba)) (q (ReplayFast.packedGroup 6 0xffa19cc037067113d601b84f4916f00dc7134891806e22420a5c037029522d601b88b48ef300dc3bc42eb806e0baa454c0371c11229e01b88e48b3b00dc2ce488d806e3772442c0371c5521e601b8aea90e700dc6884185806e0612435c037186d212e01b8d24908b00dc6d8483b806e21ca418c0371b7920b601b8bfe905700dc58f4827806e35c207ec03701f9172e01b85ca80d700dc035481f806e2b5240dc0371731205e01b8aae902700dc6764809806e28ea400c037183d1fc601b8cea8fdb00dc51c46eb806e1baa3f1c037191d1f7601b8c5a8fb700dc5a547cd806e315a3e2c03715991f0601b8b068f5b00dc5cd479b806e2f5a3bfc03717951d7e01b8bd48ebb00dc5ae471f806e2592388c037158d1c3e01b8b4c8e1b00dc58646f9806e1c42374c03711510e1e01b83868d1700dc3454695806e1a52359c0370e191abe01b89d68d5700dc35946a9806e1aba34dc0370d5501c601b80708d2f00dc3544561806e1c3a28ec0370d2d144e01b87ec88eb00dc4df4473806e25ba236c0371379111e01b8948886f00dc44643c1889a194219ac8fd0c5618a431685fb066a004c00a800b155a0c2c28b8c2d098d0cd62fd85ab0a320cd4193899b0782357c47e86270c5618b42a0800f08da19440a28147033211344bb81a905fa0694260845b086e01140f881d9088d11b630885fd0bfe17ec236892b059a3314069829b0532076408681fd039e03041c5446d8f92033c3c54447998a0a4c532876e885329b43cb43c1885223f431586290c5a184455a85ab07821502214cd9111f90f1e61687c8878310a43df43bb9b222ad21c1c5630e390e0623683c686fb11cc23a860680df11d4097406d819a1db2034c5c704d2179a01bc51d07761d741b6838307020df4037806d00d20f046ed84c9069614f40f28037088e1d7c4158561096610d41fc83fb061e1a6c37c43c1878237bc4094037806e209c1e086e910250f061e083bb8776207a1e0c5131002147429f43bb806e209c1e083bb0b221c7a3bbc1b302091d961b6802512451d7e01b8dc889bb0d2c43540a589c2029426e475d8a26200227fc4ff03ca0cfa3acc4b30cd91d2e342864c8923164424841578c3e055a2cfc2ed12510ed62cf83b4871b0e347384735834a051a1d2c44b07491a1e0d789f48d0b0efc54d44c588a2252a22ac4c508a9116e262845a88b3131422c467f898a1a1226fc4c50d0d0f8e26283e287bf13141ef44c1898a130225fc4c5097d005e26f801689c7138c00b44e189c2005a26ec4dd002d139e2738016836306c400b41b5836a005a0cdc19b002d067e0cf80168343068400b44af895e005a0d9c1b3002d136626c80168883110400b44db89b6005a224c449002d111e223801688a7114c00b43dd87ba005a25ac4b5002d12c62588016896712cc00b43db87b6005a0d3c1a7002d06ae0d5801689af135c00b444f889e005a33cc679002d19f633e8016835b06b400b444d8cfe005a1dfc44d002d0ef603f807510310ca62d28922806f144c400851d065200dc29f8812806f00dc28e851310020ca41c98add0df218ac0128457077e0ef45d1881709920d2c326867b0ba50e4e2d58564806f144c40087db0e6a005c6e98777008600dc313851d09ee0ca422b83bf077a14fc4098ba3102e0d2c22583930eca25542b086ef10511cd639a86790e951cd639a874b9b2220aa39ac3290a3a1cd401285131002115c329855d1316204c06687770fe223c237cc0150026002c37c47358a2620041df83bd088e113440b8ba310250ca619480170a3a144c40084570e6a1f6c6e9877700861d2c3e282b7133a0994516828e8e6b1cd43e2874b8c5a207c1e083bb0aaa27542f04735903e0bb41e083bb0aaa072c2f08aff180d0ca619487350eb21f6a39ac81f0cfe0f041dd86510b0a1c7e2aa85e0867f13241a580d68653144c400898b10260efc1de871f1baa144c400898b102603343bb804308a620ac33c86270a3a13dc22b834b0e9e12cc48b89550ac20cfc1948a11102a20a238fc5131002262c409882b0cf2189c28e83bf0a0a1c7c3af8dd68e3f20ac33c84530fb9144e28987350b0a37246388af28a270ef41dd851306262c2a289c51d0e3e144c40f47358ab62c9238fc82b07820eec2ac85e10b0a16445c288268a27131c01283c10776144c2c2855b0bc11ba62428b268b47036c213451d86fa0efc1de83bb0e9617bc27584f30a3a005c2d188010aa6341440b83570e6a1ba419186fb0dfe279c38f838106fa0efc1dd84cf018e125a39ac313077e0eec267848510261c5e1f984128b47168c40986e98a3a005c3ae882b0e9613ac40f83c10776153c59385e70bc212142c288270c4e2bdc45387ad04de2bfa2d1c74b09d6207c27483c107760cac2a78c6f0bc11476262874b09d613cc2f583c10776153c28e87db0bce1784137838307020df40eb86d30db21b5c4f387170e6a032406384950c82168a28ec54f077a14743bb874b09d6207c279837d0776033451f88130e02272c1918357100114760d9875d105619f43a584eb103e1dfc03f84b505c219cc183851d107e18bc3388915102e0eec37488df0626158c4f088008eff1dfc4a0875d10561dfc52188028eff2264183475d8e9617ac579474b8a9e1d2a3acc2c312751d2e1de83c10a551c6601788f48d03) (q (ReplayFast.packedGroup 6 0x36c14981bf05220b54169849f16ce1dfc06687970f1a03e407d802b084e1e4207cc49f0f261dac06d829105260b5416980cd16ce06fc51f870101861a3436d81e106421dfc3cb878d01f202441ac8d09084f0efc1b8879d0c7a2fb43d04359884e0d6432c8791172a0efc2a3854b11861e72190ca15084e109432c85ef172a27842a58320942b0c4c3cb8d0912970efc20a492f889a1932482c44f112520362298a148f27127c3c987a1101a17743c6480d8366203449f85990f12167c13e879705fe113c2188794901b1e2c166886f125e088c1c4479381e2127c4068797089e24143c682c310b21e243c98d7b081d1e4e3c682c30f2524160d9844d09c2001424c88ad0f15203624f83e71b221e340d9844d000a1e2c616892b198a396457780df038e1aee57d81e08c7b113454d864c8a3f049c154449f893e0f3407884210802147c6288c11120a0b0c16a82d30a46122423d893f0ad21abc35d80d1059f02c4167451f8a3e195448282c30fd20f3407882d305aa127c0ba81a509a20a7426987a108fa127c1ec8a7110362d4a28fc9050586195428f87e88a47296c40484d088430f3432a8905058610843f48837019e1e840d2851f856a194c27ac9010605108624f8c510b76252a1e6c90505aa127c54c8c511822108427a877b01b618f42918423079a0fb42448bc089eb16ec54c4421920a0b4c16a82c3082e2a74210835308b21054189849f0ab60f4c5b084f488432a6454e849f18a2184c3ba851f084229ac2f8878107ca203228fc49f153a1dd44828a9918a2304428f8a5b059a1dbc3b5808714c211ec30982d305aa115c5404a61868235045304a818b7a059c54084d302ea050408d8a0095032a0455d451f85a60b54161849f0a3e20244f6829d17812a7624f8a9918a2241420b80db0a46108c1a983e5152d2a6632a8905093e105c3c280db14d2108c41b83e50bda2d4c2918353152f11642074a8f8e0a1582540c5690c7d148e24f80db0c7a109c28fc2d305aa2b0c210851f0a52148a1e6c90505a60b54161849f1496134452d84cf0ad220241e680db1b561ba253ac27b123529ae24f89050842152c291828d0a52109a51ec025098e255c46283948cab2a0432a8a6b120a0b4c16a82cd05860ad424f865314ea28f41ec84d30bd2061c2c28a95151e33cc3b74a958cfe1942547c58519e616143c587210f4a16543e78a83866a193a540c65514d62414166849f0a8e2a043b7855b0aaa36543e187cf03a23a0c70d87c89503241432a82c3093e29ac5418a81093e29ac32a8a830a8e156c2aa8a8f1016010c4238ba103b2079c13e829312361edc069810903a2114470d8832951f156c5358655093e105c54186530c5a151c01287730a2e29f42d583130b0a16945478a951d06255c4e3834d137623b41ca893d11892a5601288050fee211c2be89bb152307941ca4a8f920a0b4c24f83e717462bf44ca8e19068e11e451e83d90e062fc43594a818a8e156c2aa87d90fca1dcc74187a715021f7a541c55b0aaa1dd43c087730a7e1db43bd8a8183a2386a52dca5b09a129fe0ec828d171e059a53ec0250a2929d624f84f5158638644f68b8714e317045e08abb053a133c245880889eb127c27a8809174d195624f80db120a0a4c53582d305aa18f403886df1851148e32a82928843127c2f785230841195667386548a4717ac2918b5294d7241424f8cf50a9e0a346a74a67808611440854a499a420c2a482c9b3093e0a44482866101c217b430e861b0b7a0a3c21081d9049e0d0429481671576151c2678a490d2e386440d869d074e00b41af4a49893e241430e86610c360a44070828f049e17b421085291576133c0ec85bd0682059c2a380df14922fcc1af83a714cb15840df887694b702442674a4980ca127c4828a3d0bda187430d842115760d1c26787030d660eac2f44a3d893e34d251dc62d0c9e2b6c1554a3986260c6441c844f082928de14487af024a02123f7c31b10751ed610885a709f21ed411a851905021fba379c6f3192528ce0128118946316440e98555118318fc2f586150c2e143432288c1018e0e9c3e689528ad715ac2b489e0945b0d0c515cd2d12bd28661a184eb063214ac5b2854c94231e8c45b87ea875f0324621437786f20ebc1bb49f593ba1f224f7c5850a8120ae601882b174a14724f2c29905e20bcc061823f038221dc41549e18aa60d0c29549dd856e05320c2c18505e1275e0d5808493970cd432648a991520bda4dfc7950555044e043883082230444089883a83430c0418181a1113126f6170889906111b9615d8b728407080c37286dd1ab9266e43787c8931b06840da80848e37125c345871a931719e432643ad856a0b343e48ca916d60aac1d687f692eb182c259867092e301040fa496f9c7a19da4b2cc030a0e02c42f8494b8b8a24fc2c285411b09027604e8084929309740a08147023e334a49dc61314b1212631b8123109124b631a86370fed24a623884c092470fd442f491d998e29f40a24917866a2b7467d801286530cac194895d0025137626483f309b90c7618e89158dfe1582488cb59005d061617b814f0b32178c4548251030923f66138893191123c61a18425084e0fbc25088770a39149e2de808c806f00dc29348e5806e38320a6c037029916ce01b85b2892300dc24843ff806e) (ReplayFast.packedGroup 6 0x1edc2c8896692df06dc3de49678d4a1eec050876d06b21edc2ac8ddf127e18fc2f585ed0c2e14341898317132e1acc3d9872701b626cc49ec42302ba12aa352c0a106b21edc35287a50c5a2e2432785b70766259c33c89970f7a24f43d94967876602842c2855906a60f4c2f085bd12ce0fcc53d49678eda1ecc22c83cd1366274420687bd056a1804302896f142924f63b680db079a11345b387a68d4b0d64352491d849e15645318ac906be0d5c01585291115230e06287a68d4b1edc050876d0ab20d4c4ee87a7018a1ef41668cc51256072c45689b3049e1ecc1f9895b088203d4209831306be298c5644359801a1c5c1ac440b89f60a1c3034359801a02843b6841307ca17dc0f6c7b301b60d4c1a68293084a07640c1c3430c110036050876d138e07b43de840b0f76184c1ac83f506620d4c2dc8541001a171457381cb09321e945428c9b0aea1e2447584410306384a205c3590be617e40f687bd01420d4c20587a50c9e26ec2c2893d0d4a13241a68a3c8d4b0fd41a9800d17761104257878f085b15d4475440b81421db416689b30f66187c1fa8353053604343c7842d12b50d660f687bd07ea0cdc18980a10eda0d6420587bb066a181c287864e881702843b68313066e0fd40f687bd06b2184c20587a51b5e181c01284fb0ff22ba4542440b81421db43098353059a24ac45689b301a612643d9843f001e0e4601284c700990d662ff88ed0f4a0b344d987b30c3e0a44662865d0cbe034c1ac824f093211dc21f810d06822cdc49981c508d907b619b80a10eda231c0f6839109ee2b6433e87a70cf206dc3dd439181421db446384410f6618c41fa84b108ee102c3fc8390881702843b684fb14de1fd41c8c7a51366274c15a87a70cfa19c20f6c631062602841a984590c1636cc1a081c98ab6320a050cc270f66156c00d87bb03da0284227849f07a61ef40e4831306620cdc20583570686009427b8a6f0fea1e940a589db0f4e1e2448e8219834a051c54f86a483930e440f640a183da156c00d8353184e0d343d98da311fe105454d8893081e231c18983310e4617dc4e380a1093e0f4c3de8357068614cc3aa8527039102863dd80a10366069c3d388b70f11028639181bd0f6603c4200821911860f8403a80a118fd230e00b84e7093219f416787a7116e257a10cc72316f62a6c3de85dd08de1e9c3d288c30432005c6b683bd098507b600d87bb0f6e07b422784150626259a0f6cc270f66156c00d87bb03da16442ad83d30bc2280c12288908b3b0f4c2f0824506ba2fe4016869d0d2e038468941ed89d626c41a181ed03ba36b418984150b3a113c21289ed01be1f3256bc8c309cd0e4600d87bb0ab62f1461387b3082a104c227860107ca0f4c28c85850c8a280c2f08489048a22446828bb517f22f3a00dc01b0f6e2b5c4ae84130eee0e4256bc01b0f6e0cd42ad8353184e0d343d98313066235e432788fd093e0f4c3de8357068613dc29348fd889e231a293c5850a22143c29385e080e313dc046401b80361ef4313855b184e1ecc078864d0c9e19e433d858507a61e9c433894714061784135851d00e21a8439e88e70626104c01683e5176a17342b8897291cf14345a084eb0b99006e2818353184e1ecc32a801b089a36443d3401b889e2a6c20a88e7067a006c47e4a2d8f622b645168a9b037e070c4ba8ad695b706dc3b64a2d8f622b6454d89750f662e045164ad98882113c3d98b810ed92b5e47c87b295a309340f04a3394661ef43098b2b019234ac5e289fb1076100c5974a339466033c3c480cd0eda03246958bd9178a20ec2b081bd03a606fc0e186c10f6e0a3c14984c7004a0ad40ac80d31ade15742f886190f4a30f46908722946728cc322859115a22b565058d2b17b22f1448a831e9467033c3c480cd0eda0324201848f090a11fc0d38475028217c430c8615159a1e9441d86c1023e06f40df80e30e460a4c47c803901a628cc3d54ad1819203343448bd90c8206fc56683a3159f1b040714acd8c2a185c2b04405880a17c2565c5550f6d2aa62f18aa90bc12b1e2b1804314c22b0e52a81f684f30cd413c4abd92761714573815d155f178c2f082431553024c375499788822e7238cc0c306ea20ac0e9817b0d1a0bcc34f8718858b09ac31682f105ee0b140c7898b0f7908fe0618af903a608fc15c882a847f2be4061899713ca188c17982f103161dfc348823e92db17f4314862b12da104a213c427082913fe22b84fe954b13ec46b49678b22259c0f64aa1804e38da3bbc5a51ae90fc62278776816b02d406d83f0953b158c5e14a99804e160a1bec37d08ed2a0623e8b7709a129c625884e290370d045db44a78d662faa11fc23f052d0e8e47c89b109e61a22163c5c510b209bc16282c70bce0bdc2f183a30122162c40d84a694d706cc227810a94c3010c519c453021128a60d887f2942b181c33b83f5097d230e20a87f198f202840854793804e15e44d787328c7b18ac4ae864d067a136c67b458d8c7e16344b2879a83630cdc710419f8362067c04245ef87ee0c3a136cd9113090296305844912ea19b405284e1102a09846fd41658c1612cc27080a50cda05942e8808484cf09b4133851c8a4318cc5b5881505c60b940d18a28884f0fdc196830e86b307642a385bd0a421324519432190ee1fc207cc7930ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57e0be82d502bd07b6166861f05362b7c456416b88a606cc08541658c521932077c3f707e603ba050c47102d612fa01bc59109d61914740850d0912336c01b400d80da1e9c00687bd014203143dd40a18142059432285850b222a743db4165978a02841a9806d0f4e1ee43db8963092202640e986170f120e9c41d89d301861db2050c00d0f7a059427b87ab00da1e9c050876d03da19f41ac862f0eae14cc15a866d136612cc3d941ed8f560e3c3dd80a10eda030c5e28165001a2f7c1dc81ed0f6e074c3e6809883db18643d285ed0c2202843b687bd09ee00940f689af0adf1fec19b87f487730e3c3dd81650c7e258c2c285410f6d05961c787bb0f5600343de806d0f4e059433e80a10eda0ee4189847b882a1c5c22c4165871e1eec3d5800d0f7a02843b680cb17021ecc1f9816517920ee62a980c3013226e407a82f482cb02843b68b810f6610041ac8ad9145a18bc0b2438f801a1ef4162c06d1185003616287bb001a0e3c2ad87aa871f151c2a78acb0656173c3bb809f093e0f0c3d9400d801a0b143dd806d0f4e273c3d9849f003711343a5400d858a1eec3d5800d071e1a92006c5850f5600343db81d3058a1eec03687a700361a943b686290186300c51f864d0dda1c24481844d093e0f4c5dd85e90692272413a400d8f560b143dd8a830eee1694006895c858b2fb43db893f0b0a11bc3d28e2106620cdc19587ab01421db406580c30f12331c08f8723037a1a2206ec3f3099227c204cc5910aaa2f32036c0990f7601b46ef82c507720374244847b0ebd03761dc82c501321eec0368ddf1466037409887b712c616442aa86170bd20e8437c43b981321eec03689c50f6d0b1613980990f7601b46ef814d057e0b043db89630b2215542f586170c8a14341d38b2281bb1e2404c88b70f7501b6162806d0f6203741dc844787e6110420743b9858a1db43d980db0a06030c17ace0505250b1604c87bb15923a2c4e840dd81321eec51987b101ba1eac050876d11020b0c4b740dd81321eec51987b106560f0c3d9849f0f7a307456d409f877e248a04cc09915ca03743bb845d058a2ba44ee87a50b0a36443de806d019e1e241dc87b310ce0bd401284f70772027c4b48d5685eb153c455409995ca03743bb82c513ba1e946c887bd00da09cc06787890772048c3d9886705ea111c04c8814888f048c1dc8ca911b6180c6ab8969088e027a17ac26b04e60b144ee87a515ca03743bb8d910f7a01b4067878907721ecc433869b0daa048c2818639056a243c46d86031aae23b40eb89690afa06fc0e1809f11f21eaa0e3c5710add03761628ae915ca16146c880cd0f6e15544a380dd0a9a280c18c83d304d62d041af85e10b9a1a8c01640dd95d22b942c287b70aaa251c16280dd09da071c2f182f50ae2170c5a282ea838f1edc16281d3119a09ac06e87ab15ca1d541d98ae90b0a1edc2aa8947058a01b4381869b10ce1ecc1a28dad0e9d03763d58ae50eaa0ecc1ce8ae90b0a1edc2aa8947058a01b4353826b0cc6071c34d8867058221943d9828f05221f143a780dd03ba21c20e3c6b319d20fa423380c9119a17c40e388a28d4f1d541ce8ae915ca16143db8555128e0b146c885e305ea1ea434d86ab0d4e1c2439f8ae10b991ea615f8d6285eb05fc16082f48d4f093c359847910ca233435586a68eab1edc5728e1d058a2ba42c28d910f7a2acc2b385790af61ea457587b30eaa076457687ab08ae1752576c555128e280c670826b11452bae2aa894710ce2bac501831904d6265435587c495d70f9c2aa894715da2654241875b15d52bb61f38555128e0c6c57582bf04d6358c2f14aeb979e38623d4c56715d22b942c28555128e0b142a68a4f09d61434189831b0f521ecc4338bcf0a3a0b3c60147a98f56293c5748ae50b0a251c20b87a90a5e0d1438486ab05820a3a3d4c2c51b221ef43058ae50af215fc57489dd0f4a01b431681d916b6010c0678789192e1c8c00f804f102a0f8c154867702761ea23aac7b70aaa1d541a0834b0f56354c6414ae993ba1e946c887bd0c5a262a570c4eb052614bc1a280df11452a06043827303220f6440a8de6949f077c15f828e90cb2d1c43248a385260a3c0ac82ea8f2706446f446a78e7e07742e6466385de05320afc0d91b2e128c0af42c58f620b140a68ae10cc6032c3b682c305820afc3de867903120bdc139869b10c61a9c5408e8b0dd21eac2b386a48cc7140c4ee87a50c5a1e241da8d8c858b1ec44ee87a50f6e2b9433185b70d4a0ecc3d58c1d0eda0b1438c466395ca15e457087b713ba1e9431682ed105a1e2433185f90c0a0a1c144840f0e461fec196801d0f56051c0a2817509b60a8c64f867e8cc71edc4ee87a515ca15ec2c285550c5a293c15a8291051e076433188a30f260fcc27587b30a1a26cc07083130eda111c20a8947089d198e15a8ae105da17dc331867f081e113c220876d13661eca572c9dd19e61e92416c82d180a1d6c16080fc95c3277437787a490d7186415b863f0b2e21aa564ca330f612a7e15b80c916ea0bcc601808f0a3929be313898a94c714cc33b49d3984e274a50ac291056a270a4e9c1a513a604140858a9f0142105409f87ab065a0c9469f49d388a2274605087aa91a7234c080492982d624a22c6c6190b19259e2f082450dd50d6635287bb06b2) (ReplayFast.packedGroup 6 0x11bc3b7485f957638b42bb47e38b3615da372c2f90dca1f8c135851c8cc3198433c844d0f0e20966c88770903f12bc27046618cc21942353c2710d4d19864e5864d0f022ac42d886608ffb19fc37747bd877e217a3ddc3bf118d1ede57389fb08be1be23d9caf700191ec63278c550b0a16a41dd850d0626253a3d6c2c314b11eae47686068f530b241478247052d0876228821d0f0d091612285e88f4f16442aa83d30e6a091612285e0814b12cc05247a58ac62e8228fc2db0a3d1e26510822b0b0a26440c9477786460d5a09cc0db17c604e23b6c0150016004c1864757866a22f23aac5990bc515de55d85e089e313c42bb47358ab6280a250c4a11a75073604881cc855f0d0c2f585ed055e23e2391cbdf1232207c2448dce8e2f184c2e4865d0486179a36ac4891651197e1e986b30dd21c0c1a4893306ba022c044865f11ee191a1d4c3f302ee15d454d83a88d4b18cc40a86768d4732c452d869a8cc712641e584e283bf0d0c4e48a1f01b607740ef88f08cbf164450143b585c60aaa101c20312360b7c73a416d86060c2451a816d04a602120e2c1c50f4218644b1879c838b07143ce4203937a0c0a0e2c1c5018a1e8a0e2c1c501f21e6416688ad15a6072c24c85bd04061dac14781d90a860a84066879685430fcc1da4203889a06cc22484e0838b0b3407c861f0cbe30b4495828f115a2bc457781cb03aa12742e086c705420714101465f81f21e64166861f14b2057c495828f115a072c06a81d90b7a17042a18791123a0c6418b894c8c8f2454191446780560d7404880fa87db0fb42f884671a09170e43b80e10a3916de32486290c560eec4bf45518882225a288c1c70d65108621084d4887b12745c9442188be134a204c17f03221a6a1f5c6ab119d0f3623c8408877310241f583e910750ed6220895a875b0cd457b41b9988622120cdc19b13ad04be5fc802c813f05e40c3851c803706e400c800d00361f640628811013e0cd456e8cfb025e39344e38cc7076a04343e182198c3e39a204fc1d51015006e0dc800d0432006c59c86850036027c3514219843206e41d683b90cc50f1e1388944875b06e410c83ad07730cac09743ad801a06e41d689cf076f075441e43ad818a003424f8988871b1e1c1c2c3cd0ef908660dc800d04320e141c6832512950e3633f862719f62ce21c2c9790fc2399447d83cd0e950866732897900360c9400680c5082617f467d81d510a20f3441e41b9803200340dc81550fbe201410c85630cf620e42268421105e13241a5843c843319ec41c85c50a9e0cd467d844d100a10841e3821903be024c5d4852b056a13a45b5857d0e9a0a1c1d640938b8a0d143848705070a24842f1809307a21aac16a87ac870b162c2cd8b631726158210cc5c51a9e0a3c2968531093a128c16984f115762d8c2cd85e0840310844174019801a00643ef81b90cf6113441c855b07a60754419820102be074410c8585044e241c2a04219920617a4138877e8403113433d883903aa20cc32a882f03a21dec0d2833519f604c44af80ab015a3384495829103b21f2415a8d5705fe1fdc44c827b16b608940748a488373272c0aac1d5106502ce30f892b053607fc32f8af101662a9a04bc3850402188414f829902aa1a42037c75d084900660dc80c50b860d4c35280190c9e17f42f9862d066a18ac54d84131ab6051c0a28735033220940d482fd125225dc22c806f087e001c007804500eb079c0f8401986a601d400c8e4d198e025c6138218812f0d4c03a80191c9a331c56e812f138e04843f9838d0a2200341db814700c2021c04d8097037a161406281f503ca0f4c2a883b90aa20f4c5dd80690f0e2cfc3bf43b992421f521dbc3530d4a01d40978e4d0a2206a417e804503f504be7268add12ba104c48b8015061d01d61d983b714f6105439a83b880330d4c70e85b7025e104c20a83f307ee116439a81a50032018403a80970ff900660d281411c3a260400c8977020104be2bc857f06a61a9432380c51ab60cf40a381450e6a001c0cc882505f60bf4494812f195e17e43028b7b0aea116421f800f0abd1a964e586511c8a1932287c62d066a1f3a0dcc5c3001a1b5418986a5081e1c5c327864d0b0a19fc1e9855b06ae17a42f083410b7a07546188add138e1444287807106861f8422281b88e2f2c4431383b315291a9600685fd07ea1a9236ac95d082617f4352cb390d4733ec56e8ab4809b187c02645c3801a170c3518add16711a8e351864d0c9e1a94351864d13161fac3278585001a2ad446383f50ab6113c26b8771199611dc3df810d0c3e055c577829f03a208843bf86a787ae17a2352c3b3076e105426d81468d470cd4331c7e50cc3075400645c3889a24bc2fe86290c56170c00a801300161fca2e1ca7b0ca112fe4e486ea87730fcc22c438f889a06cc002435994ea0012036c54f0b8a2ea41488ab90cc1003600687b100da0d62162c1e713c501b61c78503058a00343d8806d0f4e15540e980cf01920334438868d0f121db423787090d3e1afc0d287a5000a113424f87b301c60ee40ec87ab1aa60f4c68d8c9100520d2401081f6871f0b1400687b100da1e9c3db8335019e03343c4876d034a11bc6cd87a4858b1ef41c782c50f750ee600687b100da1e9c06780cd0f121c1c3b6438f801a2b221acca330f75)) (q (ReplayFast.packedGroup 6 0xa4406980cd14861daa250c62112e503163c584a10f1a03143d18093072303e43cc84c90c3e0e440e244a19b221e8c65e867904da1e2c42d899d0eb62a7c6c542d985821ba2049c0930f1a12845ba875b05f2147416c87a104da03242e58c031b151286049878d05b21e846c887a30cf21282253c9dd0f151286049878d05b232f43d0437985ee0bcc12184a10d350b66049878d05b218fc1ff80c90c8a123c5668c030dae075c0df879d0d8234ac5d780cd0ed60a4c07180e1082e129c01184530086158c1bc83cb0a9e1f042f444a781261e346c882d90f22342469c8a070c8a18fc695815b091e185425342d9819a0b6406486410b22165c2c485eb0c2e2b54566883b0d821c560df842991f2038a16cc63b08fe123c06484751cc5024e04987a107fe024c3d0859f14da05d413e84290f16024c3d081b31236121416c820919b21e8c3198a7712260a2443e89990e761e7461f87908853024c3d084010c3210a438a81b30b3e0ffc3d0454d811e17a2049c54d1396024c3c5867b185a1e8a049c54d0a9e0cd42818a8b0cf611343d185c5087a2a5407c87910ac6362c5d685851206248404983d907a22ea46d682d514f12a562a683350b2b27545dd454d8f3a2a5433d87a30a96113449881d905da19543678353063215341e980210b2a0d7c13e8bbc952b07143c58a8b86b229b2544c261033d205e0e188170d1124763fc88ed055906e60dc8bef188624743cd4a7b8de61f5253ac0c318061f763ee8ca3159929ce3c286ad819a20da105c20b010914062b6829e816302c435640159082184c4214013802a004a107c501041e160a524cb47162d217613e83088f63130421f40138026002c213c85d0e8d0966213840e84a7096412982328f132124519440d87661032006c7b10019087e3c4800c8037087c00d4019843e00621d6c3ad00191bce379800c8a43148400647b58f6a00324a4c949001918f631e800c948f34cc0064a339ab20032102c21f04091a06340800c845708ac00649f993f20032039c07300190046008800c84af095c0064a2d843e30d2025c04b00191836306800c87370e6c0064a1599ee00324d6c9ad0019268e4d1800c941f2f1c0064741843e1d024bec97d001927ce721800c93d3367c00647218e420032422c845001906de10f81b693c7385400649df9b02003248fc91f0019275e507800c93a7321c00649d1996600324decd7f00191dce3b9800c9377315400649919956003202fc05f00190ba6174800c931335ec00649819ace00324b0c9610019097612e800c9107220c006497f985600324bccc930019244e489800c92ef087c4dd496f93be00324adc21f16d125165b6800c9043208400649439516003240ec81d001924e6544800c8327064c006493793e6003244fc21f113d24ce4f4800c9247250c00648d191a20032029c05300190146028800c8417082c006422f845e0032103c207001908c6118800c84ef09dc0064063843e018a108c2110019083e107800c8b73087c2dc45a98b5200322d3c5a70019016602c800c841b0834006427d84fa0032030c21f00c10a1610f82848437087c10d42398472003211bc2370019017602e800c80af015c00645af8b5e00322d8c5b1001908d611a800c847708ec00645ad8b5a003213fc27f00190a06140800c8eb3182c3ac48c18a26230248ec5a118862b3248cc2b502261e5248bc1f111320674080491584c20d42422c501148d209e5ef81d1018628fc42281b88eaf034c0748a1481670b340594737904e0574253469187fe167e2cf800c842b032434840e781ce04120f1c7570019073e28081e3042a073a20cc07f033a242a131c91b06b20bec17e81a502ea113435182ed047a18b414a82630f462044431855b07a62e9c210849d0c9e309c2c288430bc21cdc0e3841908360d741488bf90e3d1cde2f086b30dd21cdc5fc8bb50b99098e24f82631143309c3cc4263893e18b43278585184e201c1e98bdd10c6134c251855b177617842f481e70b7a2f04131827104130824006435986b224e2351c67b040518760f881f3008600822e4c24f04a20a3a24ec15d14e508ce119800c807713241d2834b0086115c27f803b11a911ae1f4849d0c3a0dfc32d85c908d6228435183cd1676296c28e86fd015e2c0c43b490f8c362cb2248c591181202644b184910c8a0e9c30b81d3111a1be20ddc1bb0019241e19b830a8a23036c45e84d508421ca43938489090a02d428842238f423a042448a788223088c2cd8111053d23c63b580db0f31233e1f48d6f0d8a1aba1b7c841107a1f841b78335089a192a465cda50019230e4198c27107922f646584d2914734243cc489799c2257a367c4eb0b8a2ecc434843d068a024c38487050de221e42f085e307b209d2307c1371775116e2f085e710f21c14350834906ba022c016438d8cc2194c1c6861f059a116c20083f30aaa183c3ba83d314b222b4577865d0a4a12642e08291051e034c21f834106ae0c5c359894d0db6370a307c6610ca60e341f982cd0c3e110c4f8445b83aa1984166861f0cba17045788aef115a1dec329838d0522034c22d83e5126e1b3a22dc8ad09320b3430f8a5913e2183c22d4711866a1e0444b800d0c5a1dbc3138787059a2ac41ce86610b2a15545778af10a4a35cc1388710912f189c3c3821f0c5a) (ReplayFast.packedGroup 6 0x19f405286330a0a0312038c9ef10dd017e01a87970a06003402f818b0f2202c43da81250b5e2aac1fa863700e20a040398753004a0cdc3d5407183161e4402f81250ab616141e985e10b7a1cd401a800d01621ed42d78aab1d02140c17682dd188a1e641a680bf098e009403840bf87a6178412285bf190a2ed45fc86470dd6122452980be824b017c00680b103161e4401a87970a06088c2a082810c660b74092428187a6154c01a87a30c26248466e8ae70b8a1c5c36a85890bce2afc2b0808b0dfe0c8c4dc40b18f16186444a818b0f22017c28185410aa61e2c30c803510de23845ef83ab04a211d434485f1037e0e8c29680b10ad21a52128c86f0c32000405781d70a021b5c3cd4223963a08341438daf137e0a0411a418b80be00d43cb832b082604a601a87970c020fd41fb88cb0e7630e42d785a71555017e2cc80350f2e017c3cc8bef127e18fc32287a30c22182c1e18791184e1dac006886f0f160b7431c83d30e6a156c12285e104e216f4111867702fa238a02fcbdf0a0600d402f87910b32191444284890dfe0f4c2ad82450bc21ddc684889080bf00d43cb88271d161daa006c1290f3a0754094879d001a017c4e281290f3a29d43b58ca317be1f740c5863b12c9062e094879d18120944275854b006a1e5c286863f18060c4c18e85ed015a10541a9844509fe1e6202fc1290f3a0034604825109d6152c01a805f0316143432283a70df1062e00681290b221e7202fc1290f3a094427586171cb61902006c0350f2e1e843c689dd0f162624377862d001a262c02f876b0f420fac1a9825102521e742a5878d149e157c478843703160a4c1ec89470842077451f85930b0e1aba02fc0350f2e1e344ee878b13121bbc316800d13160fac5bc845117220c94463805f155510de3c6879910ce1dac478818f086e03ea2afc7a107d600d44e7879687d7194c12881290f3a152c3c689dd0f1618b452780350f2e1e442af87990c162a041f58c270ed50fae1e9818f10622e9c21082c107d5157e3c88251006a1e5c5e48c84801b00d43cb81290f3a0944275854b0f4619fc0068bb308820efc45144ff9a121092253c2f90dd1116e0eb818580020342094c78d13ba1e2c0c280350f2e116c2ee814d0f460ad43198913025216bc2d38aab07ea104c19b891c825306143198913006a1e5c092ca2900af0a2415582ad041204a409280851042012c02b823a88b726043d043cb8a9e06521d0cda70df20e8452b435f8fda0bae703851c830b1e3401a82510a9e09bc42c82f7030a05d40a787a1066a193c2a785850b4a16ac2f185e9155617142e385bf079611743d18abb0cf229c2128c78d006a1e5c175835f03a207543ce8541098e009429f858512ae1e4439d80ab10ee09bc42c855b05ee17a42f1814f0122094428e437983aa1e721afc0350f2e0d7c1bc879d0a7e25621bcc55506bf1e341bc835f0f410de63b9879d08b61e321afc35f0f3a074c1bc445b83a60de40a6875b05820b0c46e82f90a3a1b7460181e119c10de601a859112c6302404c86450bda185c1d3883b0df21acc18e80c30f4e0be4204889107a60de422d435f85d600d43cb8025098e15043b989d712ae25842c287a1155617bc49f863f10de1e8c308878b09ee1eaa175c78d094e1e3417587a309ee079401a87970c1a09bc1af83f309fe1d9c3c887a10ab606121afc4f7006a1e5c0ea879d0a7e0d3430442eb857a1e2c666860c84ff0fcc0bb419584de06120b3c27d0f49031616e86330cfa263433880c51449029616e867d0e81024e2cc826f1a562f645e282f105ee2ebc34a8387029e1b4439e819500ce173463a407588ae010c27f83a511a900d601a87a100ea1e8c6c3878d014a0334049876a814b00d43d080750b761e8a03aca6d0ca600d43d080a50f1a01d4049c1b30d2101d632980a50f1a00d43d08093090a1a4447083ff035e246c3c5827d100614dc03a40c5896a2072052c0350f4203246958bc517b2158460183870e7a1b5c1ff80f101261d6c0eb88170b9a06fc14782930582233c3e086e90be20bdc0488c750bce18ec2ad8ad480eb08242af407389ee13243d180f90f3100d6062809300ea00d43ce87731b2203243d181d109ee150443b868d0b0a16ac2d2885904de2aac3ad82c105ee14742048c75010e12c42de86a4806b01d406281d5012636443d18681006a2aac062862d137500d606280750aaa18b46c887a3012613dc3ff8679150203343b581d506be1e4402184570d0202943cc88670c1a0bac0ec807306822e8c24c81670cee14dc01a82ad0c0a2a1201ac1270ff2012c01a4167818a205413f81f480e713dc06b81670cce01ca175c28f05260afc06f82ea80e7183431686010c060ab467980730ff11ffe37780c486ef09ac5d5822c86bf03140498d910f4613dc31680c906be262a052c0931b221e8c27b80cd018a1dac176862d06ee1e44064835f0cf202921afc3190aaa033454083d30ffe0d7a1bbc4570086112c1a5895506ee2aaa03ac0c50f1a25cc53683590d4611343d1865500ea1e620e4c4c7004a13243a98541062616942e98341069607243c840758126132406286a301e201d40e881d50f3a009426387530a820c4c2d280c90ba6279c1a0834b0d3a1e442ad8c9080eb09f44a181af1236082403a803911a125ce06282b50f2a))) (q (q (ReplayFast.packedGroup 6 0xbdc06781750223355c00640a59166272a03ac44b099201d203cc0a510a201e442b81ad10720a0416a82ed0036003406381d11d1621dc346881107a6156c13187d5021e17a42cd858b0ac2188c088410f84d209c4110870f0d36043c14b4263835a20e40528851050201e442b82d51d1620442ad8263064a09941c8c2ff056a0de63ca8333807e234a192c3d310a20cd44ea85e885ab1fac33f885b0dde1f52140c0a510a201e41d68856835b01e442b80a510a20eb403c8857014a2144067800d019209443f58add035909de064825196ea1d6c2e541ad80f2215c0528851066a33ec0d28c7d0282051c6ab811d11320bfc15a8a3511a600e403040a580f2215c0528839130a06b433f864c8447074c60188710d1a147438486db05822194433828f0f8a0d146d681e083b7155406481d3180621c40ed8947039208765ba851c83b7161c2c987c5077106b60d6800d0aaa029441c821d10220c640ea89b90052076a10ec1ad001a010c0ea81db834a1c840e2c2b511a506b605280cf107104a60ea827d17ee02b6067800c814b01e442b81d50252100413e81d3014a02b410e80430317041c52a81f0815b100403c88570aaa074c052800d04fa20441e980c718061a3436d80ad056a250c0ba82631332108443187d5026a21e42b085e10c4215cc14f40ad83a615542818291051e034c0ec89170c3a00a40f089b90a160722052c0f102621c844af82b5015a0a4203cc079146200340bb87eb0b1a029203ccbdf0c7203c448081770fd62f140c5848d0912003434580790d6a1f544b58251090a03420c5c64511c216644fc87d482ef2f7c17c875b16ea2f145ed8a8682a312145d785970b122f7c3598ad50eb610244cc41298cfe23ea07cc8b9018b103c1fa8256816321440ea80b100ba268c0a3814504ee21b2058c0b104ae18a463e40b18c7a231a052c1d514f501ce065800c80bf05444044037835a003201ac78513662102006c05f0f3a003401a8797038a1e2c01b876b00e6075413e89f90106250c0d9891b120208243198a770552244c2fc8289115e1cec33b803904be07c2041c2b505ba1e5417d82911202034c0524073801a00dc3b580350f2e1a8c3d180f9114100de006805f038a1e2c01a8797006e0ad416e80c50f4603e448c879900e60fcc22089f10c22184c49787a0806f02c401b8082818b02c4006805f038a1e2c3ce855505da00d43cb82b505ba1e543d1808701f2057c487852512320a3c148879901a603541f981770f220f4c08a85930dd2076c41d40b180be0de2041c00d00be07143c580350f2e09f415488db0412084410680830bfe0a2439d80b1125e031449c87a301f2062a058c00d00be07143c582a9041a020c144873b0422082430280f1006a1e5c20780b108b20cb43fd40b18c0a00d43cb840f0bfe003413e84430f2202c455583df08ee12e424c8085174e01440ba89c0816300d43cb83330ff5020e006805f038a1e2c154821104fa1e742aa82ed006a1e5c46482ad0f4617f4316863701f21e8455587990b220e740e4897b0f22020c0588e8102be2aa4092c5c10cbd02c62208997081a356c11d408381f21e6401a8797024a111a01bc00d00be07143c5879d006a1e5c01b8289050e0a9c39d81d504fa32e41194037801a017c0e2878b0f3a020c2f9807303aa0aac10480b1006e1e843268cf30cf6161409287a2806f017c3ce855500e600d42c881250f46182c3cc81df006d049602f879d0aaa003417680f917761b3a058c00d00be07143c5827d0f3a1554275886905da24bc4c687a1024a16443d1893b0b8a0b54554408381e215d402f879d01060754006805f038a1e2c3ce80350f2e09f405887a301f21e641f984410872229423888af068220845d9853b082a356c1d9823a8163003433e884d0161020e006805f038a1e2c3ce81290f4618cc0418a750f4107262e485e30482090c147412981e215d4006805f038a1e2c3ce855505da00d43cb865301f2057c494879907e610fc21c834108861e441e981d5139204542c2859119e61e8208ac9030dd617a2052c44f185d01c61898ac50a4d017e08a878b00be1e840528071066a003449789cb0c9e19ec2c285ab0f462aac5788aef08ba04a42a785c509e215da094c05f0f4200344e5867b0f4604541c8878a822b017c3d080350f2e0cd40068e49125e193c3d1858501f21e641e1879117760722052c05f15ba1e82038c05f075a1e8202fcbc5014a017c006803504fa01c43c586190c8218fc1d586f90b0a11944c7823480e30034052827d178a01c402f8035022a16142cb82350412263409287a30c261eda092c67d14490456038854f014a017c00682ed022a19f4092411580e2153c052800d05da0454092c7a30c262af208ac071014a017c006863305ba25d43cc81150f222e043b581b31285045601a879706560efc0948410814b01c42cc886f0f16017c00680350f2e18fc49f86110bda1e8c33e80a505ba25d42fb87990f7a13fc10188f0817f238445a8cb703a21be408a887080e302fc3d180711882049401a8797044618141fa83f70252004446c4223817e1e8c012807300be00d43cb840b0c0e0a2439d80f9066e062e4cb8798824b02fc012807300be00d43cb85fd00e218d46d789970f7a0d3426385d2817f017c0068073016201c6038878a8163) (ReplayFast.packedGroup 6 0x6cc184404f889e392a00ec9f50fbd006e1ff8784802b0a1c1448015009e01e400d8d910e89006e1448287002a013c03c801b02a2181416a874d034e0ffc176801c82a30e2c1cb83950e920ba41dd404f8036005414482870bfe013c4c58748809f0a1c00a82890036181416a874d0ca6069c1858603026203c4348874501921d6c6958bd9178a1abc39b888d0d8a074c0df873101c61d4c28b8d3907050076115819280370a24143801510aa0a24143801507160e5c1ca801b003a01e424f874307760a241438015061a0e5430285f9034a1c843ab82db0f61007600d8289050e00542ff85f90c0600743a480330e8a0b74390403390fa054200ec30b141e1a8c39887450aaa2a040ed83190aaa03243ad822280370a1c00a828907fe1d2400d80790d4609dc3a2401b85120a1c00a838b072e0c341ca86050bf2194c1dd8655034a1d0c3ab843f098201fc13140158c060054110801d0066355c668801b00161004153828104ae0a5c03c8039009e0a8c080857d01a633e41db42a38e0e013a140c2a7006600546ab8cd100160a042ff85f90dde193c0a0867f0af20a8c33b42a78442007401980151aae334400586ef15ba113459c405b84f60bfa027c03905fe0404085889901d21152019c01d04420054302804f05aa016c12b84f5002a013c1408ccb04420074143805b19a2002c12b82890bfe17e433b889f0ba20ef4019881880b7075465d87e4809f0a0400a804f0c0a326c0a3805b0015098e10d83bc809f00541108281003a013c03c82f51876098c00a85ff0c060a9c2c142f5802a0bd4153c2a702810bd600e87e9002a095c1de89c284c70a1c110889f002a007417a8a1704ae206412a82fe809f0a1c2ff85f904c619dc44f85d1009e0bd63f4807d87fe1f7a027ca171031007611082f50c0a0a0400a85f90c06326c0a3805b003a013c005807d0a3215e43528ccd00f101f63028c9b028e016c005804f0bfe17e46c8807904c6298c35285bd00fa31aa17ac2f50bfe262c19242f585ea0c966c8807885eb005417a8d5719a2002c14085ff0bf2098c33b85790c9d0bd61768281002a17fc2fc8d9100f2098c26f867085030054144828085d31134377425784ae1e5214bc2630cf60a5a140c03905010b56227840e852f17fc522864a8503042c080842f17a1098e40a82578546313a110c059002a04f41538d15042f012c119401592d2095c00a81a513062ce200ac1a5042e00e400a81a312d2069c301822109be17fc2fc8d8700f220543378b6f04aa07c2129c723106d088601c82210fd216642dc8519066e2ebc3ef422180b6332210bc015034e06940ba86050bfe180c10b8221167233ec2be800b0fb2238c64d4221802a260c10bc5ff05d226ec005401584a600544b482170bfe180c11085830bf2079c3b1826284a725a410b85ff0c0608842c185a90b4a00540d181a50bf200e40f38733069e0a04129807885031a942158433020d00564b482170bfe180c1108583034a05d400a85a50b52261c59c401592d2068c00a8079102a069c2fc8b55034a137a131c5b504af01644ef401592d2085c2ff86030442160c0d381a5002a095c2c28d910fd2297c3ef42578b4a16a4129cd91167100561cc8197034e194c26081a50c0a17e45c8800f19c61ff4329849f0fc200543d6422192d2069c0d2857904be09542e880790cfe1bbc1108d910fd21f7c1ff89d0844328143fd41bb893a3a420c1c56d0dcd05de0d3800c818b288c0ae8aa8816309740dd840f0bde016450a8253033502962d4801280f301e43c380cd030620e411081770a06029403c8787019600340588685077e0312110c0790f0e060c42b81ad8b66164404c863f062e185c30a81d3018620ea0c1c0790f0e03340bb8839014a01e43c380c3088e210c06d82f482ef20e405280790f0e05dc42b85990186074443b8729088e210c4d980db0c7e17b430b893c82ef20e405280790f0e07440658447001a210c00d89b306ea0b0415f877e814b02942aa854f0ab6214440881770a7e20e20bbc079019a1e1a052c0790f0e032c06180cd001a029442b882702ee2f7c5e287eb0de61f5430c886f0f361b542898817037e03e650f8cde814b01e43c380cb001a033405283c50035029603c8787019a20e4065800d018623ec1d6867f10a20bb413e86f31806268c3ea8739167e029432782570b0a25740e4831311ce2aa2052c6290c5631f2048c5b1078101e60d68843044221440528839012203e403c8ac7020a28bc408834d01a6103c1f285f7030610920d6c22110a2029441c8091121902960d680a50d0603e434888568443029442b8079044106b6052885700f206b44288221813228e424841ad814a215c03c850301f202440d680430072088456b883884431a441ff80cf01921fac006868913ba05340de81bf0faa0ad4396829301a63542048c0f90a06029442b807908a6113c22488111072210c2ad869107fe03243f5868910ce2f146958bd90eb606fc1c387c10dd20e8c39e82f701222d0a0d6c0f9021504a6197874e81f3029442b8079034e06cc50840a5814a214403c80f913ba1f5441681d5001a069c4bc40f981f220e4052885100f21fac459812881f3029403c844f10a2075407c40a580f22a0c2d285ab18fa23f403c8a830b5a20e42d285ab18fa0294137885b0faa)) (q (ReplayFast.packedGroup 6 0x11640908a470729094e12880c305e60bdc135882b02ba262c5d3871884a3063c5374225844201e411280678186300c19c806700ca20aa112c0a50442193c2d6863900e603bc4be87ce8443029431c82210b5a1e044ee882d03b5088667989dd0edd029632789bb0149076e006897d0edd055600e80cd000219820a5c67900f1027602c823313c6082404e413d85121e2205dc0c7107500ce2268b8a8003000413b801c80030074000803309a205fc06484cf14b6033405d828f057e102428e86fd0d82300c0718355132a0e7c18f40bb837e233420482bf1c0100ce00a801d02960074192826d019e003420381db0175005600e80331b0e09dc0668785019e003400a814b0fa5005603c80151212097429082bb0e9225a450a4001803a033c0068033019a0bb424c815500021e143e98d8709be01e44848277002a09742908df705761d24172896900b204f4152821680030074192803302aa000413b801d064a09b4067800d044202ee3d987cf13ee005415d80ba844312742aa81db044208942038792844b233434d42218b920dda05dc7b30f9e27dc00a87cf13ee24cc05d405589e637c2000c01d037e0a3c15a8293093a070c0e981d1000209b40aa80cf001a033417c875b0d522dc4329849907ce126c2f886b10ace15c46f884f70cee14dc3b987cf13ee005405d8969194e01545fd4155803a052e06486e510ee06fc4d040bb810a20547444033806600764fa8d9100f218cc05d801d02aa052c2a78a4f0442260467d83c510b22dd417c877b056a147400a8ca90d421fdc01684f90b4a089428a83130ac626e44024221817600745278837040b2f6c5e28bdf16ea129a0a5c0bb001a267c5ba80c70296310c133414b801a055445b8981106d02ee16b883713ea364403c80bb116e053400682b504ba30f43a6805913be066c4a440bb85ae20dc1e5801c8147074415f80c7064100760aa822106da0bd40128d9100f213dc2be80a301761fdc00e879f0e9a0ff43d589f481770554110836d13ae08840aa80250afa0db46c8807909ee14cc3cf874d015602ec63682510cf102ee1108155004a15f41b68d9100f213dc299879f0e9a157441b820504a6052c3bd819f08a61f240218289154202ec08140a382aa08841b683930aca0c9c2d783b1040a1dec021837b04a6114a00ecd9100f213dc0aa801d0c120884012857d06da157417a82ed13ea23b4303838107fa1d3428b860d06c60d941b08769050a026c0518cb5002e26ac006401d9b2201e4299822102aa00942be82f509ee0bb40f2874d054e1fdc1fe860705120072153c36d004a0c9c28b42818b0a29f2110c80505da364403c81550ab6009427b84c704420d3404685bd050228b472985e2850320146c8807902aa0e0c2ad8221069a131c01284f70ee61d4c2a089bd106e1614293845d116e2f1432283cf0df108866c8807902aa131c012855d07060bac3bd819f100a156c2248281106e088443588b70f9226f4551800d054e2c82140c6791326207c14087f685d720140aa8d9100f213dc2ad834f100a05542638383004a0f3c1eb82eb0ee615044de88370b0a11745e288b70df21912175c75b16320baa1c1c8051b2201e427b815507a6156c1a7c75300e2150217acd9100f218cc0aa8335106e21ac3e44221832a20da0aac15504410aee10483b4844320cc15d877b04420bd44ee882d0f92003412e874d007201644ef8d15003e07a40258a0484430aec3bd8833044200e417a834e844308840f2838305ea1d321c1c22103ce07644168293001a034c690422185ea08841a7c74d0c1a27d2110cd9100f207c402589dd105a1f24006863305ca046c11082ac85eb364403c89dd105a0bd43e4415382a61b1a15dc833057620dc11682d79b220af65378078845b063c179818f058208b4061882a857706b4419421184222a62037c2930ad60d0c0df806e816309740588633187a109c50a819b09b613641048a410ce10ae630b89630c7e16643208461018617c40e18688840712cc03c4141828204c430c877902d305a4061868882d30ae415d8001038205a414f416d90de0eac37c4169822e1b2c1ba86a8828318644f240ef857a01e201dc451007502b617688b101de041c329884f089a00140b683f1028202b4419410781de0bb4083800d019e20cc60888b1127e16641f889411285041e07781a50c7224fc2cc894310ba167c237883301061f3a077c0f105da01e43518203109e19f40778131034a1a444198a67101629345ef8bc517b60e1c34586470db21bdc34e86b513720344014802d000202bc469806700ca075c65b82d681df080c33e86a3109e003407789db0f9d03be351884f040619f4006848d05ba03bc405899917be031c0ba81b9128503be00682030cfa1a8c42780cf106611440218a670862041c60082fd123603bc640820917222342087c9b907a6043c191859b0bd105060d28bf711320c0c0b481408033032c06680190019087e17686131822087a197c47908d5087e10f800c85eb14840064147828e0032174c14100190b6e2d38c388547127c420404f8c9216ac2d2804e852f12bc2168476850318bc299875884c72f1406186410c8a17ac30b859714ca14ba12bc4f31a51058e06d882e81db058c22380ec84571e7c46284c90699088e0cf84491215069e6c887e482a3) (q (ReplayFast.packedGroup 6 0x1e144278841018626cc06d81d305a61aec14943bd909e36443f481d504fa11bc3e989f9184e210424f81b301060bfa1dcc83706a6213c6c887e903aa11bc3e983b90f0a26a442083f3088a10c420c808513be356c20843b9909e074c41b8d910fd2030c60186930d1a0ee442089b30686036c233870c8773032c2758353082e0ef4386802b078206341ea8c5908420ee21e0c441006e0e2a1dec41709d620c401584470a4a31641dcc3170fb50e2e1c58414874b26ec1d243b7889e0ed42fe82d4876b231c4f4439f873e0c721d9c2e3076318b44dd8ccf17160e962d483ba873b0b8c326438b9ab6051a1c1c749023e0ba200ec0cd00390e0610181c305750dee10181c30aa10dde01f825184a609440424375842a08445fd4371843a17ec10a82110eda02320b7c44302dd086e004828a80ff0e6403f821b0a3d0bbe13f82ef09b90db60d2830886c723b44d741b187e611040e18203036223aa1afc25d010a08b43f481d506be120460481d3018e23021afc053028908b6377864f045a1e3c0ea8cfc86ab014c006434f9ab6051219cc20f0a6a2112106c5bd15510046106801102460ac2120c2410bcd0c962df85e0864327a42f7416f84fe13740b782dd918e0b7217ac43b05df05bc16e42eb823e1d12172c11f13a506ae0d5804180820f7402980a882870aec48a82b88263046c0b940638262018a095c131025500360a1800c828b051400641ab835600320cbc197001906660cc800c80a7014c006405980b200320d4c1a90019068e0d1800c834b0694006405d80ba0032091c1230019047608e800c8237046c006413b82760032090c1210019047e08f800c85c7194c33f42e18ca6240216fc6530d050b7632984c080f7194c03d42db8ca6175a163c653098501e633b8078857719b403c42b98ce201e2159c66f00f10a9e3398078850b12d403c42818cfa01e213bc53300f109b625d807884cf0b8c03c425d85ca01e2129c2e100f1094616f8078849712dc03c4249897a01e2123c53700f108fe16e8078845b19a403c42298cd601e2112c66500f1088633d8078843b13dc03c42158c6201e2108c62f00f1070e3058078836f18cc03c41b1888622720d6c62700f1066e0678214831f0b4c6b2404f866a013a0c0c55b137105ee1f483cc82db18dc43d41698c6a0842008c287002101460288e0282c313e416d414189920e9209fc2471ab904f600e87de825b179c2f183d30b32203a060c2810c8902c61258ab6813b004c37286b90dae116a039c7c10ebd01be3ad821c80cf066c00640139b120274066806700e60bbc009801d1abe262c4a88078802702c404e80cd003a01cc0c0800d05de05ec0ba82b50026019c3bc87d3018201bc2238b9f066e368c0d88c491082104c1df85850a8e131c1f285f7101e178c1638d050b7a294403c40c1837a0dd43ad877e80df1fd42238841173e17bc3f987bd023e203c06082b3027e034c0fe8047045216142cd806f0a8102c6066801d00e606040068175056a004c033812d056e1f4c50a8b9f128901ce15b8073058601e2039c067130e04b400987d3056a0274066801d01e202c4039412d819a00740788d5f0149027644082b5161e09ac0c783c506ea004c03380cd003a0bb40658169075a137c04e87b9101e156c1e98ba7084212640ae86730d3616f438985e10756125a04ec4d1133212644078cad11ad004e096813d013a032c00680cd003a030c033850301e2156c15c8bc502da111c0a080131c420cdc34481bd037e070c1858a330f9623e42a04141819a050209ec09d0196003406680c300ce140c09e81bd0ab61a240a0c26f115104f6066801d00ce04c41fa845d178a05042cb86f913f604f20a0c3f5127e04f603c84b119e2104c0908906813b0274066801d0186019c065800d06ea0ae45e28141027a0fd4209833702c21f0c0b6c16d11c105863fa8848828318e40de887710760ce42cb807910de1f0c0db825c827b027403380cd003a2f1415c80cb001a03c409e886f0f860504009826f1095050600e8a290a820f2c519413d801a16142cb859914521be451988e10f85045e2588078813b033400e8067077e0dc2033c06703aa019c1e2809c81df29340ca409d81960274033826f130e0dd442c80ef109e143c4c58ca481df05ec2cc835f1c0e18fc32282490dc62b3204ec77900cf032c00680cd00ce08840d6884f013a030c07787cf0c322be4470886f0d120eac0e0829f08ca125408b86cd0e4903be066801d01e2097409e80ef0e6102760338221035a032c00680cd003a063c44082f7056a09940a087cf04ba30f4112873100b208cc11d857f17f633440a28161013905060338221035a213c5ef80cb02820032112c63104ba30f46538c9d19721cc20d6c22d035a019c11080cb001a033400e80f1047e1f4c12e897d14661d24077ca1503360b8c058406781de019c03c4169952601e2077c07901960034077818f10020bdc3e7826502d20974427893f027a16144e8873081df032c00680ef0f9e097409e873100b228544ef819a8443033400e80f10c4e02920b4c0cd003a03c431680a4802716bc2d38012814b08944c58221044a0944052864f05e60bdc13582530b5a0dd432983f508ba18e406588c7001a25f43e78af902d21dfc3558621037a1cbc3578abb053a22f424c841708ee) (ReplayFast.packedGroup 6 0x1f3c30c80910f02030c3208bdf09120ba40868bc5053e070441d41418fca10341ba823f07e1011e3f2804703520664128881d0601042e0e08182808f1f941cd80470fc90376019884f020e1f9205bc3090fca00dc4a18325106605043f28281006e0ad416b87cf016e1e04019884f0c2630b406e40b7889e1054163810b020a0ba41b580b7134a005a16bc2d70f290c963f28037085905060a0830980261e0417681a70612104419287ce882305dc0db83f192260f6e1748147023e0fc21c5ca4d0a9e114c10e84e109ce0acc08b83db08210c96019832486130ad40a641418fca00dc0a0839a858f113c1c541418066213c3f2803706121f3c219883306aa0ad430c8a5902821e0406ec9b3107a110406e4141889e105427082e9028e05c44d284711ab6050416344338fca10b6019859f109d0d5616b825086131f9401b80a285af014c0a340a3935a1f92048c033020e213a023c253103a0c22019c0a300661f941aa804710b61f3a023c35500661f9416b800100261e0442c82b5130e05d41378d91035a193c0a38585008e024451d845116f5028e01987e506aa09bc17b80a302990f3e009878302990d5601987e506aa0b5c1e780330fca0b5c0008d91035a26ec1aa818900261e04216845105ee0994463899117f510b606781890026202c4cf8999029a09cc135848b0582147437f86a1064610ae016818086ab00cc3f28d91035a004c3c082d7000210044dd864f0b522fec463895d08a20d3c091809d0f9d0b5e01982d70fc9054e0a5864c806700cc110844d085600cc226822105da127c41e8355085a054a217c57b0af217520a9c0330442113424f842f0f9e0b3449582190a4a054a217c78107230694174811b11320e421aac03304420d54214c46f0f9d0046143801086ab18b467989bb0b522fec091822f03521f1c08788ec845f048c1aa800d0f2a08bc1544033806623ec214842b81961e0424f80cf118510a601988fb05da127c41e842908561e04216c0cd106600644e7880a885710a447d803306b202cc3e744298ca216a42d88b8b17f510961a584c908ae035c04681e70af20b6a056c1a90f5d02464058a4d140500ce17680ad0f0200cc06688330e9600644054033806625fc0488bfa882309dc5fd40a1836e0a9c15981c30141103602e814687fb00dc4a143f180b21cc21f7c54f0b8a1d521f5c7af023602121f4c1a901090f960da8b8287ab0a0c12843cf90fe1f3a12ec1b704ba0f321adc1b704ce0d6a1e6c11b05590d46029808483df0a040d9803f04a20c1c44c827b03de0a14153883f06a2237c10882b887871a6c2cd858b0d650f0622482851ad50ef61de80130f090ef62a584eb14460d4c007855701e20ef450c89b106860b0414681dd084a0fbc601895f0a3a267c1ea8d3c877b364442081c3002a11146718e5709322e9c0ba8189077a027c3a443bd856a0adc16181b712250ade15b87d2864b21ac427410f8bfe26ec02c864f028a16a4091800a81fb004c3f040eb804a087453e85b904ee084404683810699027e02c81468107203c04187e9002603ac17c8189149e2dd404f87848107203c09480cb0f0a020c3e980cf018e03f40ea81d110e2279c43b868d0e021a741de810f030e00b207ec0c7019e0c940bc818702661ea407e851d0d121b042798714864b0f4c094842110c60f040e98c03107621e419243c187a6108443184750f0a0ef434486fb03ba1af4214409f81fa1aac38083bc8107203c04f850303aa033c010827d13f220dc74382e1010606dc48982ff0e92246c144835b84120aaa04fc3d30252213c1ad8069019e031c0e8887110ee1c0404f83bd906e0f4c09488630eee309c1a1884086b709f44fc82e1036e08fc17f8175123626641048487055615bc41b4109901e213c084884706b50de61a08bb702050d6e012880f0ac60cfc42087850a7e20dc1f380db052629a45038341068e035c384821d0dc226cc16986571b9a0782084c84f101e07641ad884106f20ef40f381d91d16010c14980d30212067c5174109906e000406787e9034a04221dec1e703b20ef474580430782114a1dec1d906f3287c3c2435b909e01d41bc4129877a156c4078555109e3a2c41b854f00ea2104021835b08a605ac3f48d91043a033c0bb8a2f0206206c3044075825201d20b5c04302d50d6e2ad880f0aaa213c2a780250a8e0f0c19f8841108e1e1424f80db043a18241a08a0706b50f0e2ad880f0aaa213c2a781d903ce0ef47458043078300043f4891b0ec10ef62a7855b101e155442783798f0a14fc356435b8a7e20da162c2c51235093e41b826504fa09ec44c891b0292299c407855b07a604b42f485c90ad2166c127811b05d1093e06381d1017621dc23e80810a3903d64278d9101ea1fa40ea827d101e093c41b835b0f0a032c1bc43b980a601643ca89130e920a2408f87ae86f3075413e83b905c200dc0a382ff00a60de21dcc309060206a41bcc2b50f2a0e243e9435b901e1fa45d0804308ae29ac24f86ce849f09f406680cf0f0a06941b682e1101903d64278d910fd203d40668785019e07540d2827d05fe11bc15a83790fa503d61dc83c3082e213c1a98837077a1e1406181d310e21c241a4868d1b221fa406583c11392057c386877f051e0a44292824f01ea19741ad861b0f990f0e41b83b9077a))))) (q (q (q (ReplayFast.packedGroup 6 0x155406381d31806000c39c86df038e07240d181e105260a3c070870f1552061c473886312a5071e2c385930a0e21e43ae8c8a83470f4c0e485e90bc207842ce85cd052610740e340518aaa06b402889bb156a193c4ae88c70b0a0c4c2288b410fb20f4c0c082450bd217845fc85cd04ea1bc439f41978ee201cc09e8c270fc1001e00f8073027a005c2aa81ad1376193c2c28cfd07ea2574463831308a2143419e834f058e001c0048123051501ce066807282d306b410e80790b7a275455440738056005c039801e825f03240e98c03107621e424181688163068c0cb808480e7033c03984eb0ee204bc3ec82170f7e03240e9887101620f9c25085f10f8a188c3f789948163155406481d310e21c24601872909d621a41a289a71b5a02c43e28a490a4612b42348623053d085e023813f0e8a01644f58923060a2ad209fc289006501ce067877100e61efc2aa812f0192074c601887100061c2436f8347042e078409f81c905920a643118878842f1a4c361887105260a3c07181591ade27b4250883b10f21f140b4c31b16a104be2aa8319019205ec0c081d31806279c43c869d025d01ce0d6804700660a24327874519fa016418240518b5205a200fc05100260144015801700e6085c41684010f0a27740a6875b16ea0be40e987d30a3a257c02386dd015633843a481e100b200e41de801f065a203a10bc02b002a0142039c051005601cc00b4171847608d4029805906ce342a028c02b09be005c3f48051064a09ac0b88401042e12243ec85911d0215540e4822909d61434604831c845303c410e845704ce1f8422184dd06960ea411488ff0119099e0db89b3143e0ad40ec82b3123e16f40a48aa8842f16447408555176238ec18e82d907a206340be820d92ce17a20b8c02b019606dc14a80170b22155419283d3048a17842de820d0fc2070c15982bb02e2099c1af8085054a014c10b4325805604f443e801684d71fa42c687be80a309ac09e87e909be0b442c8877110de1efc2aa80510fb21cd4192808f06a30724747880880a3011c228840f0c0a17bc12e832d00a10c960db83d3174e178424c85bd006617e415d426b90fa1fa20b4c27702d100ce1358032860b048c0a242d99d02135471d839f176101ce4b189c5029a185c30a8489058201ca163c4e909d60874303426b834609720d0c555002d00ae015828104d60682119c27d04650af6140830704ca226414282a70b7a1d5214dc10d0edd06d60da844f1a9509ae015825105020f92086c6190536190c086813505d108ce01b830483ab08741088277056506ae10a8211162503b62208203036203b42704183850208fc1cd402b857a00ac009802b03061e1400b85910aaa02644b189c5116e0f3c0a683a70c2e1854139826b05b1060e00b81d50056005c119882d0056060c227817716f6053415a82b703560b1a119c23303070af40c143098b7a01e20c1c01700560c2410181c3027a060c41680cd019205343ad8c03056a0b0415b851d036e09cc03c82f70b7a355437a4309861204f20d5c1b7079a097402581aa8613050442083e70aaa20b4064875b10ce300c28e8273079e142c43c8507132a118c2f8425d84ba0d6c04242fd82ee09741ad804b010a014c1ee867485f70ffc09e41f190d21ba2015c02b034f075400b402b80561fa40a587d68057069c00b82fb0ee210042c8855510de00ac04c86450186074c411402b83920bf43f089b3143e036c0ec8309005200ac0f8871f0292012a184c0fb11ea1c7c1eb854c85fb0d4c3df81b70386080c1bd81b10682003c069846705220a4c15a871f03b201e40a484fd123d08361a987bf036e005c2aa89b3143e07641068265009617a40a483d70e3d083615a81f303e20084014821d11ea083415942fb834e08ce00b844f082a0c4c04c41a7802e060e09e81419b96074c604888c821705dc17440bb890202ea083cb090edd03be0a581ad04060e042708a89057102fe3308784816f060c0424047836e0042019c25d06b60d440a34017808e00cc42780170196041c3c040478066213c00b8047091a1f940c48c4b09aa177c17b4047802e011c0658780808f00cc4278047020e069a023c047002e00cc427809d8b32229a023c0470fca09f43f28281002e032c0678781106622c4227830708620942023c033109e22dc00bc017008e00cc620884e802f00cc4278047002e1e04413809d0f01028643785a10b1e02fa04ec0130fca00dc1408033109e004c3f2804712d61f3c11f82e9060a046c44c4091806e0a0411f8302802f011c04887e5002e00cc391884e802f011c04e80910fca00cc427844f153623fc20a817708020f2c0ca80ef043a151c01d8859145e0ad439980d7071608941b08016813b20cc019884f07fe011e0238d9101421f3c02380b70002100404e40a1808e02dc009878105da00cc08581a3032e0214133820903060aa438584df0141042e0db801107b5028e15a8942808f028c02380b700660b82051c04708521f9405180dd83520664042879504120aa409d89de814700cc42780470c26028c3e780dd0f02030c577893f05d20434085829e808f1f9402380b70066213c0a081a505f60bf40d481990f0202140c187cf0c321b545ef80c3178a20ec35781c10d9a2cd20c1c209055204ec11941418fca02dc019884f0282) (ReplayFast.packedGroup 6 0x25b41da8258804f068409d8003034e04bc3bd81a5093e20bc4a182b5121e149414781d9004e2014092802911a5049609d83d3002e0d740c08349062e2a3a032c27b0f0a000c09d849f0efa04bc3bd801700ca1dd42ac812484cf103413382e8824b000c309813b002e16441e98cdd03921b540dd81250bc1019609d800300ca110c22b8199035223fc500833e84f704ec0d3800305c2071a133c123184909062288445100d054617187d6825f03240018017027615541978c03025e21e4276861b080a2d020a0c591002d04ee09d814102a204f401b81a7002e000c1338dbe8347017412041418346050400b41a3800636440d181510fd2069c13d827f05331efc148c003034e11ba13fc62d0022083213dc003034605440bb826b819a20920d6c0cd017d054600180cf027605440d6883682a309ac0d3813b04fa11340a88c1484eb09f44a182b5110e1e5207bc27d01ed09ae09d8261819e04f211cc1a70006005c27585c510d22aa206fc0df0b8504ee0018017027608e45f680030346069c6c887e9120a13141db87448473000c00b8bed0276068c0018d910fd21a1400b8555104a0efc0d382390f7e2bbc327858519fa253c18981d30a1a13ac44d4239877e09ac67941a3842e098209dc13b0472005c0d18003149a113c6c887e904ea33cc3df8003002e2bbc30f87d9059a0a8449588ad0fc22b8c20d84a5083e17c445f850906ad09d60d3826b918e33f211cc017149a068c11c4267889a217209dc0031b2204ea08fc2e9028e047c02c84268277085c13087e9000602fc09d8003034e0ec43168cf3074a0fd420784d7150a032c0914261802e155411c425b828e1034120cc0d077108e600181a701ea11342378b88835b184c0d642178346005a106c14705d2016417540c5802e000c2aa85910c26069c27585c512760314573413b82761efa0f0c2f5086906be0428209055106b64b1801683472fb400140358fa60b34150803483171a6c28e868d0dba078466a413b941a0a843f0402788ae0cfc2a1802704c20b6a08cc25b05b5043e2ea842f067e097c16d410781961e1206ac93f0005019617784dd00a311c4174402f8386085412582b8805705f40c684cd0419000e0288017005e069c001802b05da019204cc13b055101962c8855510fa2c240e481d301aa019424e817d16620a745d389110131035655480d5031a0f645fc851101f50356236810e80a300bc015801705a200bc0d380030056005c02880d504fa041c11f80b705fd035658481a50232069406a41198f9208fc4a140d59286299c128840d07be014c34340b7847e06640d480b680a3005c017887d005500be01780cb0006069c028827d005e005c015878503a6068406a80f7101e0f4c0638c030d1a1ce435f86db02320a3c07182b5034621e44a1817510c104660f085c9048103560d780510056000c0d3827d01aa00ba07bc4571741035606a808281b30e8c07140d5808611440c5402f802e06bc028802b042e1e1400181a1034e00bc08c83d30186074c34686db01aa0a4c568829081ab03640e980db01aa300c34687290e0622f41a480f706b904664078457035a0a4c14881d9049a046413e80c3177e05d40c6817d081a051c174869b16260164090868d037a1d22017c1af00a2005c10b87850056000c0d0840105da13ac434802f03a6030c11c8c031c7e099c3bf8229893a2e9a079c0d301e626da017c4eb10d2074c0618c030d1a1a7c11c8267045203ec032802e84cf06340be8145021d08e606c80f30453074c0618a3f10ee1dfc39283d90842135443c8d01092d046610e802704ee04620d7c229035e08b60678836835f08a460a81a70006088442e896f035e0942114c051106e085c10dc0cd0f09085e00181a703f306944a182b506660942089c2b5022609420e3c27d06d906b606980db04fe21020cbc45714ce246c13d82c482d306641f441458e1e20c2087c71f05210386065877480a3000c00fc22111f5002e0d2822106060f541b64003834e000a003c95d0ff6391c20940038006001c4168016800f007c00181ad0016001c0528154800f005c2a484eb003e06b4028864f0b0a001c28685f71791029e0e18059047208ec2c0804b04920aea039c39705120b92005c01f000606b400b821d00a215540528007835a193c2d485851376005c003882907ea231c4ae83130a1a0b1c228834f067a048410d4007800e00cc00587f480a3000c000802a804708741fc824b069610fa003c1230066051402c88ec8007005c00184eb003e01cc09e8555035a193c2c281f919f9000e00180cb002e00ac00180070fc203c400f8073027a06b43278cfd07ea2a5c22b87d70aaa008c3df8b3f1366287c15a82c902d212641128a7e804706b43278cfd024608b4156810f0fe9001e015800300e604f400b801f0aaa032c1f9821d035a193c2c28cfd04961e3c26e81230fb21efc1e980f10aea10fc1a08b3f0bd2091425f400380e6007c01580170ee2001c0cb800309d604f42aa886900461efc06381d318061bb40e3850d00a2254c1e8848b0bd2020413a405189d60fb44f085bf0f99008e2aa8417004606b431c8295137601443ec8451008604dc275850d06260dcc4a783e3014e264455a405189d60fb464289e111f20c5c2df81dd070e1d7431285f080071dc409e80510f7e)) (q (ReplayFast.packedGroup 6 0x8e2076c0ed024226cc161801882430c7c49780fc81db0c7c009892f0fb103061fa8441052d01c6175802505660a9409d80c10eea127c2ad83d300e21df2060c0e5054a0bac012813b034e08e415981d7066a004c1fa831f004a127c0f68019100e0d8c3e14071899201c2035c31f0c9d008631c8021001201ac159821d004a0bac0eb8c69034207940a385ef061602ac1a6853903620dc405c860681570bac10e802501330cfc046403b85020acc175803a80d7008400482b3043a009417581d718d200d40f2821507ea026408b88e9072901160228281043a009417581d7006a08541fa8099022e23b415c847704a602f4095404585020acc10e802501da0d3417581d7054a011406b81e50615008601080090156209c5f78bdf0ee201ac1758489018102ae05a8771019602aa05ac75b040902ae159802505d6075c634803503ca17bc10a88c7072a1164090824b08ed008601282b30042209c5ef81b905d6075c0558747067e08aa010c021091a0bac060402197be2f145ed868b0da60acc01282eb03ae01141528197037a0c2a004c009004202d213dc55b03290416227802505aa23f430285fd0bde09ec01a832b067103960048825002600843f44009801200841a482eb11fa0acc0d9844f004a0c140d08141047215e4517822b020a07cc3a480e511310d2624f8c2710810cfe1758025059206842bc81470b7100d60d0829104710026004833f0f0a032c1598349006e00d4159802505d6075c16481a1028e16e42bc822b07050d264078129004a127c1e9884109920bac1a3c2c900e20682028c3f502460144542433f9882002601087850012032c19f40098566002219fc2b3004a0bac0eb80450e910c962c282c880ef18dc192400980120bac13e829100ed07be012816d009a1f0a03bc2eb04561da403b82da808b0a941758291047209f401281d702420ba40cc81a9008a02140f381f4800707bc00143119ca6000a084c311000501d603a8002802f005c084404f809e000a0b0c16100050306060800280e301c4001416782ce000a19ec01706dd0cde2d68002866b1dcc00141e383c6000a199c0170eed0cc62a28002865b30e4001432b9106000a194c3ad00050c9e4e58002864b102c0014323954a000a13cc27900050c863b28002863f0cd4001431d947a000a18dc0170d110c663dc8002862f0ca4001430594fa000a181c57d00050bd6745800285df0e4c00142eb898e000a172c7d100050b663b18002804b009400142d18b9e000a164c54100050b1e41a8002858b005c19142bb8c12000a159c53f00050aa629e8002854b1d4c00142a19c16000a14ecb9f00050a664f980028523275c001427f9b46000a13dcda10005096e551800284b331940014239938e000a11bc6990005085e646800283b72b7400141d792ae000a0e9c8bb0005072e2d38002834f169400141a18a2e000a0cbc01703ad062e00b831e82df16bc00141518b56000a0a3c3310005050619b80028277145400141378a32000a097c51b0005049627d8002822b13e400140f7864e000a07ac32b000503ae2b1800281ab000c22281a50832242c44c81e70d31031600184c704fa07ec1bb83068133085408b83f506f900ee00180250a2e0cc40754021800600942638e53127d005e2818003802e36440014017825e00ec09e80c50006005c0d38021126209f40ec861c804304ec097803b018a000c24f80d5100a0f4c00b81a1004206ec546809910f21c141a4850b06ad0356097813d034e03da01dc03b042e1fa414c813b034e0ecc001403b818a00ec09d8003002e008424f80d50a960a44277860f0d9d0356062803b002e008414884ef018a000c09d81a1184e127c0108197100e0f4c0dd8a8d026e026201dc13b0006005c010803b0a9603d201dc0030276127c010803b1822210201dc13b0006008400b803b01aa156407acc1101e90356010813b0006304440740c5804204bc609813b0006005c06280d50e22068424f81150b2a1b3a08ac13b0006031406a87110342127c3be802102de1dd41e981bb151a275404cc13b07a6000c24f81a70bc2026408a40d58276000c01080c518221e12062c0cb004102662e080988043008409d81a7000603146c88150818b049401080d5018904960108141018b000c05acd910fd102665fc8124804302d404c8017004204ec2aa82ed018a074c0c6817d039208e40c540998006005c010813b013204bc2c285930b0e193c2ed86110cb6030c4a640b5802e008409d855505da069c05a802b018b000c00b802102761554176815f0472005c0e98003027615540d3815f0392062c55480c307b21a3426986db0cb23a4a05ac099002e18e409785850756161c327871b0c22397204cc017042e000c04c854b01e902660108217000602643e981cb198a17240df889a8133069c0d1825b033206a44ef808480cb02d43644027833206a440e8795010a082404c82368043009c0d3800300ca18e401087111376193c2d48c25185a076a010c027002e01942a5813b0006069c176812f034a051c24f8931128630b436781d90f920d4c3ca802100a60f243434065804e0bb413d80c50f09009e0d3813b0006005c0328639004e051c38889bb0c9e127c2d4877d184a13241c681da828f069c0d28147013e09646ad895d082617f4190425988a2) (ReplayFast.packedGroup 6 0xd4c00b8c410b3d008e00380250f921dec16689b3004620ba04dc3e701b6373409c4097800a0d4c04b8c41002d025e01b82ed000e0b2413e816f0396005c038806183261fda011c4c906961762002c007004604f400280ab019e001c000821d00c203943ec406180ee001c000821d004a0c0c1778007027a02f43b880750fc201844ca8313054901860588335000e04f423c848303b62ad4030809b0f7e0ebc064856103a2025a04dc2eb063e00940b6812311da23bc00681e5013607ca05ec0070167033409e40ab8046001c000813d004a1fa4175808d834204ec1898585090a28245104023800a007c0114063893a0b2c6cc8ba6805303dc0974023800a001c0118063043a00a406783ff1082005c1a9834d08aa0aec0ec829301b61e140d28a2e805301dc01480cf011901de10e82470155018e03182eb1bb2005c09483d30166161403b40b383920f1c2f085bd05ca0764147829302b20ebc28e40778b36162c1d7856100ee05ea042c1a5047e0bfc44c80e9049204c2031c063019e0214046c1f904350216242859f02ea069406689990ee9018e175802506a6175412380170053033c0b4859e8047001c41b8007000a0874011882f00522f7c0dc8ce11a5a07641a082ba80530bac10e8007004a00a4402834d004202342c289fe805309f4003882f05da087401281670ef626cc0b1829303b209340e982bb0e6600a41a083650b7a2fa407d85a30662063426585850dd61792011c0070046209c2cc877b12d6229c1c887c88047087400382c90b0a05bc0e587f7042a092c01188050ab60f4c43785e10f9216f411f807880470aa452a8022800b018c002831f0739018e00282c900c6035c24f80f1066e069c0a8858505da009417580cf017a284c22e8085100e156c0594085834a0c0c0218925184201860308085023a003205ec4c901ca009417584c9009a01d449387c303de030444c80bc80c7035c03180cd0709018e00282c900c6127c19b858501ae03b42ad83d303760cbc0e483c70bc2222c18a8bc081db03343ba40d7800e080426482c900c603944024005800a001c09e80150fd2184c1928a2081670f4c0dd83c701ad01de189812e800b01dc00380b301da001c0828837019e06941708004820b30441c840ed800e01dc53980070069039e23787c88043001c13e8021066101de164858500ee001c073820114be0a8a073c2eb04fa3a1c02240d78bc20d4463d8bc08167035c41b87d3019e02ca06bcc110b7602cc3e440c18c6e0fe4560819d01d212e40938172817b0bac7438a91046d01de00382c90b0a24fc5394071824608bc0d481990f2a06ba031c02508490116003802505d6043c12d403587fe209c3bd4021867608ea005c31f008900264ee87c2800f001c00482b3006a0d3410e831f004a0bac0eb82bb011a079413b85ef04f2002c11c82d102a21fd4414400b800e0874004802505d6075c01a82b3069a0aec0f285ef04f2023418f8395017a1e3c112864c800f001c004800b025600d41a68021089e09fc4828063005e0b22031c2eb07320e5403b831c806b309c010402f82a2069c1dd400b8012001c18f82eb05c60b1c5c581650775001e0048021000e0884005844f036602e4027400b800e00bc0048221043a01c418f8021004a0bd417581d706b2002c1a682c701ae018c04683df04be1a1c13b8251010a20a413682b8805f001c010844507e609640048221043a01c418f82f505d60d6400582c707be018c3438251005e0754414400780120084003844f025611340d9804f09ce1fc44a74007800e0024038802105ea0b240d380350133127c40387cb016608640998135133100d6175831f004a13244d7803501320a2a01ac021088a132401a40998f3e01de0f282db04aa07ca01aca1d08320b72003c009063e24bc01a80710042009417a82eb03ae0d340358151034e0f7c00380630d0e1e5403b849f142501de01282eb03ae01c4004831f12ee23b418e81190555001e18f81a5000e014411c40358042009422284c907e601dc12c803480e30cd400440358042009422284c90fce0782004c00900e200d410e80210132067c19f80ab83ce0b6204cc02505d6075c01082f5089e087419f80ab03421e7c1a680e7061501c601a8009013203043f4807101ab27743e940c180e216640764071836e0874175833f004a023401082f503ae1e7c038834c8133002410e80c1006a002410e8c8105d6008417a802501aa0d3404c403f82de072c5894035820a002401a87d313ba00fc3f44035801200d2082c147020901de1fa816d00ee09641ca41058042009417581d70209051e004803f006a0094175831101db21bc05a87be806b087401282eb03ae0a94306803502da0c2a05cc11709c101c66db89ae807f0874010802505d6075c13e803503f607cc1fa8215007e079c0f2860704a2021448d8395017a02e41368172808b05440d38d9c8077050423d402180e2008418f815300760874022877501cb0f4c2ad80e4808b009417581d705de0c8c18b874680770cd415980130032007c3ec402180e200843c280130fd203b401d80210f0a004c02287e881db0084038821d01830304407812907a603961758025068d03061a9801680e3039403883350256030433080ed02570c843dd83bf05de069c72540c1863e265c060812183b6))) (q (q (ReplayFast.packedGroup 6 0x205c0ee80f8807709f401381b7007605bc0e58071124d00ee489823b00ae016438e4007800a00ec003854f007a0ca40208005004e033c616804d87221f0a024c2350412246a01ec007004e012400285c50a9e00f40764049865200ee0028007004e153c01d80490082203a024c6130b32288201dc2e10092009c01d81c680930014003802705da17142a7804d00920f4c2f380510376063c3754051811e23dc10d4049804e203c10f8050807701d40024031901e209c3ba4007800e00ec0028027006220142a98041065100c6013832900d600142a780f1093e031c02081d10482201c346806d0d3e1c3401883d904e201240c3809480d70ca40138c2707220262020c0050b8a00f201dc007007600142a785c5004e0ca4070803d87a638b45dd403b800a001c18f802700761654402403b800a009c194806b0076076c020858502a22eec49387c311da00f2003c007106e310400288371822184c073827d01ba29641708a2680ef0d0c1994007800e001401380759822020a003c00505c2009c026827d00ea203c5dd8c2d0b0a001c3e94075800a09f42e2843d0a9e009c17686131276314436a82b509460e6c0b480dd047a2aa42c28589046a2aec55f82070bce0094045831318b2014623787c2809b00142a785c5188204b44078227177500f614e8123015a0142013c027008603ac5d081f7113207640ce8760804f009c0108027003e00f418c8385019a080201ec4170079010600285c5087a153c5788aef09e2217a01ec319182a00140138041009a30b43b7803d00cb0c7c32781db02a23092026c04106a600142a785c5087a057c06181d1147e1c241a28ba90a5636b416987e308e901061948026805307245544027804e00a40b54027808230540134041806a00a60148041004e0bd411640418052009c24689fd02cd00a60148027182a03ac01380f5091a19142c2812e8053041c013c0290156009c3c283190d59009e014802707fe166449f863f0122186418c87c8804f00dc2cf8026806b03d44a54027800a00dc2a782ed0082184c2e2893b0cb605740138585155d009e01b804101d604bc07a802701cd00a601481a501d6010c5618100805300a4032821b090a238452e40298052019410d8401006900f6002812312ee0e64075804d00fe0e5444c803d03ea07a44ad8cbe809b048c31b839901d60494109828707d60a0c4b8895b056100a602681a3000a03ac13e8029126e277c60681e903ea25c401e8a370e910136032827d00520014075808d0bea17ec301804d024601d2032c319000a20dc3bd882700ee1f2430c88e1167e2f7c0618489063611d40ee81c11c820a4c032829e80ef20dc3bd8827004d01d615887af06ce25c2013c029125a01d42fa8603004e0132014c0eb02de00a2013c12300e20ab401382d680eb03ac14881a1027603dc03887f6809b17ec30181151b39009620985f708261fec30085fd07ea17bc196816102de3672006cdf9140d001e0d1823a800b00140068007004a052c030807700ea013417388751bf60a1427184e107c20da4152407582961bba030c31f02a21922026c14b043a0c7c15c81d5022e20a2003c005001a0cd40128006805f04440174007800e04f46c880cf009a1efc166821903fe22b40ab84690335013618f86390c9e00bc09180cd021602fa012c005001a00862268326802f11340f1400d802e0034003822d000a033c04e8007027a01dc4c68281018a305200bc00d002e001c1164017800e0034130800d002e310413e82eb000e009403e8c14802f00346208167000e3052008c5fd07f60044187400d800a0bac00b800d00420134078806100ea1fa4407812904de261c0a683cf057e0b0443985851aaa23cc0974075800e0bea030c07700ce0bac0038025013e096a026c007004204f400680050142001c539809b01790086002800d00ee019c10e801705020084111834d057607641478293056a034c0f58300807316641ff899a80430014006800700420184048807480430014140807700ce0d541cd400d802e001c0028021027a00e40bb800d1b220ffc3f4400d801a364423787be801b001c09e8d87001a1fa201cc0070042008e135813c801b001c0c9804b0236003419d82310661008600b82eb000e001401280370046008404987d3059a01344698039042d024e62082eb000e009413e807d9d0e096a010c023002e001c0028061000e184c010807587fe0112010c8950041008e1c88005002e008c0038c4100c306b441b4023806e0bb4003827d004205bc0e5807100c200fa00bc007000a0d4c011821d00ee019c04b813d01260304229804300ea005c03e8007027a035c0728a2f06f20aea072c86b0f95035e3df87e10c320f9c320847f091e032440b8e408183001c53980bd800e04f4066877110d61dba049c35305d6009405e80c1002e001c09e807d80fa03c404940c18086114c02382fd05120c0c46a40bd800e04f404d80a1819a006a04dc04700ee019c08f4097800a008c03b806706a6005c048804107fe001c022c0a10f910106140827d046601041284023800e00140118d910fd201143df82cd00fa0e22022c0071b221fa4022817700fa18341064045800e04f41a980251b222094539861301361f8418180450591008e00280370156025c01140ab806e2032011c2eb0046) (ReplayFast.packedGroup 6 0x17c439b8619126a1dbc08f817505ee0bcc0ac87c08027009400b8019002602fa00bc01f003226ac01280170032007c13783c505ee27740ba876f05d2048c0324025800a006400f84010795007e001800d004a007c00b814b00c20cdc2db401f803e22dc00c40258032009400b831f0149009600c801f091a22244e6877501ea19142c280eb025d007e0028401001a0ca400b8027006a003c1bd801f0eea1df4014876f008e047c012806702821fd41ad4029800a0d0c43788e10ad60eac6d386f8802f005c3c240278802007c011cbdb178a2394010c6d70d7206140cb401f8026006600187710196000c3b8800d003e006400180b280330014001854f08020c6400787d906f61f841a18dad0742008400c800313fa1fa2010c0050006153c19482630fd1007e001868f00061dc406580030ee2007c0018827002e0c6400c87d8803f000c18c83290fd2137c00180050fb21dc42a7800d007a077c3df80fd036e070c00f81430496092414c804b02e1007e02381b70396029c039400d800620940598003003e20940098c41002e0c6400c800c803f000c0118003104a007c01a800d000a17140018005088e03fc07e401f800a000c4128329002e184c3d68329002e001430986d50b8a153c32d84a319ba00a42c48040802f000c00987e8801b000c00987d8800f00345d14003800e005c00f802b00420ad400280030366234a010c005000606cc1408027001e0c1c44c828507820a9c2de810101a6009c0108005101e31dc420402b800e007c00b8031005608fc12881b5007100ae002854f005500c6002800303660a0413e81c5060d00ae0d982bc803f001c00f80bf01960014003801f017e009c00b800f004200dc40787d30aa600ac06680c3106e07441bd8877108205141a180db08cd00ae0038017003e02fc0158281046500ae0898004803f00142a78027000e005c007801f019e124c5e28c1306f60384065877d0686095c05d401f800a153c0138007002e00ac2cc896b0c7e00c43538037003e1dba01bc0070121007e0028831055e007a018c02701221f0a015c005000e00dc01380170502003c0c1839b0b3e09f415a825100a608ec2c2829b021a1f244d9837b0f95007e002800f0ede1f2c066837b0089005e00380310056005c002854f0b8a009c01f844d06b2007c0028c2d0f8500fe00285c5101e007e1a18c7717520a342984017800e00ac62080050366005c00f803e805700c4003802b000a171405f8005004e036c63b8021101d00ae6208005004e00c400380170b8a00ac05f80ff101d00ae0028031000e17143098ae7094a00ac5e284930083158436b8005032e077402a4031800a001c01881b3008230b43e5827518820e3c4204041800a11240d9806d056a016c485403f985a09d43e9401f803e0012018c007007e01040188021108101063be80cb000a0bb419e893b056a0ff201fc007007e00842238c4114e500fe01f8c15000e111a01fc007002e111c0158a72803f184c00f4031800a166430983ef14b22b9c525826904e2057422f86ab095100ae3098037000a007e0518a58800f001c00f80070056009c018803b03f200c4078803f00921f4c11f80408093001401380f100c607440248499009a126c64283431a5a11cc4af404d800a153c0e883d300d203c400788410386338c41b83af01921ca428e868d117a09c40e686bf025a14a40714049800a0f4c2a78069004e0bb45d384cf101209c404481cd025a06042948407112d010600281a50a9e009c0db808505fe21041328899049e34e4096811b093216f446d8078807f00142a785991bb22f6c5e28bdf078e1acc472869f0dfe0b14215403b800a0f4c2a78083091a2f6c5e28bdf13b2020426a85eb02f21ba43a88bb88063009c4078031190225ac0264031804e09f40fc89db091a1f0c322823f0b0a01244a1402b800e0014013854f05da00ec015803107a601a401f87850b322f6c5e28bdf078e0d4411486e8807f0014013854f001e209c0ef8841038601043e9823f007d010600288270a9e077c42083d300d22cfc06681d1106e1dfc1f980f31c7d00fe00280270a9e209c0ef884103860f4c03482ed052a06dc01f8ba70842126424e84ad00f21cac2de86a904e204b201fc00502fa063438f8830807700142a78083091a03845ed89d9178a2f7c04089990bd605e40f8402b84fa00ec0158785008208ec01f805304a1010613e8585039621bc3b780b704cd00fe13e823503fa00fc3b781b7008100fe3c28619178a26d43cd829f015e350a015c00507a609f42a7802705da00fc12880870352014c11d858502de17a4122802b07be1bac054817d02b6223a01fc00507a609f42a7805103be21040e180570b0a00fc2f0821504960c2202bc005038608ec11a805300ba214c02b81ab00f1015e125824904162c4a028c00507a609f42a782ed007a077c02887cb0386015c2c2816f039617840158aad0b7a126410a807880af00140e1823b046a014c02e885300ae01e410882151559015e125824904162ab2028c00507a6153c17681b70082161439a81c90bc216f40158499093a01e437585f9010e0972015c00507a6153c5d3802b099d0106489827d0476015c02c8109061604da01dc027101e1dd401e87c3047e00ea01ec0050c3203344378bdb178a2f7c061879b0a26)) (q (ReplayFast.packedGroup 5 0xf9c0e483af03a2037c28e849d0845008600580190006001406480cf0a9e0ebc0e8868d0e061afc07181d900421f640018019000a002c1e9831f0c9e076c2c28151156a1a9c2f0845d06a216fc63d856080430034002854f06a603ac021834503ea36b41328003063e193c0ed858502a22ad42f4845d07a2158200ec0cf0015006e194801580061fa400a83ff0015005600187e9002a006c002800b000600342a780cf178a2f646958177002e1acc0c983410e4e012c0a483c109561f8469c89350fb2034c530401b800600543f482df001a002c00286130b8a153c06781770326099457386630bcd0056001800b001a1fa424288e10f7e0054067813f0016000c00687e9090a23843df80cf008e1d14106805913be02c200ac00b000634c2003c343000d003e00588070f860f9c720400b8012000c09e400980120014006801511fa113c20a8239009e052c20785f716f6002c482827f0fe60c7c00d81cf00f633341074009801a001400c82f5001e006c2a780150802293c004880f1b2205341bd82c110820d0c12b8d2d0d1a257c602869a8013003400d82f5002a23f42278401112609fc20a8b7b0fe608e40e7819f145e2d6c422827b0011006e00d800d00060054227890504fe1d1415088fd0241006e001801d0fd2006c5e284930902158436086d7000a006404e8197018e077406c401d801a000c0028019002a113c00d8401184e0b5420a87e107ee09fc1858343037a28aa00ac015003a06244c3801d002a006400280c70312153c17b827305e6090c5ba831b0d52077412b86c300aa0a4c07185bf083e34da00ec01b000a153c0068003000a006400e87e9063e0f4c613864f0fc216141a1859d0bd100560068401004600846138319003209bc17b819102fe1d6c40984090d2e1c0435b869d01a200b400a837f058a0604403849b059d0086011840100320be4010806e8047003400180050032007400d87e90aa60ca461387e106860f4c4f68dad190a01a4011859b074e0f1c26a805f099d007600680050a9e100400e8bc517b62f7c61381950047000c200801b0fc21a2c37d8022803b02d400e4023800a0f4c03b401d801a18e400d82f50076100400c80228037000c00682f50fb10066078800c802b0014137854f16ea0be41e188aa802700142a7826f0b32261c178814f1c5d00360018013027a033c00180050032004c0aa8015003a02fc09e801b0a9e03246958bc517b215843608017001a0d0c446801f837e038a00bc0051a56158436b8257032d003600280bf00322f646958bc50ac21c1437f80c90a9e003423a888d031606f412b81bf14160d1429684030b8e) (q (ReplayFast.packedGroup 4 0x166c0ba80230eb600240e8802700421584438801f0e02203c0c5800d002e006c00a845f01a60092008c14f056a09bc6c880050b32210415b820303861d6c0db807900421392003c01d0022001a005c019002500261d7800a80030024000400d88a60032013c01910e5001600c8e2f0009009649a800a8047032400540218032355200fcbb50009006e4ca800a802f010c006401582060032007c54f0009001e001800701aa00240028019001a002c001854f082e00040bb80c91b222f646958bc5111a11d400b81bf068637c400785c708a6010c39b8a1b02050046004800d000e000c00081771b22011c04f8011027e1d22008c009001600340028003000205dc04f8d91008e0f9c0648bd91a5611d42f880330c060a24185814d03420abc075871c800f002c00c80c9000e21045ec8d2b178a1584360801f10ed001e004800d000600040bb8d910892080c003800301aa002c00c80c917b234ac5e2831b0ac206fc5674007801a070c50e8047013e004418684348007008400d8015003a0034001800b000a0c7c0bb80250046052c0308649034e2ad422e80b9075e114c39480070fb1008e006817700450096001800d02ee1f842248023038603ba011c00500060c7c61687bf005e193a010c01b002a008418f864f0b0a0014005854f078e) (ReplayFast.packedGroup 1 0x3a000c003826f00023644002814b063e003c3248585079d001e1948005803a003c0018001000e216413782f70022002c0a780050b16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479482 : (runProg 6 (evenMask 217) (s2479482,get4 s2479482 0) p2479482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h3 h26 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h92 h94 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479482 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,Z2117,(R u121 Z2942 121)⟩,⟨(R u71 Z331 71),Z1222,Z2339,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z593 u74 74) u92 92),(R (R Z1654 u92 92) u94 94),(R u121 Z2532 121),Z3641⟩,⟨Z770,(R u37 Z1879 37),(R u101 Z2742 101),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4121,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u18 Z1077 18),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3123 57)⟩,⟨(R u71 Z367 71),(R (R Z1473 u25 25) u157 157),Z2389,Z3353⟩,⟨Z632,(R (R Z1736 u2 2) u33 33),Z2601,Z3746⟩,⟨Z794,(R u37 Z1907 37),Z2773,Z3978⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4145,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1135 7),Z2250,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z436 u74 74),(R u27 Z1559 27),Z2432,Z3425⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1765,Z2644,Z3854⟩,⟨(R u18 (R u1 Z817 1) 18),(R u37 (R u7 Z1974 7) 37),(R u56 Z2808 56),Z4052⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1175 71),(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z512 27),Z1589,(R Z2484 u110 110),Z3506⟩,⟨(R u71 Z733 71),Z1845,(R u84 Z2683 84),Z3926⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2060 u120 120),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4107,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u7 Z339 7),(R u121 Z1280 121),Z2343,Z3317⟩,⟨(R Z597 u92 92),(R (R Z1658 u92 92) u94 94),(R u18 Z2551 18),Z3651⟩,⟨Z774,(R u101 Z1889 101),(R u56 Z2755 56),Z3961⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2196 u59 59) u171 171),(R u121 Z3136 121)⟩,⟨Z386,(R Z1494 u94 94),Z2404,Z3382⟩,⟨Z644,Z1751,Z2613,Z3753⟩,⟨Z798,(R u37 Z1911 37),Z2788,Z4004⟩⟩,⟨⟨⟨Z261,Z4151,Z261,Z261⟩,(R u7 Z1143 7),Z2256,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u26 (R u10 Z450 10) 26),(R u27 Z1564 27),Z2439,Z3445⟩,⟨Z705,(R (R Z1791 u3 3) u33 33),(R u56 Z2648 56),Z3871⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z2000 71) 101),(R u56 Z2815 56),Z4056⟩⟩,⟨⟨(R u7 Z306 7),(R u56 Z1186 56),(R u37 Z2291 37),Z3247⟩,⟨Z526,(R Z1604 u91 91),Z2488,Z3525⟩,⟨(R u71 Z745 71),Z1855,(R u37 Z2703 37),Z3938⟩,⟨(R Z969 u91 91),(R u57 Z2070 57),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R (R Z2167 u74 74) u122 122),Z3105⟩,⟨(R u7 Z343 7),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2348,Z3322⟩,⟨Z605,(R u101 (R u65 Z1704 65) 101),Z2579,Z3666⟩,⟨Z778,(R u101 Z1895 101),(R u56 Z2764 56),Z3968⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u20 20),Z4133,(R (R (R Z165 u2 2) u3 3) u20 20),(R (R (R Z165 u2 2) u3 3) u20 20)⟩,Z1118,Z2207,(R u121 Z3143 121)⟩,⟨(R u10 (R u1 Z396 1) 10),(R Z1498 u94 94),Z2411,Z3388⟩,⟨Z652,Z1755,(R (R Z2619 u59 59) u179 179),Z3773⟩,⟨Z802,(R u101 Z1934 101),Z2799,Z4008⟩⟩,⟨⟨⟨Z285,Z4157,Z285,Z285⟩,(R u7 Z1149 7),Z2264,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u10 (R Z462 u2 2) 10),Z1569,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3472⟩,⟨(R u7 Z714 7),Z1817,(R u56 Z2653 56),Z3908⟩,⟨(R u26 (R u18 Z869 18) 26),(R u56 Z2025 56),Z2847,Z4060⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u56 Z1198 56),(R u101 Z2317 101),Z3260⟩,⟨Z546,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3551⟩,⟨(R u71 Z751 71),Z1865,(R u37 Z2714 37),Z3945⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),(R Z2086 u33 33),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1067,Z2181,(R u57 Z3112 57)⟩,⟨(R u71 Z362 71),(R (R (R Z1469 u25 25) u30 30) u157 157),Z2382,Z3327⟩,⟨(R Z625 u5 5),Z1726,(R (R Z2592 u82 82) u122 122),Z3703⟩,⟨Z787,(R u101 Z1901 101),(R u56 Z2768 56),Z3972⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4139,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z1127 u82 82) u94 94),Z2219,Z3158⟩,⟨(R u65 Z427 65),Z1555,Z2421,Z3415⟩,⟨(R (R Z676 u30 30) u142 142),Z1759,Z2639,Z3821⟩,⟨Z806,Z1958,(R Z2803 u120 120),Z4012⟩⟩,⟨⟨Z290,(R u71 Z1169 71),(R Z2274 u124 124),Z3231⟩,⟨(R u27 Z499 27),Z1581,Z2468,Z3495⟩,⟨(R u7 Z722 7),(R (R Z1840 u44 44) u164 164),(R u60 Z2661 60),Z3919⟩,⟨Z917,(R u56 Z2031 56),(R Z2857 u120 120),Z4067⟩⟩,⟨⟨(R u71 Z322 71),Z1210,Z2330,Z3293⟩,⟨(R u10 Z557 10),Z1641,(R u121 Z2519 121),Z3613⟩,⟨Z762,Z1869,(R u101 Z2729 101),Z3950⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 Z2102 121),(R u121 Z2938 121),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z4104,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R Z1046 u5 5),(R u10 Z2124 10),(R u121 Z2943 121)⟩,⟨(R u71 Z332 71),(R u84 Z1225 84),Z2340,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z594 u74 74),(R (R Z1655 u92 92) u94 94),Z2541,Z3644⟩,⟨Z771,(R u37 Z1880 37),Z2748,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u18 Z1083 18),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R u71 Z368 71),Z1485,Z2392,Z3359⟩,⟨Z635,(R (R Z1737 u2 2) u33 33),Z2606,Z3747⟩,⟨Z795,(R u37 Z1908 37),Z2778,Z3979⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4146,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1137 7),Z2251,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u26 (R u10 Z443 10) 26),(R u27 Z1560 27),Z2434,Z3427⟩,⟨(R (R Z702 u94 94) u110 110),Z1773,Z2645,Z3866⟩,⟨(R u18 (R u1 Z821 1) 18),(R u101 (R u71 Z1988 71) 101),(R u56 Z2810 56),Z4053⟩⟩,⟨⟨(R Z298 u69 69),Z1177,(R u37 Z2284 37),Z3244⟩,⟨(R Z515 u3 3),Z1594,(R Z2485 u110 110),Z3519⟩,⟨(R u71 Z736 71),Z1846,(R u84 Z2689 84),Z3928⟩,⟨(R u84 Z944 84),(R Z2061 u120 120),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1053,Z2145,(R u121 Z3037 121)⟩,⟨(R u7 Z340 7),(R (R Z1282 u90 90) u91 91),Z2344,Z3318⟩,⟨(R (R Z598 u74 74) u92 92),(R u101 (R u65 Z1692 65) 101),(R u18 Z2560 18),Z3661⟩,⟨Z775,(R u101 Z1890 101),(R u56 Z2757 56),Z3964⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,Z1105,Z2201,(R u121 Z3137 121)⟩,⟨Z387,(R Z1495 u94 94),Z2406,Z3384⟩,⟨(R Z646 u69 69),Z1752,(R (R Z2615 u59 59) u179 179),Z3754⟩,⟨Z799,(R u37 Z1913 37),Z2796,Z4005⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4152,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u7 Z1145 7),Z2258,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u26 (R u10 Z452 10) 26),(R u27 Z1565 27),Z2444,Z3446⟩,⟨(R u7 Z707 7),Z1799,(R u60 Z2649 60),Z3896⟩,⟨(R u65 Z851 65),Z2011,Z2824,Z4057⟩⟩,⟨⟨(R u7 Z314 7),(R u56 Z1191 56),(R Z2299 u173 173),Z3257⟩,⟨(R Z540 u91 91),(R Z1605 u91 91),(R u57 Z2490 57),Z3545⟩,⟨(R u71 Z746 71),Z1857,(R u37 Z2706 37),Z3939⟩,⟨(R u84 Z1002 84),(R u57 Z2074 57),(R u57 Z2923 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1060,(R (R (R Z2168 u74 74) u110 110) u122 122),(R u57 Z3106 57)⟩,⟨(R u7 Z344 7),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2349,Z3323⟩,⟨Z609,Z1712,(R Z2588 u122 122),Z3668⟩,⟨Z779,(R u101 Z1896 101),(R u56 Z2765 56),Z3969⟩⟩,⟨⟨⟨Z178,Z4134,Z178,Z178⟩,(R (R Z1123 u82 82) u94 94),Z2214,(R u121 Z3144 121)⟩,⟨(R u1 Z398 1),Z1499,Z2414,Z3390⟩,⟨(R u10 Z653 10),Z1756,Z2626,Z3774⟩,⟨Z803,(R u101 Z1937 101),(R Z2800 u120 120),Z4009⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,(R u71 Z1163 71),Z2267,Z3211⟩,⟨Z493,(R u27 Z1571 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u7 Z716 7),Z1818,(R u60 Z2655 60),Z3910⟩,⟨(R u26 (R u18 Z873 18) 26),(R u56 Z2028 56),Z2850,Z4063⟩⟩,⟨⟨(R u71 Z319 71),(R u56 Z1202 56),(R u101 Z2320 101),Z3261⟩,⟨(R u10 Z547 10),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3609⟩,⟨Z754,Z1866,(R u37 Z2716 37),Z3947⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),(R u121 Z2093 121),(R u121 Z2935 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),Z2183,(R u57 Z3116 57)⟩,⟨(R u71 Z363 71),(R (R (R Z1470 u25 25) u30 30) u157 157),Z2383,Z3328⟩,⟨Z628,Z1729,(R (R Z2593 u82 82) u122 122),Z3742⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),(R u56 Z2769 56),Z3973⟩⟩,⟨⟨⟨Z182,Z4140,Z182,Z182⟩,(R (R Z1128 u82 82) u94 94),Z2220,Z3166⟩,⟨(R u65 Z428 65),Z1556,Z2424,Z3420⟩,⟨Z680,Z1760,Z2641,Z3823⟩,⟨Z809,(R u37 (R u7 Z1962 7) 37),(R Z2805 u120 120),Z4015⟩⟩,⟨⟨Z291,(R u71 Z1171 71),(R Z2275 u124 124),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z503 27),Z1582,Z2480,Z3500⟩,⟨(R u7 Z723 7),(R (R Z1842 u44 44) u164 164),(R u60 (R u56 Z2664 56) 60),Z3920⟩,⟨(R u27 Z928 27),Z2048,(R u56 Z2862 56),Z4068⟩⟩,⟨⟨(R u71 Z327 71),(R u84 Z1213 84),Z2332,Z3294⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1642,(R u121 Z2523 121),Z3632⟩,⟨Z764,Z1870,(R u101 Z2732 101),Z3951⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),(R u121 Z2106 121),(R u121 Z2939 121),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4105,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1049 u5 5),(R u10 Z2126 10),(R u121 Z2944 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1232 u120 120),Z2341,(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1656 u94 94),(R u18 Z2545 18),Z3645⟩,⟨Z772,(R u37 Z1885 37),Z2753,Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4123,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u18 Z1088 18),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3129⟩,⟨(R u71 Z369 71),Z1487,Z2394,Z3372⟩,⟨Z637,Z1749,Z2607,Z3749⟩,⟨Z796,(R u37 Z1909 37),Z2784,Z4001⟩⟩,⟨⟨⟨Z189,Z4147,Z189,Z189⟩,(R u7 Z1139 7),Z2253,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u10 Z444 10),Z1562,Z2435,Z3430⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z1787 u3 3) u33 33),Z2646,Z3868⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),(R u56 Z2811 56),Z4054⟩⟩,⟨⟨(R u7 Z304 7),Z1182,(R u37 Z2285 37),Z3245⟩,⟨Z520,Z1595,Z2486,Z3521⟩,⟨(R u71 Z739 71),Z1848,(R (R Z2694 u120 120) u124 124),Z3930⟩,⟨(R u84 Z947 84),Z2064,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R (R Z2164 u110 110) u122 122),(R u121 Z3039 121)⟩,⟨(R u7 Z341 7),(R u27 Z1358 27),Z2345,Z3319⟩,⟨Z599,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3663⟩,⟨Z776,(R u101 Z1891 101),Z2758,Z3965⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z4131,(R (R (R Z162 u2 2) u3 3) u20 20),(R (R (R Z162 u2 2) u3 3) u20 20)⟩,Z1106,Z2202,(R u121 Z3138 121)⟩,⟨(R u10 (R u1 Z389 1) 10),(R Z1496 u94 94),Z2408,Z3385⟩,⟨(R Z647 u69 69),Z1753,(R (R Z2616 u59 59) u179 179),Z3756⟩,⟨Z800,(R u37 Z1914 37),Z2797,Z4006⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4153,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u7 Z1146 7),Z2260,(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u26 (R u10 Z456 10) 26),(R u27 Z1566 27),Z2450,Z3449⟩,⟨(R u7 Z710 7),Z1813,Z2650,Z3898⟩,⟨(R u65 Z856 65),Z2022,Z2832,Z4058⟩⟩,⟨⟨(R u7 Z315 7),Z1196,(R u101 Z2313 101),Z3258⟩,⟨(R Z544 u91 91),Z1606,(R u57 Z2493 57),Z3547⟩,⟨(R u71 Z748 71),Z1858,(R u37 Z2710 37),Z3941⟩,⟨(R u84 Z1003 84),(R u57 Z2076 57),(R u57 Z2924 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1062,(R (R (R Z2169 u74 74) u110 110) u122 122),(R u57 Z3110 57)⟩,⟨(R Z360 u136 136),Z1447,Z2351,Z3324⟩,⟨Z618,Z1723,(R (R Z2589 u82 82) u122 122),Z3670⟩,⟨Z780,(R u101 Z1898 101),(R u56 Z2766 56),Z3970⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4135,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1124 u82 82) u94 94),Z2217,(R u121 Z3149 121)⟩,⟨(R u1 Z402 1),Z1553,Z2418,Z3412⟩,⟨(R u10 Z659 10),Z1757,Z2627,Z3813⟩,⟨Z804,(R u101 Z1938 101),(R Z2801 u120 120),Z4010⟩⟩,⟨⟨⟨Z288,Z4161,Z288,Z288⟩,(R u71 Z1165 71),(R Z2270 u124 124),Z3226⟩,⟨(R u27 Z496 27),(R u27 Z1572 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩,⟨(R u7 Z719 7),Z1819,(R u60 (R u56 Z2658 56) 60),Z3914⟩,⟨(R u26 (R u18 Z882 18) 26),Z2029,(R Z2855 u120 120),Z4064⟩⟩,⟨⟨(R u71 Z320 71),(R Z1203 u20 20),(R u101 Z2322 101),Z3262⟩,⟨(R u10 Z548 10),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2511 u33 33),Z3610⟩,⟨Z758,Z1867,(R u37 Z2719 37),Z3948⟩,⟨(R u84 (R Z1019 u82 82) 84),(R u121 Z2096 121),(R u121 Z2936 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),Z2185,(R u57 Z3117 57)⟩,⟨(R u71 Z365 71),(R (R Z1471 u30 30) u157 157),Z2385,Z3351⟩,⟨Z629,(R (R Z1734 u2 2) u33 33),Z2594,Z3743⟩,⟨Z790,Z1905,Z2770,Z3974⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4141,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1129,Z2221,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z430 65),Z1557,Z2427,Z3422⟩,⟨(R (R Z699 u74 74) u94 94),Z1761,Z2642,Z3824⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),Z2806,Z4016⟩⟩,⟨⟨Z293,(R u71 Z1172 71),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z505 27),Z1583,(R Z2482 u110 110),Z3501⟩,⟨(R u7 Z725 7),(R (R Z1843 u44 44) u164 164),Z2676,Z3922⟩,⟨(R u27 Z932 27),Z2055,(R u56 Z2863 56),Z4069⟩⟩,⟨⟨(R u71 Z328 71),(R u84 Z1219 84),Z2333,Z3300⟩,⟨Z579,Z1652,(R u121 Z2525 121),Z3633⟩,⟨Z765,(R u37 Z1873 37),(R u101 Z2734 101),Z3952⟩,⟨Z1023,(R u121 Z2109 121),(R u121 Z2940 121),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4106,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1050,(R u10 Z2135 10),(R (R u121 Z2945 121) u122 122)⟩,⟨Z334,(R u121 Z1279 121),Z2342,(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1657 u92 92),(R u18 Z2548 18),Z3647⟩,⟨Z773,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2754 56),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4128,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z1089 18),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R u71 Z370 71),Z1490,Z2401,Z3373⟩,⟨Z641,Z1750,Z2610,Z3752⟩,⟨Z797,(R u37 Z1910 37),Z2786,Z4002⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,(R u7 Z1141 7),Z2254,Z3186⟩,⟨(R u26 (R u10 Z446 10) 26),Z1563,Z2437,Z3443⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z1788 u3 3) u33 33),Z2647,Z3870⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1999 71) 101),(R u56 Z2813 56),Z4055⟩⟩,⟨⟨(R u7 Z305 7),Z1184,(R u37 Z2290 37),Z3246⟩,⟨Z523,(R Z1600 u91 91),(R Z2487 u110 110),Z3524⟩,⟨(R u71 Z742 71),Z1852,Z2700,Z3936⟩,⟨(R u84 Z950 84),(R u57 Z2067 57),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R (R (R Z2166 u74 74) u110 110) u122 122),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u7 Z342 7),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2346,Z3321⟩,⟨Z602,(R u101 (R u65 Z1703 65) 101),Z2573,Z3665⟩,⟨Z777,(R u101 Z1892 101),Z2762,Z3967⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),Z4132,(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R Z164 u2 2) u3 3) u20 20)⟩,Z1112,Z2203,(R u121 Z3142 121)⟩,⟨(R u10 (R u1 Z392 1) 10),(R Z1497 u94 94),Z2409,Z3386⟩,⟨(R Z651 u69 69),Z1754,(R (R Z2618 u59 59) u179 179),Z3757⟩,⟨Z801,(R u101 Z1932 101),Z2798,Z4007⟩⟩,⟨⟨⟨Z284,Z4156,Z284,Z284⟩,(R u7 Z1148 7),Z2262,(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R u26 (R u10 Z459 10) 26),Z1568,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩,⟨(R u7 Z713 7),Z1814,(R u60 (R u56 Z2652 56) 60),Z3902⟩,⟨(R Z859 u82 82),(R u56 Z2023 56),Z2843,Z4059⟩⟩,⟨⟨(R u7 Z316 7),(R u56 Z1197 56),(R u101 Z2316 101),Z3259⟩,⟨(R Z545 u91 91),Z1614,(R u57 Z2497 57),Z3548⟩,⟨(R u71 Z749 71),Z1864,(R u37 Z2712 37),Z3944⟩,⟨(R u84 Z1015 84),(R u57 Z2080 57),(R u57 Z2926 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1064,Z2170,(R u57 Z3111 57)⟩,⟨(R u71 Z361 71),(R (R (R Z1468 u25 25) u30 30) u157 157),Z2354,Z3325⟩,⟨(R Z621 u5 5),Z1724,(R (R Z2591 u82 82) u122 122),Z3701⟩,⟨Z785,(R u101 Z1899 101),(R u56 Z2767 56),Z3971⟩⟩,⟨⟨⟨Z180,Z4138,Z180,Z180⟩,(R Z1126 u94 94),Z2218,(R u121 Z3150 121)⟩,⟨(R u65 Z424 65),(R u27 Z1554 27),Z2420,Z3413⟩,⟨(R u10 Z665 10),Z1758,Z2633,Z3820⟩,⟨Z805,(R u101 Z1941 101),(R Z2802 u120 120),Z4011⟩⟩,⟨⟨⟨Z289,Z4167,Z289,Z289⟩,(R u71 Z1167 71),(R Z2272 u124 124),Z3227⟩,⟨Z497,Z1577,Z2467,Z3491⟩,⟨(R u7 Z720 7),(R (R Z1839 u44 44) u164 164),(R u56 Z2659 56),Z3916⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R u56 Z2030 56),(R Z2856 u120 120),Z4066⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1209 84),(R Z2325 u110 110),Z3263⟩,⟨Z551,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3611⟩,⟨Z761,Z1868,(R Z2722 u181 181),Z3949⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R u121 Z2100 121),(R u121 Z2937 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4120,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1076,Z2188,(R u57 Z3118 57)⟩,⟨(R u71 Z366 71),(R (R (R Z1472 u25 25) u30 30) u157 157),Z2388,Z3352⟩,⟨Z631,(R (R Z1735 u2 2) u33 33),Z2600,Z3745⟩,⟨Z791,(R u37 Z1906 37),Z2771,Z3975⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4142,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1132 7),Z2222,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z431 65),(R u27 Z1558 27),Z2430,Z3424⟩,⟨(R (R Z700 u74 74) u110 110),Z1763,Z2643,Z3825⟩,⟨(R u18 (R u1 Z814 1) 18),(R u37 (R u7 Z1973 7) 37),(R u56 Z2807 56),Z4050⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1174 71),(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z509 27),Z1588,(R Z2483 u110 110),Z3505⟩,⟨(R Z728 u143 143),(R (R Z1844 u44 44) u164 164),(R u84 Z2677 84),Z3924⟩,⟨(R u27 Z935 27),(R Z2058 u120 120),(R u56 Z2875 56),Z4070⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1220 84),Z2335,Z3306⟩,⟨Z590,(R (R Z1653 u92 92) u94 94),(R u121 Z2529 121),Z3635⟩,⟨Z768,(R u37 Z1875 37),(R u101 Z2736 101),Z3953⟩,⟨Z1028,Z2112,(R u121 Z2941 121),Z4102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479482 ok2479482)
