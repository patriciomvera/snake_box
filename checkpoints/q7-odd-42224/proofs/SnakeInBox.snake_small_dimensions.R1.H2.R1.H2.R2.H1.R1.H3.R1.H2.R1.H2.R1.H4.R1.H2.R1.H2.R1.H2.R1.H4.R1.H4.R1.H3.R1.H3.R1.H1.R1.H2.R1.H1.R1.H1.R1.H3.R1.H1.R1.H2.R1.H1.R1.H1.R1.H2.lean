import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2289484 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1695802) (lf 155653) (lf 155653)) (lf 8265006124671624741008) (lf 468418346611146760) (lf 140203907735787)) (node (node (lf 918820095555379332) (lf 15033401440) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121824421) (lf 123709085524113) (lf 141304291655872)) (node (lf 47832447049751) (lf 132503030849705) (lf 123710025195735) (lf 3211591)) (node (lf 990879889489084564) (lf 69823216705591) (lf 7584161895) (lf 126454038577176))) (node (node (node (lf 2483200005) (lf 131954281152576) (lf 2483200005) (lf 2483200005)) (lf 2751766533) (lf 1695949) (lf 508967238281003056)) (node (lf 2214731785) (lf 96218878664867) (lf 51682885648454) (lf 3326217)) (node (lf 18143619768341) (lf 3959840803) (lf 141302345490653) (lf 3244383)) (node (lf 12819112095) (lf 1144019871287656622) (lf 7584161833) (lf 131951865233436))) (node (node (node (lf 1368199) (lf 123158724870216) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 1812111379) (lf 4228259887) (lf 123159866687688) (lf 3195163)) (node (lf 972865490711134356) (lf 12752183446) (lf 876643) (lf 3219847)) (node (lf 18143888220177) (lf 141300197744801) (lf 7181459499) (lf 139649252048936))) (node (node (node (lf 110512261111941) (lf 1695868) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 1958095) (lf 8523726910)) (node (lf 86321931657363) (lf 8781505959783715651750) (lf 121510666272924) (lf 3244331)) (node (lf 1286173) (lf 1423172670715281436) (lf 61029808365607) (lf 16107233392)) (node (lf 106113677910169) (lf 112163408068740) (lf 132507057627309) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 15435874362) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 128107668971721) (lf 140203907735727)) (node (node (lf 385055) (lf 139653412798566) (lf 385055) (lf 385055)) (lf 97318121808009) (lf 5839167571) (lf 3195139)) (node (lf 100615582834835) (lf 132503030833321) (lf 140202833862815) (lf 3162443)) (node (lf 1302559) (lf 69823216672799) (lf 7584161895) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 1695939) (lf 10000343173) (lf 10000343173)) (lf 11611185315) (lf 1794255) (lf 141303419363565)) (node (lf 5436088337) (lf 95119232770189) (lf 122610110881943) (lf 3244303)) (node (lf 17593863946260) (lf 1499191) (lf 141302345474265) (lf 3178861)) (node (lf 14966579355) (lf 1581121) (lf 132506789404841) (lf 100066832859176))) (node (node (node (lf 22541666164741) (lf 139651399532616) (lf 22541666164741) (lf 22541666164741)) (lf 10846928735012546469922) (lf 15906611405) (lf 9445818463007429755056)) (node (lf 3025491222364862709779) (lf 4228243495) (lf 1794139) (lf 3178785)) (node (lf 1269787) (lf 34638710399027) (lf 7315677253) (lf 1409159)) (node (lf 53328528777233) (lf 1153027620231053472) (lf 16040943787) (lf 1597612))) (node (node (node (lf 110512261243017) (lf 15033172052) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707362447494) (lf 53331750395921) (lf 141304358756543)) (node (lf 10537345173) (lf 62126769446959) (lf 69825498701915) (lf 3211569)) (node (lf 144131132739452940) (lf 1564735) (lf 468430992672604198) (lf 92369177608216)) (node (lf 106113677893785) (lf 1468229558850879559) (lf 69826572574827) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (lf 6644129827) (lf 8560226109437932765320) (lf 9372026984762365821102)) (node (lf 1187975) (lf 1044928033423917192) (lf 46734814781461) (lf 3260675)) (node (lf 118209782161559) (lf 106114751733905) (lf 9371954918371161129118) (lf 3293515)) (node (lf 6375612447) (lf 106115691372719) (lf 7047274537) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 11611185285) (lf 1925339) (lf 141303419363537)) (node (lf 10805715085) (lf 1062946280693907620) (lf 122060287959190) (lf 3178773)) (node (lf 88520954929301) (lf 34638307581975) (lf 141302345375905) (lf 3211631)) (node (lf 8191210140627843104918) (lf 35738221944865) (lf 131957033582760) (lf 109962437656616))) (node (node (node (lf 40133852274697) (lf 14362992726) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707747) (lf 1695823) (lf 6577340466)) (node (lf 1220629) (lf 12819243183) (lf 14967087323) (lf 3293473)) (node (lf 50031738707987) (lf 279256166205636634) (lf 7315431461) (lf 1597575)) (node (lf 53330676293657) (lf 1630403) (lf 68727060930667) (lf 1409108))) (node (node (node (lf 1155085) (lf 17046683732) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 62128917192721) (lf 1153061708313116862)) (node (lf 1237015) (lf 62126769446929) (lf 69825498701855) (lf 3195197)) (node (lf 121506840682651) (lf 69823350956091) (lf 131407143297191) (lf 105563317338136)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 69826572574767) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 12885590080) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476983971) (lf 745549) (lf 62129856946225)) (node (lf 1433735) (lf 32438747488291) (lf 5704810516) (lf 3350935)) (node (lf 118209782210711) (lf 8855234388183685070992) (lf 6510329936) (lf 3244369)) (node (lf 6375596055) (lf 140200686117023) (lf 860233) (lf 10469670940))) (node (node (node (lf 13221798021) (lf 13422420040) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 7315529805) (lf 141303419314385)) (node (lf 14027202705) (lf 1062946280693858444) (lf 123709622509769) (lf 3211543)) (node (lf 119307280507017) (lf 34088551759894) (lf 9445746397716005126304) (lf 3309935)) (node (lf 53328528793629) (lf 292768064666468384) (lf 7449976939) (lf 123156577386536))) (node (node (node (lf 9740205152083120300036) (lf 15436734566) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127005875314855) (lf 909391) (lf 8389492796)) (node (lf 46731190542357) (lf 16040452267) (lf 123709890977949) (lf 3211559)) (node (lf 120407194837147) (lf 35738222026781) (lf 59380607778852) (lf 1106004)) (node (lf 87046201075363972919820304) (lf 4899512325) (lf 68727060930637) (lf 16107536496))) (node (node (node (lf 95118293082253) (lf 14362312790) (lf 95118293082253) (lf 95118293082253)) (lf 3837138962656239321096) (lf 123709085556937) (lf 141304358772929)) (node (lf 30238650343447) (lf 97318524526761) (lf 69825364418591) (lf 3326269)) (node (lf 88521223348365) (lf 69823350956079) (lf 127558852591782) (lf 13892780056)) (node (lf 123708011454609) (lf 44535120437257) (lf 110620845065368920025317422) (lf 12885426234))))) (node (node (node (node (node (lf 286739) (lf 688186) (lf 286739) (lf 286739)) (lf 8265006124671490523280) (lf 128107668906183) (lf 132507192090799)) (node (node (lf 918828891648401540) (lf 139653010145376) (lf 918828891648401540) (lf 918828891648401540)) (lf 92919941079177) (lf 132505178546321) (lf 141303352131776)) (node (lf 10256632915856673923090) (lf 132504104607919) (lf 140202833862875) (lf 3227975)) (node (lf 990879889489084556) (lf 69823216705583) (lf 860263) (lf 131951596797976))) (node (node (node (lf 4630683653) (lf 12885917760) (lf 4630683653) (lf 4630683653)) (lf 1315073083908046852) (lf 1679555) (lf 508967238012370992)) (node (lf 3288473609) (lf 129204361732267) (lf 51682885648406) (lf 3244301)) (node (lf 13745439023113) (lf 3959840787) (lf 141302345490641) (lf 3277151)) (node (lf 14966595743) (lf 1144019871287656606) (lf 62129453998121) (lf 10469998620))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (lf 30239724199971) (lf 14832738501) (lf 8892402629997261095088)) (node (lf 3422724115) (lf 7449485359) (lf 123159866687640) (lf 3244315)) (node (lf 972861642219094152) (lf 12282282134) (lf 811043) (lf 10201653272)) (node (lf 35736342732825) (lf 106115624206496) (lf 495455339820105770) (lf 12215222326))) (node (node (node (lf 92919001391241) (lf 17046683727) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 1712209) (lf 8523595838)) (node (lf 10268876947) (lf 1450033) (lf 123160135041180) (lf 3309867)) (node (lf 18143888236565) (lf 1423205656265465914) (lf 61029808136231) (lf 1106044)) (node (lf 123705863954585) (lf 1630279) (lf 131957302051020) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 16107044922) (lf 1335429) (lf 1335429)) (lf 3422871587) (lf 128107668906121) (lf 140203773485287)) (node (node (lf 647199) (lf 16107143280) (lf 647199) (lf 647199)) (lf 792726454291169416) (lf 6107603027) (lf 3219847)) (node (lf 118207768879251) (lf 106114751766673) (lf 140202699612375) (lf 3195211)) (node (lf 2214846491) (lf 96111964126363120197550110) (lf 62129454243913) (lf 11544002588))) (node (node (node (lf 11074084997) (lf 1597524) (lf 11074084997) (lf 11074084997)) (lf 11611218085) (lf 1925327) (lf 132507192107217)) (node (lf 5436219409) (lf 97318390243469) (lf 122609976533143) (lf 3260687)) (node (lf 13745371906056) (lf 34638307680295) (lf 141302345474257) (lf 3195245)) (node (lf 12819095703) (lf 35738356260913) (lf 128108608430249) (lf 11274764328))) (node (node (node (lf 40133852209157) (lf 688207) (lf 40133852209157) (lf 40133852209157)) (lf 10847144907794660253730) (lf 14832738445) (lf 811091)) (node (lf 10134659219) (lf 7449468967) (lf 6376087635) (lf 3211553)) (node (lf 32437673631771) (lf 34638710399003) (lf 7315677221) (lf 12214919222)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 130857723322538) (lf 13423181896))) (node (node (node (lf 6198790635083801870468) (lf 15435874388) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 62127843418129) (lf 140754603065566)) (node (lf 10268876933) (lf 35737416572945) (lf 53332690034719) (lf 3309873)) (node (lf 270233571774644236) (lf 35738356244535) (lf 495453140528185382) (lf 11543969816)) (node (lf 123705863938201) (lf 1468229559387799623) (lf 62129856929839) (lf 12214501430)))) (node (node (node (node (lf 1335443) (lf 109964048269376) (lf 1335443) (lf 1335443)) (lf 3615787041520735256611) (lf 8560262138234951729288) (lf 9372022478413690945710)) (node (lf 1302673) (lf 1044931881915957384) (lf 5704925252) (lf 3285391)) (node (lf 100615985488019) (lf 132504104607913) (lf 9371954918370892693662) (lf 3342667)) (node (lf 2080595991) (lf 106115691372703) (lf 57731273269289) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 16107724912) (lf 13221601413) (lf 13221601413)) (lf 774711505958748292) (lf 1053962173398220994) (lf 141303419363505)) (node (lf 11879456909) (lf 8707655931444491223180) (lf 118761685827734) (lf 3195157)) (node (lf 84122774184073) (lf 34088551858214) (lf 9445746397716005191888) (lf 3244399)) (node (lf 1318945) (lf 292768064666468384) (lf 128108541313192) (lf 13892911144))) (node (node (node (lf 40134926016521) (lf 15033172047) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 663631) (lf 1024108)) (node (lf 46730922074131) (lf 16040468655) (lf 14832853147) (lf 3326241)) (node (lf 10404224882845128286226) (lf 279256166205571098) (lf 59380608024644) (lf 13422878792)) (node (lf 53330676293649) (lf 1613893) (lf 8389501035) (lf 14362706006))) (node (node (node (lf 1207006482650996740) (lf 123159664394326) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 26940786663433) (lf 101553310987325458780586000) (lf 140203706269886)) (node (lf 17044108140563) (lf 11215908654132681310224) (lf 69825364451415) (lf 3244349)) (node (lf 86322065875085) (lf 35738356211759) (lf 130857454854342) (lf 13087473688)) (node (lf 106113677861009) (lf 8486466157489704943750) (lf 69826438324327) (lf 131953610063926)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 93469629776035) (lf 876621) (lf 62129856716849)) (node (lf 1433759) (lf 58827831861283) (lf 1761367) (lf 3178761)) (node (lf 6715326495144419672198) (lf 3959873587) (lf 6510329888) (lf 3293521)) (node (lf 6375858207) (lf 140200551833775) (lf 860201) (lf 117658213859356))) (node (node (node (lf 7231862348606289805445) (lf 13893173320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613411) (lf 7315497029) (lf 141303419314353)) (node (lf 7674638256168252833928) (lf 1433647) (lf 123709622509721) (lf 3227927)) (node (lf 88520954912905) (lf 105015642742935) (lf 9445746397715736690848) (lf 3342703)) (node (lf 35736342749209) (lf 35738289045536) (lf 7315742763) (lf 126455112319016))) (node (node (node (lf 92918464454789) (lf 16107044943) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360931) (lf 1712335) (lf 2089087)) (node (lf 46730922074117) (lf 12819226791) (lf 123709890863261) (lf 3227943)) (node (lf 120407060603027) (lf 68723839311931) (lf 1892455) (lf 14362402902)) (node (lf 88521357631641) (lf 5704884293) (lf 8389501005) (lf 1409148))) (node (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 468396903785332744) (lf 132505178579145) (lf 141303419248833)) (node (lf 47830836387863) (lf 106114751783085) (lf 105784551419033653416149022) (lf 3244351)) (node (lf 121506840682637) (lf 69823350956063) (lf 1071984270166769830) (lf 10201235480)) (node (lf 8264866511433774596240) (lf 468418346611163204) (lf 110621361578709332567638062) (lf 1597498))))) (node (node (node (node (node (lf 141839281831940) (lf 14362001466) (lf 141839281831940) (lf 141839281831940)) (lf 1335331) (lf 119310502125705) (lf 140203907735783)) (node (node (lf 253969) (lf 131956831289446) (lf 253969) (lf 253969)) (lf 97318121824393) (lf 132506252353681) (lf 3162371)) (node (lf 10256777031044749778962) (lf 106114751766697) (lf 140202833862871) (lf 3260743)) (node (lf 990878240020267148) (lf 69823216705567) (lf 7047274569) (lf 10201563160))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 1794253) (lf 508966138500743216)) (node (lf 5435957257) (lf 129204227498147) (lf 47834259308566) (lf 3162383)) (node (lf 18143619768329) (lf 1351829) (lf 123710025113761) (lf 3318163)) (node (lf 10671579287) (lf 1144019871287591070) (lf 7047028777) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 15906480325) (lf 9445818464107209818288)) (node (lf 1812127763) (lf 4228243499) (lf 119311374549144) (lf 3277083)) (node (lf 972865490711134344) (lf 104465886920854) (lf 7181492323) (lf 10470088732)) (node (lf 53328528777241) (lf 140750441922736) (lf 16040960235) (lf 1409082))) (node (node (node (lf 110511187435657) (lf 17047347326) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 53331750395977) (lf 69826371108926)) (node (lf 10537312403) (lf 35737416622121) (lf 1826911) (lf 3326251)) (node (lf 33537319477275) (lf 1423205656064114716) (lf 495453140528414790) (lf 17046757502)) (node (lf 123708011454623) (lf 56630687899719) (lf 1957999) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 1015866) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 8560262142083443769540) (lf 140203773452463)) (node (node (lf 647215) (lf 139654083887216) (lf 647215) (lf 647215)) (lf 1044931881915957412) (lf 5704933395) (lf 3227907)) (node (lf 100615985504407) (lf 132504104607917) (lf 122610245099679) (lf 3244363)) (node (lf 2214846487) (lf 96114251527134608856825886) (lf 62129454243881) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 14362894422) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 1794243) (lf 132507192107185)) (node (lf 2951695242168969035784) (lf 130303739076749) (lf 122060287959238) (lf 3293455)) (node (lf 17593863946248) (lf 34638307680279) (lf 141302345474209) (lf 3309933)) (node (lf 14966579351) (lf 35738356260897) (lf 132506789159081) (lf 105564391079976))) (node (node (node (lf 40134925950981) (lf 1695828) (lf 40134925950981) (lf 40134925950981)) (lf 10847144912193109418018) (lf 15906480269) (lf 811059)) (node (lf 10403111059) (lf 7449600047) (lf 6376087579) (lf 3244321)) (node (lf 50031738724379) (lf 33539064487963) (lf 6644342821) (lf 1105978)) (node (lf 35736342700049) (lf 140750441808032) (lf 1941613) (lf 1409103))) (node (node (node (lf 7379382255801213173892) (lf 16107044948) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 62128917192777) (lf 140754603065534)) (node (lf 10537312389) (lf 62126769446953) (lf 69825498701911) (lf 3326257)) (node (lf 88521223397525) (lf 35738356244527) (lf 495452590436827174) (lf 100065759117336)) (node (lf 106113677893777) (lf 127008023060679) (lf 69826572574823) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 12885549120) (lf 1597587) (lf 1597587)) (lf 11208532131) (lf 8560262142083443769480) (lf 1974385)) (node (lf 1433745) (lf 1044931881915941000) (lf 5704925204) (lf 3293443)) (node (lf 118208171532435) (lf 132503030800529) (lf 9371950412022486253726) (lf 3178833)) (node (lf 6375596059) (lf 140200686117047) (lf 925801) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 1597564) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 1679437) (lf 132507191877809)) (node (lf 10805715081) (lf 1062946280693907596) (lf 999917878962077846) (lf 3227925)) (node (lf 88520954929289) (lf 34088551858198) (lf 8302034753247350751392) (lf 3260783)) (node (lf 18144022470681) (lf 35738289143856) (lf 131957033337000) (lf 11274977320))) (node (node (node (lf 40134926082057) (lf 15034081376) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 647239) (lf 8389492796)) (node (lf 46731190509587) (lf 11745452199) (lf 14967070875) (lf 3227941)) (node (lf 10404368998033204142098) (lf 270248416591036442) (lf 59380608024612) (lf 1105999)) (node (lf 87045020344130017658339344) (lf 5704851525) (lf 8389533805) (lf 15033794656))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 26940786647049) (lf 101553901283135817486237712) (lf 141304358904033)) (node (lf 30238247673875) (lf 11216124826914795094032) (lf 52232909938719) (lf 3277117)) (node (lf 121506572230805) (lf 35738356211743) (lf 130857454854310) (lf 109961363914776)) (node (lf 123705863905425) (lf 1646665) (lf 69826438324271) (lf 12214829110)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 876635) (lf 62129722499121)) (node (lf 927837191354318982) (lf 1342130966160039970) (lf 47834326425623) (lf 3211529)) (node (lf 7895918115861830975622) (lf 3691405347) (lf 53332622835744) (lf 3342673)) (node (lf 3468267126628559306774) (lf 140200551833759) (lf 7047028777) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 13422461000) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 14027432133) (lf 132506789224625)) (node (lf 1204243) (lf 3288719403) (lf 119311441666201) (lf 3277079)) (node (lf 119307280490633) (lf 104465886920854) (lf 9445746396616225063072) (lf 3252619)) (node (lf 53328528793625) (lf 35738154827808) (lf 7449960547) (lf 131952670539816))) (node (node (node (lf 92919001325701) (lf 16107823216) (lf 92919001325701) (lf 92919001325701)) (lf 127005338427555) (lf 1695943) (lf 69826438225983)) (node (lf 46731190509573) (lf 16040452263) (lf 123160135155916) (lf 3309863)) (node (lf 119857371906203) (lf 68723570860061) (lf 61029942616135) (lf 15033491552)) (node (lf 106113677910173) (lf 5704818693) (lf 13429788193594314408012) (lf 17047060606))) (node (node (node (lf 95118293049477) (lf 126458870415456) (lf 95118293049477) (lf 95118293049477)) (lf 468400752277372936) (lf 132506252353741) (lf 141304291786976)) (node (lf 47832447000599) (lf 132503030849709) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 121506572181645) (lf 34638576148527) (lf 130857387475110) (lf 117657945423896)) (node (lf 8265006124671624773784) (lf 468414498119122952) (lf 110621361574202983892762670) (lf 13422362682))))) (node (node (node (node (node (lf 1106053) (lf 15033172026) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 128106595147913) (lf 132507192058031)) (node (node (lf 385041) (lf 15436054630) (lf 385041) (lf 385041)) (lf 128104447402121) (lf 8265082710607389065360) (lf 3187075)) (node (lf 10256777044239291965458) (lf 97318390276241) (lf 123710025162911) (lf 3342663)) (node (lf 990879889489035404) (lf 69823216672815) (lf 7047274537) (lf 139648178307096))) (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (lf 11342749859) (lf 1925325) (lf 132507192107241)) (node (lf 3288604689) (lf 128654538793122) (lf 51682885550102) (lf 3211535)) (node (lf 18143619751945) (lf 1343636) (lf 141302345490593) (lf 3342687)) (node (lf 12819095707) (lf 1144019320927797406) (lf 132506789404873) (lf 11544100904))) (node (node (node (lf 22541129293829) (lf 13422788680) (lf 22541129293829) (lf 22541129293829)) (lf 56628540203047) (lf 13758931085) (lf 9445818464106941382832)) (node (lf 3422740499) (lf 7449468971) (lf 123159866572952) (lf 3326235)) (node (lf 972865490711117960) (lf 104465886920854) (lf 6913024035) (lf 11275395112)) (node (lf 35736342732817) (lf 140750441922720) (lf 15906726059) (lf 12886310976))) (node (node (node (lf 110512261177481) (lf 14362001492) (lf 110512261177481) (lf 110512261177481)) (lf 8486322021408760414342) (lf 62128917192781) (lf 141304358887615)) (node (lf 86321931657349) (lf 62125695688745) (lf 53332690034775) (lf 3178801)) (node (lf 33537319477269) (lf 1423205656265465884) (lf 495453140528414758) (lf 85772107743256)) (node (lf 88521223381137) (lf 1468220762757857351) (lf 62129856929895) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 17046683706) (lf 1204359) (lf 1204359)) (lf 3422904355) (lf 7969930299079227113608) (lf 8855513644349823500462)) (node (node (lf 1216014783430770704) (lf 17046683772) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 8560081976655523119240) (lf 6107619411) (lf 3252619)) (node (lf 118208171548823) (lf 132503030833297) (lf 140202699579551) (lf 3260747)) (node (lf 4228128799) (lf 96114251522628260181950494) (lf 7047274569) (lf 10469457948))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (lf 11342749829) (lf 1925315) (lf 141303419363561)) (node (lf 9731940489) (lf 792728653582860428) (lf 999917878962077846) (lf 3326223)) (node (lf 17593863929864) (lf 30239992635415) (lf 141302345441441) (lf 3342701)) (node (lf 14966841503) (lf 35738356162593) (lf 131957033582792) (lf 13087604776))) (node (node (node (lf 22541666230281) (lf 14362001487) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196643) (lf 8707854109071898083468) (lf 679987)) (node (lf 84672462880915) (lf 11879702695) (lf 51683154083866) (lf 3277089)) (node (lf 50031738740763) (lf 279256166205636650) (lf 7315726405) (lf 12886007872)) (node (lf 53328528744465) (lf 1614019) (lf 7584194667) (lf 1695916))) (node (node (node (lf 7379454313395251101828) (lf 1015892) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663461) (lf 53331750363153) (lf 140754602934462)) (node (lf 702645114753925252) (lf 62125695639569) (lf 53332690001951) (lf 3178813)) (node (lf 88521223397517) (lf 35738356244511) (lf 131407277777095) (lf 10201022488)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 62129856897071) (lf 123157516910646)))) (node (node (node (node (lf 1597603) (lf 13893107776) (lf 1597603) (lf 1597603)) (lf 11476967587) (lf 8560262142083443753096) (lf 62129856946257)) (node (lf 1302663) (lf 1400875) (lf 46734747664404) (lf 3326211)) (node (lf 118209782145171) (lf 132504104607889) (lf 1843297) (lf 3211601)) (node (lf 4228112407) (lf 140200686117039) (lf 7584161833) (lf 10469629980))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (lf 25841275035683) (lf 5436448837) (lf 141303419347177)) (node (lf 11879587985) (lf 1062944631225090188) (lf 122060220711062) (lf 3277077)) (node (lf 119307817394327) (lf 30239925518358) (lf 9445746397716005191840) (lf 3285391)) (node (lf 35736342749213) (lf 35738289143840) (lf 1925227) (lf 117659019165736))) (node (node (node (lf 9740205143287027277828) (lf 15435874383) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005338443943) (lf 778319) (lf 1024060)) (node (lf 15944596496389) (lf 12819226795) (lf 122060556427418) (lf 3309861)) (node (lf 87421711769747) (lf 279255615845777434) (lf 57181181870116) (lf 1695879)) (node (lf 87046200935750735069642768) (lf 46734143692805) (lf 7584194637) (lf 15436447846))) (node (node (node (lf 95117487743109) (lf 131955757547606) (lf 95117487743109) (lf 95117487743109)) (lf 468400752277372964) (lf 101553901350691461298487312) (lf 141304358904001)) (node (lf 47830433718291) (lf 11216124835161333678096) (lf 69825364451359) (lf 3309885)) (node (lf 121506572230797) (lf 69823350956087) (lf 1071984270166769830) (lf 10201194520)) (node (lf 123708011454617) (lf 44535120453701) (lf 69826438291503) (lf 139650191573046)))) (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 2751766563) (lf 1486246157188972620) (lf 508967238281003088)) (node (lf 1187857) (lf 1342130966965370923) (lf 52232641372183) (lf 3227913)) (node (lf 1253401) (lf 3691405331) (lf 6510215200) (lf 3211615)) (node (lf 10805829783) (lf 864796144030826654) (lf 7584161865) (lf 126454307012636))) (node (node (node (lf 1237127) (lf 117661166649416) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 14832771277) (lf 9445818464107210014928)) (node (lf 1543675923) (lf 3288719399) (lf 123709622395033) (lf 3326231)) (node (lf 720660063086346376) (lf 12752183462) (lf 843875) (lf 3187075)) (node (lf 53330676293663) (lf 141300197744817) (lf 7449960491) (lf 11275305000))) (node (node (node (lf 110511187370117) (lf 1015887) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 1827023) (lf 8523726942)) (node (lf 10182728842672787832836) (lf 16040583343) (lf 123160135155868) (lf 3195179)) (node (lf 119857371898002) (lf 68723839311901) (lf 61029808365639) (lf 15436144742)) (node (lf 123705863954589) (lf 112163609419970) (lf 132507057873069) (lf 12214288438))) (node (node (node (lf 112711552966797) (lf 131956428636256) (lf 112711552966797) (lf 112711552966797)) (lf 468400752277356552) (lf 132506252353737) (lf 141304291786944)) (node (lf 47832446984211) (lf 106114751783081) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 720662262378037388) (lf 34638576148511) (lf 1908841) (lf 123155503644696)) (node (lf 8265006124671624773776) (lf 468418346611163144) (lf 132507192090855) (lf 647226))))))
set_option maxRecDepth 524288 in
private def p2289484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b2511c4630bca188a25ac3ed096928860788140871b0e3437ec6fd011d1aae39b86aa943f127c2b44a1d846a286e2f2857a91bb201c40784ed1009235624188d487c30f3c1f047fb8ff623743c74a198b4e18143234a1783660f2250ac16109c1284e30085df0c892846492809d05f60f22507c5490ca1283632584910aad282e08884b092430d0419f810d12412826084813e940f095419f4a058bca1982501c4d109592806221843f081927fe1c98391013927f61b488cc91b7236c2d2858f0f75236e46d87b092070c4448149fb87360e7404e49f9822205124fbc063017527d624484a493e710c426e44e3808a09ea26fc4e3084a137a4f8c03f008612da4f7c74d013927b607884e5096127ae12b86070ae927a618a89e780ce0a4a4f2c48f09ce1282342c73f0d0a00124f1c0fd02552786034829293bf03d4095469f8e7a1a7a4eec82113b7175432949d98c0a15ca4ebc30507890806447820103b607843d2882513a30d7c32b47138e26107a4e7c235068d272e23783fe920f0d0c1a082db120d08064e589cf040122a6460880e850f0b541a3420193960a1c05a81b3008a1e1c3b2806d00d604bc09680f10f0e1d9443289d10fee03f443d82010eca20dc43289d510e203643d2832703e2251c45442018eca02d443280f10f0e27443fb80fd10f6275c04e82bb0366218c412820109722754259891910e2149c29283e3111214fc2c180db0aca15a42f282450662270c1dd82e305e2191c44649d7834627562588405096d274605a89d104aa0d0a4e8c09d03420d024e5c1b3008a272c3c34287836601143c389cb0eca02d43c389d1050e273c03549d3857227362e68652850f101c20581b3008a0a1c09680f1068612cc4e649d18eca02d403689cf80560c9a4e6c87b01fa1fda4cec5cd1339272e068812e93930f5424b49c78a8a151c45a49c587da15ca4e1c0f901ea22da4cac3d5132927062368400937f193c24a49bd847615a24ddc23504f926e612888ea936f03f419a49b587ca15a2458c30b05f60272179c2f31162023a4d9c1c50a3d1a9e353808e936314fc2b241a98352057a4d7c241135126b604787150e7e1a924d5c35911c511ee23d864893530c6c1b58332934f096419f49a583960ef24d1c12f0252013c34549a1891212524cfc0d10929267615c87dc930303644c0499b88da147a4ccc22b0fb922f608b83428e1b1c3420f4709883e22f438449978912124a4cac53f0aa5264e08884b2932308d413b498f808a09fa4c6c1d10251069606681a49317155c4c4c64b092d261e1ea8900930b0f5424c498386d20cfa4c0c1c512ff0154097497d83d2061a4bdc111068125e603f818692ef0b8c1e14975826a0a2a4b9c5ad0c911c3e128833e8d27107c349870e92e314fc4b7c2350ad125b603f82b88d170c6c07a80f9000a1a2434586a7011e25ae11e837d066525a616a8219054d06960d2815e92cf0154095496581e204a24b1c1110685234e1e283cd0732234a4b0c587048209da4afc08f071e1bf635587370df925762ea865492b7043c25845718ae20a3a4acc1af0139255e2ff857292ab043404e49538bca15d2180c30101390c0e18b830301392546241809c85a702dc169809c8d0f1a1c384841e929f14fc2aa494d8e821a22101c3f30b560fba0fec1fd0126080a4a5c0a301420eea4a4c5b90b7a154a4a3c1a909aa14424a2c4890945250e1fe80a507f525060f481eb103924a61828928927f0e0419a493d86b61eaa49dc5ed0c3d24e61f684b6926f0d6c3b749358e16107a499c22b0ed524c63d1892f86b61e3a2e0c5c106ad24b6282866e92570e044124929844a0a2a493c4ed0cc524961cb83990139248e14982150529248612a809c923f08ac1848294923b0e741a0491b84b20a42382c7370e0924661f684b2922f0c141158294922b09441a14913872a19b2488c53f0b06155a487c3cf07a2104a486c3cd07860e5433e490b855e0ac422680809213095448242d185a2241e0d0809c920b0e4419e490385fe0272454c8a9064a033a21ec415082610f41f049018912125a32cc35f0cb123fe1f6857891fb1ae4360c7410d8123ee182822b051523e647c83050612208247cc7c706261f6236fc7410dbd20ae415801891ef11fc20a48f58eb2213404e48f38ff61d3400c48f18626191a477c3810cc523b6047841f0d4e1d0438548eb867e0d0c0d5811c91d3072c28d48e7834a033408d48e589da146a471c1c30779238612c857891bf135c0d3839e91bb136c26c843291b7164442148d983e60f3246bc08f00b21a9439f869a8d5f1c1c34cc08f0d321aba46ac079017509ae10c826a91a707b404e48d1861a0f22467c1e503f20272466c2410665232e1e9849691930ae415a8217054d231e0e883b6918b121429c48c38ffa23061ad8656917f01e415c48bd8d0e22ee39485dc9173072c1db42338012004c11948b7800a023c34487410d4d1a3e002868d8d1e1a3245ac005083e1a3439e870c9167023c17a88b18d4a1cfc37348af8cea19ba456c1ef03be0272455c6090cd922a6113822f0031229e2d48259052522963fe880311470f54249442f885e0062450c2410ace227e3268332913b03f4252489b848e17bc2b34899820213bc1ba88978946193c19a489588ce147a449c4e70a3522462ca85831109) (q (ReplayFast.packedGroup 6 0x193c244848d020e0dac4f54b1588761262589c299046e084a588c2cb0c452c3e024802504fd2be65628af8961b01245374b0b809e04bc05480a7151a021c58085a104fa188c13f85ed040e2c2c327831b0646125c12680250d121b62585c2070a9a2c2636c871f049a0e044db8663158a13ea57ac6a70b422bd2583c2e304ed2c16172836d07692c0e38f84fa96032bb4560812895ff0bac0e683ba95fb06ec57dc19902512be63558723134213ea57bcaf501a6036c571868895eb2b1456d40ad839e02b2579c48b09d2133a578c32104f608241b3835495df1224246894d929a041a574c4cd15d12b060cc8ac095db063c0c8866295d71b240ec4ae9818a1a32573c45908ae197a056c04f05de11c40564ae386422b8a572c4f115812b8e10f8543141a1942570c38315bf17c43304adb95b6193c1908323092e0f743444adb8a9a2b1c56d898a8a9b087c1108689091a19442a6849695bb2b1c2ac8adb87b61bc256cc231064d2b5e2eb870c95ab0dc452c4ad387260c0a568c2e307992b3e1b483c2959b1b6c1264acb8bda197a564c51d0c361992563c5cf0a821552562c48b09292b0e2f485cf0c412b061c286628f9300343e44abf879a0f1c1c988b0957b2adc43a4abb846a2ae607883469507205c5414ab789122a9a55ac3e30bca15ca559c37906f61a52558c4750d0e1c52557c371124d2ab619f83430356032c08e4aab87aa1002554c7e9002e003400a8756954f036424a4aa585b60992551c3d30aad2a861ea8556953f11bc2328a8e953b1a5438183e89537090454cc5870a7e15a254bc59d152b0f544c54a6d801a29b2549c08f0d561b8c3628a91853a05541ab4a8f89d213c44764a8d809e2a2e0e7812e8b4701542d1827e951304bc094804f13852a1e024827a950b123424a4a83802e00540068750950313340aa4a7f94ca201252ec14914b929f623388ec94f7167452d4a7987c612ba53bc5bf14eb0014371829c94e7061c0c180e502bd23f6062815511fa0412538c2ed077529be1c0831b13d624fa536c017002a23ca4f5c83706651f2600b87c8906f08f441b493589ca146a487c9b714ca0da4272866e906f08e44e1483588aa1abc1f5483381260c62418c59b0f7120be30585ca905b0c141e1482b861a19ec1e448298a6e14d423f867e904f019424180ba9023150432847e38a8619423e4c0150e8900663b080188f5f1d743f147938ec61f223b9c7430ee51d5e3a587ae8ea31d3c3c947458eb220aa3a0c75b0e811cfe3af873e8e7b1d1439e47378eca1cda39ac7470e691cae3a4872a8e4b1d4c392420388ba080a219c75708650f4602183d084d7010413543f388ba0fca1f7c45d07dd0fc622e83f08dff1d5c37f43eb88aa0faa1f4c45507d10f9e22a83e688671d442194017802e10ca006c00d0865005600a8432803320cc00c47e3905e00623e4c83500311dce3b980188f5f1f8c00c4793902200623a0c82d00311cfe41880188e7b1e4c00c4737906e006239ac7af00311cae3e480188e4b209c00c46ff90520062216c42d00310f461e880188847108c00c46978dfe1a5a37cc6ff0df11bb637f86ec8dcb1bfc37246d38dfe1b4a363c6ff0d8d1afe37f86be8d431bfc350441f8e4a107a047c725011d001639280048da31c94368471b8e4a1c6a348c7370d211c4639b87348db71cf436d46d58e7a1b5235dc73d0d751ad639e86b48e071cf438146f18e8224d2344c7410d111ace3a0872a8d5b1d0437846a98e821aca352c73f0d49107e388841e811f1ab404746a58d4a023a34ac6a9011d001634a80048d231a4400246978d2e0012385c4590e1510f6487843c93d316b44f447fb90021fea4a7c583129d080e1e88202927f0c6c49f45fb88b217ea23ac45308e917e622c85f88bfb11642fe44ff88ae13fa27dc45709f513f622b84fc88e7114c239447788a611da307c5a913d50b4e23082d280df00f4037406b807a01aa036c03d00d9121e22d8486823b00fc08e411b807e046a135c2d504d509a6020826884cb0104132451188c2183a131c04104c50f7e22f8510879f0f3c1ef461188c2184228ac45f0a29144e22f851287e70f441f943ef87a20fba309c4610c25099e020826687e30f441f8494788be251a473c03f11cd29ae49286790a12288e3388a230a710f2e1ca8677079529a62f68a678a7e159a532c48901fa128a355c6ab011d298e082894d800a253435c4a618cc619841998335119a13b42dc823d020a17e435f86ff0e75297e2f286728dfb1234328438b8dfa0e2a344c68900092976068818094b70f541fe4a598bda19822d8c5b1082d295e052827e94ab0a941584a538bca159a528c4e50ce5293e1ea83fa949b0f542ac42d1816e0b42525c64d0aa9292608b8340948f12fc0a046358a1214e431a8670948b0c3c17e809c91ab180c2e546c380ca2352346c155000a1a3436143a389ca198a1d0c3a301360e82385c41f0bf21c2c3a08730948712fc23f8534948313942564a3f82320d0251ec03f00820d1a51dc3c30a5a0f1251cc111095d263e4c7814693df20044f7452b8c8214ac3214a37891212340824a3589f213cc4764a33941a124a518c6770c0a1902364c6c9011d28be28c83f7094128b63ad84e5095d28ae11c82129453023c0ea86c98d4a1cfc3644a27812a024c1d34a258c16) (ReplayFast.packedGroup 6 0x153406880d90f4606040c38189010a02243b1886107520dbc0dd83670fb601e404e86e1111e1a045608663025a139427c805510f2211c25c88288dc30524445867511020a1e3ed82e301b6034c571868f0dc21c642e0864d06361fd41cd8add0aae154c10e82750b9a04b415880f1050d2b761ed83d5165917061ab829d0b7615042e084910aa515364458b01111e19d433b8881104606f457e851a86cf0dbc0dd83ba86a71e142a68add01a2036406980db0f4606040a482e31116217c5bd88230cee223c5678ae30cc21a3c16186e10de60d9c1a985bf05392dee17582e516e52de62ab829b16df0f6c2ee4add91162b7442f88810cf619d4411888f16860b941b88b3f95f2198a56ec2e31116217c5628a8d15ba208c33b888f16de2b3c5994add951a07444c682e515ba04ba578c1c502511536445878510be153406980db15e2220433d86751046223c1b88aff077619845b98127059609f2578c0d10f0a2bc406d80d301a2217c5b98b19104619dc44783830cc20b2c59f83269633074458c4b73889a1a5257bc24d04f91536445885f15ee220433d86751046223c5a183710cc619845628af90596268413b849509f6193c2a6871e95ef222c42f8ac5151a2bdc4118677111e2dbc1c18661124e17942fb82cb10f2221c13e8055108e169c4e24b6f90be1a6434a86a716de08845b34b6f90be262c1ed87130a8215542dc87db0cc20c345674b67843e2dbc2a64af7951a07444c683bb025e0db456ec04913d51a2e03f844e81e703cc3ed446b86361a54345823d066d107655d827c81e71e14437880d083a208c079808908d6223c1c28b0115c6198c33080d901a6036c34781950bd21b84379829d06ce0d4a235c8610ec60624458867902d222040de812901a203643d18b73030d03ce30a880d10be03cc447867d15c2145c23582ef15ed11ae570885f08d62b7406880d301b62d4e571868f0d2a2bc602786ef84fe182e10e832681e7208c406885f0cf2220407982e705de1a9434a86ef15ea034406c80d301b61e8c34781810a86087c0a485550c3a2bc4093851e81e719e4440876310c203cc5b284c909162b145b08aa7092603443d18181030e05240d28079099e249427284e70ce621e42f2860b096e188444383e30a92159256ec48b15c22c2c57c8b53092e023c32f86630aa2152436e85ed070209dc3288321049925e634a86a715b617f606980db089b2b8c347443586fe0cd20b4c0f101f2273c3fa414b958e2b742eb86f081e710d42128615101a217c28b867d0cb625e40b48b650b9a11340448085031206f42fe80f30442087c34786a300e629cc0a587a292f3122c5628aa701a225e43d1446b95862d9c5618ae10442087c5ba862516f22c2c23580d311692de634a8b6301a61a3a0b4c6150ec6218428b867d16ca02240c481bd116203cc5bc821d16f60ae43d18071029703640a5816896f3196c42f8ac704ee09fc11a80490bfa175c389869704722de2079c0d301e604a22fecac70c42253c56e87310bf92dee4308763031222c410e82b916e701e449283c296cb217c5b98ac704ee09fc11a804f16ca175c37886a7047a2de63fa8b77872a0cfa5b9c85f0442087c5ba862508e2217c310862508ce17ac5b4c48d01a612524e7c395068110763c2880d10de0bb44d587a30c2a0ea4341867f164e217c5b489cf0b6e10745638b6116e601fc2848a72939f18541d4867f0cb61a0c28b880d0f0a2c9c176885f139e168c13b827f009e2c465888ab9891603224e7c785101a2c9c30a83a90d0619fc32d8517043a088410f89cf09162ae42a8849716e303441934ab9964e0bb442f86210c4a054413e823516e22bfc0e6836906d604b455c87f482a3106402a804f08e61c6438a868f0d4a0c8c0a8836d058e0d5a4e7c61507521a0c33f82ed10be2dcc27286690a0a21e44d0894514ca03c409187f5139e09f25b4c51705da13242818b6916e7088410f8b7316eb175c2e785510e261a5c24680d3092d2dce17686210bca19cc1b48aff07762d8c06981270d1e09f416586948193107420c82ed0b4609dc13f8049009e2dc431184730e321c54352836d046e0eec59a868f024a0c8c0a880c896e30b2c04786950e7217f42b0823b0ca22dbe191868e96db188431282cb135b26b42394b6b8bca172a5b4cac716cf168c13b827f009e2c465b285d70de21c5c353847316212d963108add05961a9a5b1c6210c4a2c9454285ea96c3218400b800d002a1e4a5afc07912492d7615182b08f9321343e44b5b88fa14e20e0c04f038204ba5acc47f0a712d5e25c881a95ef2bdc3534b55809e09fa5a9c6a70c4a188459285e9158a1bc25a8c079124a0f225a7c389070e1a9a5a6c239063a0cdc091827c9697087c2aa4b4981ca03b44794b47832e04a25a2c369139d2d0e0278b2a9683072428f4b3f843a09da45cc35911712cf6114896d002d2cee13b801d04f92ce61ac89a4966f039407687728bd71a2434786a70bd61c3259ac27f024e0eea599c2c30cc12cc62a38568965f13ac28d4b2d88ea147a595c1cd025d2ca622984590c452c9e1b781bb14e12c9621b8498964701240974b2185ce0b2416682770aa2188258fc2e70c461894165855104ed17062e08650963b1c4c34b8b1b86421f8a58cc36d07752c5e22984570a3927ae35586bd092a))) (q (q (ReplayFast.packedGroup 6 0x21341ae87d10f320c3456e85b9159e198c2748b53010e013c54681cf01a2147c0c3846901562ae4385827d04821faa5a9c86d0fa20c342dc87990b9a212c5a985db151d2d5e18d88cc96a7212c3ac884d05960b0c59d827714de08743f58b4d857201e45a64add8cbe19842768add10cd2d364ff83c29053230440c429990520a6432b45c18702198214cc65306ba2c6414c8b4d0b811d761c083568b83036c06980d10bb62c2433d867710aa214c3ae879d0faa220c0c3818115c62ae40a480050fde1b8c18d8a6f0702021c2e04b0990b62c225a6c65306ba2c6414c80db01a62844068835d0bb62c2433b8ae3167e22d41a5c4e915e60d2c3314b3f8eca21943d287dd0d1e061c3868ab909161fdc249831b141d2cae55c8186961303443b0885d0f421f640c38ab90fe60c6c571868f0e1a1b1e2458a0f09250a6624a84990c9e122c246843b1612284454687130d8e2c7c1ee8ae50d2e23b40aa838305320d5a58cc5d30ca52c261d48b090cf619e442d8b1911192c261d4885310fe1bc438686771612220a414c8c11052195a58cc70d0de22c265808b0890532054410835d0f8e1e4432985d30bb62cac40e8675104a2c6406880d301b62b8c0c0869702921c4c2458493099e0f5427284f310262d5c4144b19892a1264245848d07ba1c4c58c8697009e0d4c053812e965717343a78817102a208428b86810cb62c7c06880d301b6061c0c0807900fa01fc595809d05762cfc02781cf0a3e02ac1a9827f0d2e15443898b4b8916124a59fcb1f01b6034c5b981bd0a36147c0cc84eb025a1bc402a871708e92cae0ac815715061d443008b27854a172a58fcac513422a344c286f10e2e1c7c23a851f0a3206f427f4b099632021c027812f014e0d4c13e84190d1e0c8c24686510a7e2c2258cc6f10e3e1c4c3698b0111da07641c18129025e198c02484fb091203dc58e45f58bea1982588c1cd07792c364ed854c957301e44ff8ab8961706f407c812c95eb17a43304add8eb221341b483810fd62b6e1e18a3f11612b4e3ce80e501da1eba568c05507fd2ae619382ab078529ae2ec86529447063c0c583569423114c22b851893d70e0419949ab8a862d2a465c7cd11d918d606888ca8a9b01c43df436786d20eda079c94b165502162f3856480e3166c079880d010a0d9c038446b879a2b4c1e3436790461f6c0b4c30d0799054637382f681930f2431a8302815b0ccc41b833480e31e14437888b00e202b41c28ac115ca2bb43318881025a139427c80550a6e21e425c8846815b208c0568ad101b6034c0688ae110be2d4a056cae110be2c2c2a6407190461e14437888f0192034406c87a3030e0a1c3fa831b015a01c40b48434815b1d8c43082e307922d7c3ed407181b21e8c14387f501a2061c03880db01a6222c42f8b4d0d1e11ac056815111010326411876310c203240c487db11620f32064c88b10de032417782e710be2bd2064c86f0f0a222c44780c91102222c41181510f090a1e1ca83c682a31d8c430885f0fb6054404f830b07920da41ca87f506360cd41998419106d05465358a1081932b144478b65104502163c2886f01e61d8c40688610192054406880d90f4626ac044808503120dbc0dd83670fb6061c03c809d050e223c57286631102139455c42878fb603643d180d1030e01fc0c0814905c61854143888113d614e4509850316c126ae3c280db01a6217c4d5888f06e2198c2728b7b0f0a0eec0e88ab9110126ae3c280db01a6217c5bd8785135622045118ab993d614e2555c1cd0d29288e272850510f2251453280f1024604843fa827d168a0eea4d5c78501b6034c42f81d116320eec1b4836b0fea2dcc027841d883a04b20a8c86f01e603243c2880d1686054457e81bb06ce2c04094812f05c6223c07d827504e621e44bf898b07b626ac28e888113d6141429c49ab908e1854231847514321c6444387030a7e168e1f3856882a321bc07980c90f0a203442f815106e2198c33084e50b460b941658b1904fa220402a853908fe211a2d1c3710cc62d0c3558af90d7a07444c68aaf150a04bc586810682a321bc3c280f30192217c40681511102223c5a1876310c227ac29c850510f224041ee85a305760b944d587a30dc21f6a4f5c46308fe211c4bcc05515551b862848503013a01e453945a390be1a6434a86a70e0e2d9c54b884708fe14e4272850510f21224250894501ee0fa4347853f064219420a8cb4303a22634097804913d60b9458c40c98f0a203444582ed13561e8c593885f0192034406980db0302061c03887db00f2054444085a3111e2b841b88aff16e5168e3c280db01a60344176876310c2217c2d1809d05762d4a2d1c509034e288a0a8c0db01a60bb40568b1916e503263c2880d11162c9c42f8b4301922b841b886e1167d03263c2880d1116217c37082ed0192054420cc049044209fa0a8c2ed164e054402a89670b460f5413e821f092e08f4577415196860bb45938151158e2c4413b415185da087c4bc84190916125c58f85510c422db40a8827c92f32dd45b140c98dc22d0c59389791572122c11080c895732d0c59386a70d2a1b844bc8b6715711b865a182ed164e2c642a6cac515b61a9a079c59b01e50d4e13f820704f903ce437880d01e6222c1a9854d104619ec33b888115ca223a2a6c78506a6) (ReplayFast.packedGroup 6 0x257a5dcc8b107892ede236851c976b12cc25681ad0196046a5d9c61b0cc12ec619f83690cc92ebe24484a0975b0de417483ba95af173c56b4bab808a0b8c1454ba98c96159253ec47114f92e9e32780ac974b07441dd4ba383da0c441e64ba1845e089c4794b9f845e10ba5cec33706661a440cb86bd02092e6e16d82dd0cd92e66244848d0ad22e5e344870107cd2e4e29484de86030c541804b9187ce1c0c38646af8ace159411f86af07cd2e3e0cf811a971711fc20b40d78092035c097495593fe0cfc1a0826112a903ee07d80f7116d2e1618e831f0d112dfe1bb866296fb13b432f4ab589422ad432f4b7b85ba098a5b9c5530c96124a372c79f01da1b925afc78d01da1d5a5a9c11712312d462388b3f839e147a595c5bd0ca12c7e24484ed092a128c090851a961b0e044934add86360e0446644098a72102429b4a5d86fe0df434a408b8b36022a0a6c14d15e5232e441884910f611fc25c853c917f0fb44ec46e58f3e039439f46e183a2147c249843708e90a6618588be8117153432b808b0532153437287c50ede200c3ff88010e9a2afc3ef89db10160c341e483690dc21e3c06c81c1092a193c5b280ac8dc3200c3b783a910021d344ed880b061a0f241b487ff02c20d8437a86530ba6176c34988cb0916201c45286e116b20e8c40748cb875205843ff88010e9a297458f880f01a2232a372c08b161a202c2a687f90f8a0d7c3c7876f100620043a6829915ba201c5bf85d30bb6173437280d1030e060403c86c716f62df40ab89ef148a0a8c30182b10c8a087423f8a0d114929fe272850514fd2b763fc87c506be1e3c3b788010e9a074428f865308c610e42e685d30dca03440c3818100f21b1c5bd8b7d02ae27bc52286030c891b1e114832685fb0f1c1e6830b1249022e2a6829901162d4c32b87790eee1dec3a1835d0ed61d9c55f876d063625ac4ed8783061a0f241b48335119a194c2e982fd0efe1b843c386630cc22b0427285f916b214dc399873b0eea1314381869909360fac1ea894285fb1de43a1876b157e1db418d8783061a0f241b4833514c21b1c17e4a61831a066428d42fd8ef21d0c3b58abf0eda0c6c3c1830d07920da419a896b0eee0bf43c38a6116550bf63bc87770e86249404f85db11d9062e1b7818b076d022e14c854d01160bf44ed8adc96131b7c39885f895bb21b40b487d08f2f012409542fd811620a42a6428781da03943a2408b8a9a0a6417e86530baa022a064c3230df9022e04686530ba6176c04580d101a6036c584828715ce11443aa879714221f3442988630192232e5af8186850f0234045865301a2036c2ed80d30ba62c245718657116a122c14384930a9215441ea865117220c6c1a486610cc613cc27b834b16e6013c344827f0d722b721a5c2cb058609da143c5db0ba6122c1a58493050e2cfc2a4865106361e343e1874b0fd2061c1868b50811b0d7432b408b8ca6176c2e9849509322e2c325848b07aa2e1422a8459011602345088ae70aca232a5c2c49509162e2c3868b8511da2c0458f8b8e8317062c1a8482b85861c2a370c82b072e249437088c4919723b4465885310b6218c41c8857061a11fc50c496b863625aa5c7cb93171e2e5618d80f908692e4e4b3818d12fd2e46328831b171f0a1c3f9878d0f861fdc3f7874b0fd21f9441583970dc22d62143c287079a1f74186888c971b192c2b442fd8a9a0a645bf85d50cae0d6c1ae88210f221f1c2e985db05fa13242458493092a0f540688813030e060403f81491506133c2728b59103a13a441285fd8c0219aa17ec8150e1a2e1417e85fd17152b760538adc9717013c24c812f0aa21136053827e85fb205438986ed0e1a1f1c47682f708320bf4069844c85fb208440a8b01104a2c7c17e881c970b2e1406980db0d1e2c4e190821f0a862c4a5c2c49509322d94327864b091a1544589868e941f0fec41c49798e1a150c34748d5941e125a17ec74f102e235417e846308fe25e440942fd8a72284c17e86e091ab235429c853708c611fc262881300aa259c1ff80f107c612da46ac5030a122a0c03f8a7285330a643b788030a9a23545c2865697130cc413e4adf8de22d3c56f88ec970f03e40944b858ca60ea42ea880b0cf619dc403880f0ffe174c2ed8a5d01b226040e281c1158a2ac428f4a5d8ffe1e3c1b086f50d262b1452e8af297071a3c379836091ab153446a865697030b941bc83b491ab2dfc2e682990ff21dbc401854d06be1e3c3e285d50ba6176c40586e501a2061c0c08079064e0aa41148b7b16fa055c46a89ee8dcb1f143ff8b43092a12645b2864f0c96122c24685510e261b9434b820516922df40c3818102ae01e44f782bb11da0a7c0dd8213025e04a4139819707752dfe329854c96fb2d24479807d030d2d9e2d38b6696f720045a48187030201f403f88f302b629b25b3c25f0ae92cde13883388533153414c877b166e2d4a5b2c3dd0442262a59bc7790eee1d0c4ed87830cf619dc3bf878715ca195c329835d06961dac3b385d3165603440c38ab90eda0c6c49f838114c302fc5304b2b8ed61de43bb87430932268424a843b091a1c4c1ee86bf0d2e0414102893f166e2cac3b64b6386361d725a9c8c10ee12b76083812c8eb30a8c2e542998a9a2c3414c886d105219ec33b886910e2194c32b886d0eb2)) (q (ReplayFast.packedGroup 6 0x1fd452b8959064e03945af82a10f85256610b874b0fd22fcc0f887ef190a1fdc15d81b312b21f0a52bc2170e961fa45f981dd060607c43f78c850fee0aec0d987c312b20c9c0bc82ae92b3087411587a90b36194c28d851f0ba6176c54785cb8156295a220c6470882190210bc7c3061a085c3a587e912b231dc64283c3144e069c2e5809d02e631ec554c2d7055d25663e18217061a1d2c3f48183030200bc03f807901ca31ec3ab8a5515520f0c60c895909ad172e3a587e9030e0604193807f00fa069c1548229055a02743ab82df02b6172c5544c898b3231f61ea8c14842f31f410b81f10cf60f3210bc74b0fd2085c3fb8c858cee311463f81dd06051f9e6448326842f32143f787eb0fea1d2c3f487e70ca6174c2ed8c890f52085c0d981e917e6147c28d876d057613a427884ed151e1c3405286bb177d322611587c2842f1f9c3fa8c850fde1fac32985d30bb6085c644870d18ee087430a8c8b06d2198c330859b0f860d2c114870b0eae244429f80bd07ba0f543478b911379322e63e83c29913132457984dd0292112c0bf4c878cc60b3432f4c85842e0c9a641c04f02593206047873898ff0f341e38317124931f618687c298f30a8c15a42178f8631e410b4c7b81ca08a43ab4c79939a1fd210bc0ed061a05f415a82b9042e03943ab4c778fea1f0c186823100fa274a63ac0bf020d31ce35586bd020d31c602a812c98df312c19f821b05ae0e92364c6c903ad31b611482310f252e6e5cd834692a708d44a94c6b8bc2177c5b04c698b2a188a5f2c063027d2ea60278be495bf2b9c56f4b6d88a62ea2594cb2916d930b622b8af89733192c5cc45eb88b217aa5ffcb1717fd30062d48c009643165c5904a9f88ae2a7a5ddc45717752f1e22c8bc694fb114c53e4bc988ae2f2251ac45714692a3e22b8a8e9723115c5c84bfb801e30b25e2c00b178926e643188ec920f310448341ff816a07fa4cac011137125b62f0896c8b0b16144ca48ab8cee22aa536c5a717f520064008a6c983b010c60e42038086080a1f9c04307e50fc602183f098cf05240bb8357052e0ad2613c865001a309a042c48b091a1a5c0424c6584320992042c7070e260f9c0424be1809e01245f0451589a21452550c53f0b0a2a82631c0d102850806231851e83ff08040ff4af181fa2bc2613c865002e005439b4ba98c3a309a254c4ab0952103a2c5c58b07ca2ea42524c61862230a262fc4b7080612c247fc5ab11fd2e4627684e91721317662b8ba313fd316e1b4892691d7310447543ef80860fba62cc9ff147e027202dc31100b60a5262bc3c5078e0bfc5f94c5581b226124dcc0131371314e08b84b688df11bc0e9851e98a311bc28e4c4f8b0a26d629f89b4989b11bc2004c4b868606ac19f4c49835e12da623c947096d31161e683c5072e2fca621c4d909ad310601f8041068530fe12a839b067d199e11682948b87032c1a0456d84b215d419f83430356199a124c53f11da1a542e985f30b861b6c2b68209049130f61bc8c3b8bee198248ec113123930e627686530a32185c5be4c37844e08bc39b4c3586d2198a5d8c4ed14d217b411a8bb091570e5c45545818baa1602619cb4f0d4e13c433145818a7e16042aa4c2d93fe30b404e4c3188c2117c3354c2f8a7e16042b34c2d82260d02615c069052930a60338294984f29f430d85c2984b15d4201857c9847140c3374c2184be0d0a016c02d07c1307e4ee8822983b10141f74c1b85da0ed22bdc5ab07da15ea60cc2d705b6086a52ac5df14a906b60d68336982f19dc1ca83c4982b125c3258552982713a428d4c1184b20d0a607c235051530360848342981711b428c49798a8225e2604c31105fe27fc04e8345821a0d12603c1670a3d183630683970cd9301608681449807051c0cf81429803096414981470286067c1804bff8582147c28d80ab03361a525fec2c3057e159a153c2b9055e177c1534bf383da2fca5fdc5ff13892fe6189828c97eb17fc2ba496d861225b23a6c80d0e9a16544054bf383ba02723a6c74d0b361eaa3a6c74d0ff21f1418487c504560d7c3c7857f051a0c9c5a482530b0620223a6cbf30afe160c2cd88090f561f1418988010e9a2fe45fa880717fa118c2418bff101e2fec4e2880497ff19dc492866c97f713b45fd81b30a392ff618989cd0c852fee567892697f30c4c2f285ff0c0e1814407865f0cc213941b48bf917f619ec31488dd11920fb41e188010e9a02c404e819f096d2fee4e6864897f31394302860710021d34318847f09060f2446e809d033e24e25fbc18102fe112c0414bf58cf611fc3234bf38b321ff24a8ca1917da25425f8c0a3014a18925f7c5050cea19aa5f6c6050cd606bc3364b8d971a12825f5c10d12392fa61f284a097cf1a4c39184fe97cb073c09648b7847a08e445b41ad84e204aa08dc1ad02352f8e0e8851a97c32e143534bdf8c9e12925eec5d3043e22d25edc0fd17b30f944fa4bd781e212c25eac12b17a7034c06d868897a3034c0954b89971204b25e7cb85066d2f361b481b307852f2e17581d307792f2627784e711d92ee60f681dd13fe2ee25e3c5f10bd223b25e2c22d00fa0ae415785c7054d2f0e0e2851a8ccf199c16f83a4978308d42b54bbf825e04b40698106820702fc0814bbd8b0217b44d84a698b0229a25ddc4ed09de) (ReplayFast.packedGroup 6 0x9c5cf4d1591ba342e27689451a0703c468148dd804e237432b8b9f10f123760138b9f10f20d6c46e8d0a973f044425e834306820fc416d8b9e9a27342c32b4d11948a0ae2632c2d518c9343e643851b0a322bb40548a289a1b0ed41db82eb0d91342e33183ad0a3533b62af865099bb117c3e94cbf970233b2624c0a10d9115d601e8574973f31241d241399932069c0bf40279882009c12c8343067e312c0888109027232fc10182df0c2233741138b9e99bb09641a1813902223372678c2df0405009e67880271a131e44683c8231a0b02343fc4d0398b60d02680c0e301d61d42678c02719e233ea67ec2310f5d33c60138cf10f4a27444474cf199e2009c67e80f119ff33fc680835f0f32117c3cd4d018cae33fe43c845f10dd33f60138cf106820da46748cfd06be249c43c4cfd924e1e6a678c1110686098461084bd004e33c467dc79d19f327444404cf182220d041b483a5156a336c1934ce9876e072c6744ab581c603ac39e88b911e5009e6788825004e207440d84ed103213042448c1f0b4e2ad2678ccf119ef220467ac8c1100d33c66788cf39152223a678c02719c633541b4837106822374402880301e2251266ac66311822372013ccd501d2044425e802699df206c628c2591306249a0e4c1c918a133b667583bd076e0bac5594ceb836e071c34a4a9d88aa2a72674c6570f45339e4c28ce101aa037410f868e99cb1a5455982e50775338e43c8aaf101933861ea8a3313090f5e1eb849299bf06fc28d46b181be2b8c342c6850d61009e1a18341027e09841d28093034e009a66ec91b0b56130266dc093034204fc015806e99b309642d4857899af321c385865e99ab04dc669c1e7120d251e08b80cf128e314a668c7dd045208c439b4ccf84b2089c6374ccd805600e420848eb802623aa665c3f1132525de09f804512ee09f2604c2591811332628586728887110c26e4cc783e6078404e4cc58a1619aa661c37305d20ed2660c4d916c132fe18088a68d870c3c0f386c2947f02744fd8a3e8aeb019404e42038afa080c2ba4cbd8cee0c4c1e24c9f8b52327a65dc5950b32211265cc015001a005c3d74217842e1fca65bc4750a3106960d2817e996b03440954caf88fe32ba659c60517dd32c633a888a91d7097c4754caf8c0a169c31f49d98b4e276245fc5a7117d32b600b8724995700fc02184b28a1f27ec337866d0a1e32a6304809c994f0fc42564ca3832e04b2650c3690679327e3028574993b081400c411b823612b2481c2ed077910862108902988b10846224c7f884231fa5a6c421169930262108c0898af108462b4bfb88422fea62cc42118b131762108c5c977310845dc495188422542600c42118012fce2108bf285fb108417e495588422552180c42106012cf62108b3c95b7108456d4ab988422ae2235c42108d52afe2108abe801b1084006401588420052458c4211161005e210801693ff10844ff42d188420b424fdc42113f524962108924924310844904a4588422912483c421120d0c0e2108302919f108446748d38842234a04ec421013922b621088ac993305fc0c384d302bd1bb617b86ed0e0d32561f183fc98631aec0834b4186d60ed2588c3d3082121961788b1090c30bc41dd485d88e22d0242cc6970e0d108643089db0841215624488a28daf001436b822290a301b4145484d81da01f40c24817859209da3e7c8b7066d1de60b3851a804f05fc013806e88c307a41e1445f89da251222ecbd31859116e0b38494811709b404544518d3e015a215c5430425098e10c8262885303c4253442190c2114422f846108b6327442e863f0cf6205c321867510ca0b8c214842b0842328422e83b488bf1f3c42e8451193a116c23086430c7e2184186868108be0c3440b82e30ef1117e22f8461193120ee11582b08fd30dac45c445188a221823d9cc9f0cad11761b8880088a311742284779885210ac2108c9f07691bfe120833888bb328432b445190ba11443d985a90b5a216441d845d109908b6116802f057118ee115832688bb0f544c2891101a2182a228c817193a217422d846108a2328c42a445188a2205c42e84290856108422e8800893b12742b4445d8fd2117443286771861117622e845f1929114640b863b0ef2329c42a845110a21f3c42e830d182e219458f884c88a315fc40b863b0ef2117422f849b18a621343e78c7710c2194c2ed85d308a20344193822904621bfa228c85d16d215fc2288ac5130a125445a86f11076192c38085a707ce26f442c4ca790ba116c64e8461194518ee64e885d08b6118431d8ca38cf6328a31dcc9d10ba116c2308ca310aa18ec33b8865194e32944284ca788ba117c08884b6994b13b44938bcd979a146a651cca30c8932561c0893f124e03c464a4ca3861a1f3a650c4290856108464fc35b1001327642e87cf085227346354c9b817e0cda64cc3690ce5325e18f80f5066d325625b885093d70c6c4f54c938b361ef24c8c21b05c62642648c0e9064d323e2cd87b484f30b2c1618278977b122444e4a41977a2b2c1f18a40991b27b43314acd959a2aca645c3690769321615a82af0b9a08742aa4c7b8baa15624e5c053139527ce21389f298ef036c5b24b5f8d261bd41b0424d8d121b641264a578fea085c4ed87f292b30a841574217842e1fa43a58bf302c2)))) (q (q (ReplayFast.packedGroup 6 0x219a505c4d3097a0fd4074811f124e1fb4505832689a703a426084d30fd621bc3e88327046208a43a2810b019e200c0a4831b06b60d42269c11f180603a408f8327043a30dc41c884709a6194c33182eb05ca30cc2e985db09d21bc261bc11f181705845d84c0382c21f945d8c5a50d6d2e7e42c83e8933f29ac5e346b787aa33844c28493043e088424686918d221adc06f400188de29843538695133e1aec000810496f70f6c4cb4b4586ee198c1bb8333113e09dc525855705d60b9433085b907b628d250fc5790ae608545bd48a18482164433186ff113e287a18ac3770482233433186ff11420c7418f81990bee041435c86bd062a1a2255ac0a71a5d2abe1c087f895330ccc19a80ff116d28862768b7e9417166c427821d09a60bac17287d316fe08c411484f10e821a5435380bd0d76041419a864d170a26d61ee855689a7166c1dd827704fe06fc0e9823d0d2a1a7c02b801b16c9110e1ad8802807701f40c3817f0076134c221499f8d122e142468335017e125248dc3d50f9523863ed835b0f8910a62c8837708511aa632b87f48853090446686ff11420c7c33184590bee13c408286b90d7a2e1418ac6ab05d62cea0ffcc47019d04ce1bb83710fbd009e099802710e1040e20383f0804f04cc4128883004e10a408187a503961aa402e806903fe212418a851b09ca282c43d848907ca12544fa80d114411aa60998429004e26d4605887b0912267c0998429004e26d469441038652047c0b080e91a6a21ec470805d00d221240818315911209641a18ccf0629040e24483e5094a128424a8493033202fc011810301be1aa435c48e181d21d944da8147180630dc0f3809d04aa0a2c168833e885304cc4418825004e0ca43e088e119fe21ec244888f092a265c0688429008a246c3d281cb153223a248dc59b123510a61e98143028e03c40d984a50a3e0f8c1fb842891c3220c3e0832911c21e940e588e909ca282c43d888f153302341af8bcb134a2e7c1db48e18f8222242c8888301d234d443d83f30912265c1e988e1008a246e0748327043a334413d890182122ad2470c143028e03c40d984a50a3e0f94214c463081e212218ac1090e6d04ce099881d1532009c18a8cff19dd0c56099881d1532009c40f831500d2204c1f884291326206a18ac027153226d4099881f103a1d3c60583f3103613b45a28813062a2ec441041339532009c470803d00c604cc67f82591242312c678809c82672a644708063004e04cc0718109120e0502099c0271532238403483f113260114099887d10d22104439858307ca296a099c063007a04cc62d8920826701743a089150266346a470ca99004e26d44808d37155e16ac470891b044e08bc1e84aaf84b20cfc4da8cff155e21a442088731a4a0a2c168814701a2261a557c25919fe0cfc4da8c5110ce20fc68c828b05a2051c491c0d1130924064808027153226d469b8c0b07e60c54491887f1a7621f2491cc3912462ec455743158b5a0c5421e822f052930e61f983f5136a213c43a88670a7e160c69e8d1b0f36034407581cb087a1d0424c85ad040a125428f843707ba021443b4c0b822234d44c9891519c5248e4428c39110d24061f88027153226d44c9890110fa21a4420887307ca27d40788d27028524060138a9907e2264c69b89011a7e13b4491884318162212491c42917622112480c9b512020c5414a8923045e346439f84290e4926d6071810902850c561808315021a241c6024901936a21d4435884309da0f544a2890101e2318a4dac57f1a7e13b466989b511d21e524dacd1f01c626d40868c4f060234724dac343046a26d268fcc0302860c040848c4f1a3b08d4145821d15423472669c0e919a6050c0788d1e9a7f345c69ec0e919a6346a69dcad5100d0ee617183b892df0f8c4b74d39807a050a214c58307ca13b42144d37812e02641d28a3c99a704240708142968b163c1f28428955f2abc4054ab5846a0d0a214c42916892a660138a99103a220455a89d10f392ad607487d5064e08c411487af0212334c0a04a999532009c55a881f19fe206c685881899ff044469a84b3184233e60718ce381d60f4255acce31532009c07180e901d634dc67c8cff01e20d046108369156934de3cf89d1110d33e608884b318420f4254cc0271532207467c8d2d900e03a4690c79d011a220267cc7b91a6a21cc4038cf91a4134ae32b88809a43047c429837111020d6c61e866309f2343254cca991a4234ac40d80d113422062695c02702220d0c1a082db1a560e92690ca99004e34d440d881909da25140788d2102812a666718cd5004e044425983e301d20d0c11a8a990f7e27443c44ce3804e34d466acce31a2634b466a4d35822234ce0a18141016a241a698c4ed094534be055851c9a5b0dc44024d2b835e12c2694cc37064d0896112828b05f20c1c04e4d1389da344a693c0eb122a1eba692c227045e1eba691c0e701c21eba690c1b30a35347e68d845f064e3476113822f0e89346e1938d19844e08bc3a04d178f36274443c4d15846a313a5a2c4a10c96198c5a285689a1f1bac17a4cf780c6079c09f4bbb87e20e8c25b4b9f85ca2eea013c02711bb33cc412402791ba206446e881d102a047c41180270cae206c27684890a36116c6874aa5954a0d0a46eccf71a2a23745578802804f) (q (ReplayFast.packedGroup 6 0xc0461482550519044e0898157019d30a62d683011852027266cc251051923de25d83ef19b1050e25f806911ee050c08883f299f707ac0748146810f021c0eb4cf98afa0f8c2524cf193a21e7c677ca210fad33a613083a499cf089c3c94cd58976044469a8cd5122a33e266fccdf0401339652c87d899c70f6c2494cdf8ab60fcc42384bf00d223dc52c888a99ab12ec4c94cd390f212241f284a501e234541a14cd18f2a28843e548f78b5a23da65bc3d51222087464842498f360f542c283e509e613e42ed8943049132360888a3912de0d0a5f4c48917d124ce180893305192e2e01480371715318e6318c718456089c117872a98c71e9c11882290e69311e0848340964707343534201840222041008cf492a727ac4a986608b7b08f42fc420198c631c42de820118c631c459181d110be0edc5d289ed05ca09d4175812f01b2034c10f8bd30d1e1a9c3798c4698e32c8c32d83a900021e12618cc310f45318e1fc8b2384020874329855116e21262100c65b075208024f6c0db16451ade08b84b08403000410089ed06e21dbc1fc81d106f20dec1bb865315ce344c5b486b6986303b43c949ed84da316c2dec1d10cc6115c4f64201800208042de8bb0963f01542d2827e8b7b0dc42de87aa8d6f304c28f86b70bb6174c052870d186204b22dec5bd07f11ade60985d9163223b22ecc5db0ca516f60e8837906f60dc432b865307562b9c58f8b691826147c21c85d90d6e013c2de46b786f20dec1bb8ab30d321aec38e810718e211d22ecc5d114f90fe61b8880c840300043408c5b0bb2231c5d282e303a219842f283f906b6202c32985cd040219122ecc1d118c61efc32986630bb213a435b4c6383a229c262dc785168b23043b749ed93da2d12628c2d91191307e13f834b024e30b254fc22f044e006234dc0e50d3526f614b83568d3703b400c45f5970a02b22dec74d04fd031e063865087f30744609851f07f2119c35b43f983a2304c33285bd13da147c0e980d909322c9409783f90be916f60e8851b09da147c4f681d318260eec33283b70cc2186c34d82c319ca1a9c38186bb0d5a26f402a85a5153e0d942de8c1e937b199435385f5083610dc23483e713792cce59988b28beb11d438b87150de217d43524c4795ca0d924dec5910932124c5e9864b1379307e064812f025a09ec08380db106d1ade1dd82f10d6d2ece24c812f003e01625d8c3710edd1a8634c8a8f0e3a32da02cc4990a3e04bc0528b2507f211d402c86a10e3917ae23385ea9757122c246815495930f6c24c46b787761adc2788ac8968b1a6c3304aaf825e2eac1dd48dd89d2198a000c00111b9009e01389f480a7014c45b40278e020fa2000c027103a000444089d10f3a21ce074863b0fa91f9e1068650804f0004013881910de27443cc869194421f42013c001004e2d143f38aaf0fce047c439831f0d211f9e3f087f50fce27443c64b45968a204c0348c1f0b5a247c3e34b458f8e08ac59bc923064d2abe557811f10e6193c1158b7109292abe4e887da944308ac64847e781d21f9a4d8c583136121ce510837703a627b4199887306691a46327831d092a124c1ee869093db13c466f469b8776147c161869a83a7074c1dd80ab0a3d21ce33289ed092a21cc51b49ed8cca02fc08288738d7a1aac16586608ccb116422b866489a733f41934001800221a440e87b9004e1fbc1bb885309a6047c44088310cc627b443984f913a22d124f6c3770cc6139408f8853062a21f41eb884107aa2abc25684b10c9a0f8c0788557166e0ff2450c93f13da2dfa18ac3770b22228418a4b8d8b260f945c6473b891e133a234ca7d0bf21c2c39d84690d312abe64683348e1310e438446b7978e1982209c0eb15b1043e08784ae8003134c01380010fc21eb435b8aaf1032009c3f088150cc6139427484ed1036104c40f83d71026208c32b86530cc216e45d8816713091ade00080270f5a1f842698aaf0d6d26d61208a668d6f206401387e1023e166c33184e509da206c209881f07ae1adc409469b8156023c5d98d0e800333540008c02882714fc2c382410dfe03c425783e30ad100e621e8039082510a611089b48003311c000837709a6200c646893e8003126c623837709a6047c2148b7f08de13941eb84e908ae126c21483770b36000442386530baa176c33085d30e161a1c4158087047a1a6c13e8bd79676015a000c4f109ca0ddc24d800117ae0ce2237c887118220221ebc3ed096a03c4628400188ae08f411c846f00021a9c19a8b850c9e0f5a628c339046a19842f2857c988f009c61cc7f50d531aa41ad87de962f253c48883db0e11134e58b881d09a633ea612c2eb038e0eea58bc4d3162e34225d8c5a50a3e1194673870c962f134c0138b170f121ea41bb88b90f552c5e269802717622c5c1bb87f506be1aa258bc1cb162e33a41dd835f05d621bc47484f109da339443c84bd108e16946734bb1823e1e643d18d131a2e12f45d88794968b201c1ad896b1a19134e269881d004e1fbc3dc837710d219842f280e9064e087461c8831097a21cc4508b4510fa08d46124c3990d2210454bc5a507aa28cc54b44d389a6302e3d68c038f7e24f649e86569417166467044d3804e134c3f08aaf09a6206408f8c0b102612f4493881a89a7009c099802709a612f450587eb1442) (ReplayFast.packedGroup 6 0xf5c521887909b2136c4cb8b6107b616dc04343658cc2198c28b859b07aa25241f78665062a10f469284e506ca11de42a887886cb12ec45084b106ca03c437a83390e2216f21f7c5170b3610f4332831506b60fbc3fe84bf0cc6139423b83d7100a145c33283150cc619842ec8b19010d11de28b893687df19842ec866307aa25245a586611a4a0fbc043c6651a4a13cc27c869310561c2c3678087077510f63328cfe874b27443f389d10cca1fd418a8887184a145c5c083b7074a06dc42386a7097e0e8c33283d710f2268406e8b8515310e961da866513a21fd418a83a487df2c0c044870a838f071c0db8b32874b0b941ea8c250b3634941db8cbf036e1c0c42a83eb07f60ff423b8275087229320a1ccd118b631bc0a1424985861b220a1c6db065232dc1248143074a1e8c3df888719aa138412c85a90cc20fbc50d43a58cb60ea421e8933148e34dc47b8c6303d604241a181410682304416d84bf136a0e92668cc5b0db60ca432d83a90492050c4e888870f7e30444d3810d0c1e0e92667c00f000e1dca65bc65b07520004100877a8493050c1244c8d80d2247a581cae70de22c0c66b4c6f82660dc4401837706e20da40a182491012269c3d5424786660cd412382451385300600c82290fb12f7e18d89b688ef1a9438a847697b315142b24b1781fa2c5a5c5cc6d0fb52c5e5ef89b6891f123c2514acd8aa20ff2345c47d0bc21a2a50ec0fd0cc2287419c43f985d60fe252dc3791599014e0268052948f0ea432d8933064d23de3c488f71822300402e8ccf1a3524ce07480e301d61e24667873c887b33c43dd42499266196c1d48249110e10f43d180e90fb63244114823117161e4a21ec85f1a4a166c406837106b22c1461283b7197e06dc04787391a7a1934190832308521a3a124c93313a2080428b865b075224dc5238a5b087a32441148231162e09245c5cc470212044c674834284932b9c12488f2962f0da41b88d3e887b2b9c21e878e94b72b9c4708d430f89291e07480e301d61e2c39e825f045231ba49bc80906e20d6c5828d1692671b6c32d83a90f021e1469b89370ed216a412c8c4b126510f61b8824986b633fa0a1c20118b6291c58b81430f7e1e8c66a80e903d6138443c884707ca163c5ec813f008a296a0a1cc5b148e080436d8b170ab624f466a83f30286160c49e8ae7187a334465b879b04922fa20a1c143097e16b45c5843c962f27443df880d06e22c5a5d8c22f19cd2c5e1008cd519a6337a523cbb10b2235041008d2515ce291c3d1880d01d20dc429f83270cc2198c10e85f309ca2c5c64684f310f1291e1ad878f0f8a03a40f58c91046208a410e88f31542042452387fc991b12ec6464d4186be1f9a5d8cbb10402145c6a04d4386e233fa6a0cae719fe0da41b8878f0f8a324411882291a7f311c4794bb18b22349457389d1197e14fc214880d06e20324330868f0be62c6c10f848b162d24de49b89d10eee080428b8bb119fd34f633085f90b7e0d3a69dc5db0aa534be43c81110f0912d625c84b49a5312e41f84d2793ea04b402a804f1539349630a81669a3f06543314d1d87b6175c60a4d178cca345a68dc1090e79345e364866299b70f545b946c9876e0ed405386c8810b1224042443d80d210f24d6c453135929362cc8a4c8d432844350446988b211a256dca3d15b519fe1af867e91ef12fc47b470988a61c224dac1ab19b5161e2c389b4844b00441124c7f8cee31fa657c675195d2f960f98be484c70b541314bad8a860f542a9861d08012e1e2d0827c96ff1884311843908e52ab601f8119013910fe17883f9838e0ef20b3cd170db6222c42f816707f2218455687f5087e036c5bf80fd136e225c5c284f90cc217c43534b7f90be0fe421f80db10c2080428b8b8701f204845d686a713861aac5c28723066608345bf8651091613ea5c3ca59087e036c1368339066a08d418e8b851a3a1b64174824a95ab2e1419a443f90c2080428b843f03762e1a556c1671a2e222c36d83f9023e2b544438259068603c468d8d1d09362ab460f4d1d877606ec43082010cc621e4443851711fe211c330859f0be220d4616812714b5346e17187db04560a2c193804519692b5668b888b15aa203268cc1c301b204a236dc1671a2e222c3c286db0fce33ee3d180e9183f0c9c11587da89c312fc27047e786b2203236dcc1f0fea1e141fc885f076e330c3ed822b19221e8c0db8ceb0d761b6c52c826d101a24fc4f5831b146e1f9c1254c4981d6038c3c94c1f8f0a0fe41008cd50cc217942f6888704b2080a430c1cd10c11bbe07889f48cff0d6c4708a210f1d13860348cfa887f198433185f11859059e68b888b02ce1efc42f83f90b420bb41dd81cd0376080428b86610cc617c46168c1f1646087c5e941679a2e1efc445865b075219fc1fc85a105da0eec1da878510be080428b86610cc62bb42f881670f46312407486ee82cf13940d9885f0a2e05840b38c2513421a6443c8727097613ec29b853b099210fc2704d1793b6344a67fccff0cc534561a98bd29a27195c1ad880a964706ec5914b6f8aae16ec5b74cad802a00346564d0f85961c2a364c1910d912aae0dd8aaa95ef0d4c57b4c318f4603946184d0d899a1c2a684c05504f926b60278055135933fe5c083b7032234325ecc0f102222f6443c4cfd8b5a))) (q (q (ReplayFast.packedGroup 6 0x2ab42888ba111e60ef42e285c900ea0b8c15987c482eb1ffc0ac836900d628f4194811f12be0e3c04f81cd0df61aec0b3880b05e2195c3a68175100a05dc0c286730bca050a0c2c4e50a4e148428489450116027407887ab04aa0d1a0bbc66f09ca14244a2809d01e22e6a0bac49b0a0a19cc2f28623014a2efa0b3c6750cde19b42848ca882b323040ac836907521f7c40381d10a3e2f8c272865706be1d340b6816702e31a0c337416d88c6047c2618805091203f44cb889d025a0f4c1fb83e3008a103c3fe41678f1e2384272837506d201ac24d866f0ce618a431985e50c0a18243008809119201fc29f88010ace1324198824509fe26345e9871e82b323040b383690fbe201453284e502da297c0ac416d94ca1394457416786d224b428286750ce6179446081599016195c0abc3ab0e9a050e2ea862082670c0412440f381a203b44d08740818f083419b406b81e601ac09983b70376070c1da80a715ce080428b880d0cc2198c16180c715562c8c06980db0d1e1b041908a8106a104ce1b8880d01e701ac32b40c7985a198a035cd4112620804692811f02ce23840638763101a0dc4035814901e60874636822b02b6055c3df8c6b148a166c63b8133011605bc45682b5052e0a8c1ab8b610c9a11f4551844e8267056c05e84db18ce00543268321149616dc2ab869707b61cbc2ee40f380d605b403588e102ce03cc4b680c706120ea4100880d06e2198c0998a5516c2056426c814909ca1d8c0bb80d102e60ae4157829705420d5c04e831b013e23143fa81430c6e15b2079c06b018e047c3df80f3011605b60b6832681e701ac0ba832680d7031c40683710ec62384100806b045603cc0d988ad064e0344618824f155d03ce470816700d608ac4b68309018e20341b886630cc2080428b811f026629545b084d90302060c068807915fa0de43fa89eb059603ca099cc31064d01ae063880d06e219842f2876310be23840b38201023e1efc2cd8c7700d608a4099808b036622b41dd82a105d629bc15487f48267136426d8c6b164e005a035c0c70f7e166c63b880d06e2198c27286610bca1d8c42f88e102ce080408f8c31064e08746368231069602f40b881b303de077c1dd806b148a0bac53787f50362211c23f8267030a1364296813284cf0ab403f83e106f506c61ea805507fa04b424f8ac118e505c605e880d10be153426c84db002a16dc06780f1127e1fd408b887909122dec2798b1c826731ac32240c791c2059c100835b0e9a031c099822b061205c40088a550ff6099c0b781b084cf08ac4b6830914aa005c0ac817701a205cc15c82af0b9a0a8463e89ef0ffa1214124c067017505de008822b030e01e404e82a1049e086a0b8c8e102ce04cc115896d0612031c1ad89d300fa01e4479800f02b6055c04e88010bbe2d72099c0c706b623840b38201023e1eac0b88011045204cc04581df02de0aaa0b8c35b0e9a1eac63b80c70bb22b9c47081670402092410e823111e6003c05e80cd02b6055c52283d707a605dc0b8816f115a1a2c40085df18f105de100816706b62b9c2ec874d18ee0f5c1ea87fd08fe031c470811f01161fec0bb86530b6e177c2a482b5074a0a8c2e486630cc227bc295864509ca0d2c04f80bb0a5228d420384af100909261ad8b49064d04ce1ad874d18ee031c2ec8ae711c2059c10087fb02ee2da432985df07ae152415c8551074a0b8c3318661166a0d2c12440c786b61d3457388e102ce080406380110452099c1848a550ff60c9c099817903632564456413391c208a40b38309064e0344008835b0cb60ea408f818300f20de409987df0742198c33084e50bca0fcc07881b1013a0a8412782e087e726fc19a437980160944145828d0b5a01b2133c2290022047c3d586c704ce022c0ef8179055722b452289588553096c10d426798ee17643fd8b690ca60a9452a83d70aa22642063c35b11c22d2431d835b169217643a68ae711c2059c100865b0752047c3d58c7706f223cc00780bd07ae0f4c1ea87fd08fe0c9c10e82ab036607bc0ef88ad00d6291406386630cc213942f286530b9a190c322837b0b4e14b41d08267030a0aa4170437b88fe190c32285a70a5e103c35b83f2818f31dc57383ab074a09dc13f8543009e031a155c21d0402059c1ad8ae70bb21eac3a68c77017a0f5c1ea87fd08fe0f4c470811f011605fc15680790556194c0358549074a198c33084e50bca14ac32285a70a52202420783e307e62a6c35b87de86f3001c03e884d02fe1fec45685df0c061d62063c37b06f21a9c559837717a6296c34781290a7e123406343ef8ca2152432940f381e630b21d2c5d90b3631dc1eb83ab074a09fc13b8491009e1944559820b0d1d0f5e5a589790aae2f742a943a596860ddc1bd8379075a04a44d08c7286cb001c03e82311a21092657382010a2e2d0c57e8af88287080428b837106b6198c4438afd187a30b2043c08704921ed40a187990d221dea124c087196e050c4258c6f0a2e21bc2218cfe838f16b46464143810e2744437408798de050c0438c5b196e071c1248cfb0f7d0926124835b0cfe1eaa124c5170cca198c33082490769071e69289d10fce19941da81c7076d021e65b808718b50c565c28650810f0e9461c866107de0d944238665062a198c25f87a303d6221c36d851709ca) (ReplayFast.packedGroup 6 0x3054094812f003e03e446b416782c219d44b685fd0cd620043fd860911bd050e0bb835b14fe1d3433786730cea179440581670762050a0b3c22b02ee0d6c03a83bb05c606140b3800f0361061603e8bc505b20aba0b3c22b02ee0d6c03a83bb05c60ab4123880b030a02540b3424781b6034c136817706b61d343ff807510c20ba42ea82f5136e0ccc19a8247100a08d409189c3101223fc5d687fc85eb0c7436b8a4a855b04a409780f101fa01144028505055a0bd425b85710ce50ee603a8aff01590d1e02184b70eb50c061ea86e085eb14141bd42f189b6136421942b396520f742398333170a1c5a156c505096e19cc2b7837a84cf0ce456a82bf0dd2194c30e82f4849f147c24c8653025e007c30e805882ef05dc0358657111d070e2638ca682ef0c0415981770cae01d408f888b055a306c0e187bf049e2654618424f9116306c60f87be82ef099c695840709120c0403a865702ee221c12786750c0a19ac2818763075612141a3812107720ebc322424f8cea181433584e5175e261c1f189d9108d05de203841d01b6036418086750912160c29f83f707360acc127865700ea047c3b1880d0f460eac04f8177068e04841758bfd076505de3b188ad0cea17f4178817719810bae24482ea883b2684203c2b30cae21e2180c2b30cae21e442f83010fe90fde337866d09ca17941fb43fd87d227d21fbc4a31576159a159c0750566195c3b183f71116306c3df8c3f147e024c1db83b50366070c0e882e30f4622043ed807904560abc15c85c700f6178a1fbc65705660e3c1338880871f1d8c33a850519662fbc1d585fd110e179430484850a7e160c2b283e3096e03c468c87a303de05dc66085388567195c3fa885f071e0acc40643f3896a211a1d7cc6b0fb50eae4fd8166874b1614423437b86f612da1d0c4b718be0fc21c7c1c305590dee69484b08097012c0974379938e159c2df821280970144025824686e3087c344435580f6022c24284d914262d8203dc42509b601ec539435197be20321a3c4e509450c0607e8075128a26dc19c83b7076a0c7415f81bb039a074422e8b2285e32d64262853682af24b428287630cd60b7c300839f115a069c0ab8c4316c10ace18d8075066a0ccc5ca83b7076a048415f8b230d820d445d58494855b01d41db426780ea231a0abc4db16b501d6035815700ea223a100c045162105c60948a8d18e50466238851e80eb05c403a81570402122442f83ad07560da408c87f5101a0d241b68b1b0ca214fc44389a70f7e27b42cd8d27083a013c07d417182ae01d40b882118fce1e8a0b8c15710f21d8c03a83ad07560da41d4817104ce08442f2880d11c20db41b782ad0d0618a431986090c02232403c8a3e855b145c65882ad0b2a1efc20e86230c4210e44d6421182ae01d443c83ad06d219cc27285050a3622020b8c15710f201d41d68369125a19bc49a88808233055c08c407580ea12241b483a904ce0acc30a820105e2251427282110a2e05c2108c86502ae217c406806b06da1a9c34c8c2d17a61c9c19084fd099a194410883548567126c0ab8369023e222c18083471962251444084c309ca074433989f5025a18bc318860507c6011415943478cde13944a2430184ce0da4178c0f106810bae58d80fa8567105444383e5108d099e0ab81fd8fea04661b5880c80ef1e8c26d888080eb055c43c826706d60dbc1b68369075201d428b81d10232185434180770cd904661b6836f06d601d40e8851702ae1fd443c83690752047c44582b3077a07f408c82f083fb07f426f854c8233055c3df888b06d61fd443c885f06de0db41b482e305d6023c35387db0e5a046405e811718e60d1c11a859b02522f4c19089ab043e150c5b7821282331efc636859b06020d1c078811902522f4c10289ab0f2617341b24301860201f403f879314aa08645b082b10c523322180c2b9055e177c4b442f18ec6143c337866d012a142c3008b6100f60ef417187db18d62322159c85f04da0d0461f8aad013e22cc1de42ad934e221c19f8235185d01de3fa876312061efc1a089a70e1e30fc51f81170a221e4c5d885c90b8a0ef43ed82e300ee0aca03ac36902ae21e444085050ce617944968cb10fea217c15681b3038607341d78b230d4a1c5403a87bf0b422da45bf8c7300aa34544b340758f461d8c1a0870f187e046408b8793186228fc03a8c98855b1fd448187bf068203c408b812917622dc2155c6ab0e462b1409784ff0a3a2edc46b801f092e192c5b642a997160c9a133c1571019093e22b81748493063c5a34201832e066c4a240c797a62e140638650836300444794177915a136c462415782ae01ac45441579182055a0bac45502b32ebc427415782b20ca41b4806b07521ffc0ab880703a2195c3a6851f17c613940cd866f0ce61a0c2f28605101214fc2b3823505920d1c4af80f1014a04b20abc15906d228f40ab817505760b34160817706be1d34470878f030a050c40541858cea059c3368c2300f20c3c30088c90bc220020bbca3d02ee202c2ca814282ef047c33a8167125a19bc3368c230126121440284e50c0a18044718baf10121fec40083bd0f1e0f9403d81b30ffa022c09987aa82af05641b4818f032e066c4e889450f1e201449685050cea19cc40585e502ae202c48187ab134e1c3c1a08c3f022e)) (q (ReplayFast.packedGroup 6 0x20543b882bd8b362da41eb85490aa2055c109823705ee09fc15e847515621c5456286a5024e2cba15ec51f037a0c0211bc6e70dd61a9438d81bd1659084e0ab8b69011208dc15e82bf04f60c0423a87190e2e1a3c356821306420d8432b43018a32147c0938ac513422f9a11bc15716d209dc13f8237116a1a3c5628719024e2cb2000c8231032145c40a882500021dc45b4859b18ee176458c85d501fe0f5c2a8815705ea0d2c33082c1102d0bd63508a8f037a146a0abc1cf009e147c055827e81ff17641ea83d6809b169412083e5171a055c4f2856b09de19342a38545113e0cdc16680ff00990a4603485ab052106a626a81a8806700cc22383e08217042c25942eb872a25ea026c9cb11da1a9c2328689009a0ffa174c395188d0ace19b8333032e0412156c13101962e3a155c5ef047e15aa147c2ef04f90a1e11a8c6516d6159a133c0fd091212945328337136e08e4120823d03362a741f4804f17aa1c02127c31b172a1f3a125c5931a11091e2f286050b0e207a112c2410dfe161c19b82cd17c1084617782e711d9083614387988417120c323420989da129a103c5e717b1073606c8af083771d4411487c6836312244a284a101fe2e7a080c4a30942040454e418f94d2296411a89828187030c328418b807e34e20c2c9110fad05de47087c682e30d3c0c583b5057a22ca0b6c215067d059e0fa8cc70001055e1f2858f0ad1050e0c78ca280d7116464085fa803f01ac00f8177101e0d6c447407b81da039439b4075919201e404e401f82ee007c108804b86be24ba00fc04b101a217c0bb801f065223840b0807500f622040e881430f7e29c42cd83bb15fe27b4172815701a605b409682eb02cd05b6069827504e60154506816d0a36147c24984eb086e25e423a85550e321c24347829b0642084a0b6c6a50d4e1ca434483211356150c5bc842a82af074403a83bb05ca27b457f812905d60744094807507760b945308a8502e1050e115832701a230c44b2891480f7012c4068177003e0ca4470816100ea047c28b807b0f7e050c53885a105da06cc0dd81cd00e2136c26c8b610b6e055c4d08997024e2cd413e855107b60f5459441578b4201d453881cd03760bb428b885f10f214140ab8127166a0d4c13e8bd30e021c5c35382cb047e18845bf83eb1599055e5b4885f092a1264327864b09162c3c0ab8967108e12e425683e307da221c2b4823f04762a4a0abc12506a62bba0a1c763111632c41d5809303de0c3c1aa407b80961d8c0bb801f11c2058408f822b187e0c9c4568c3104a2265410d8c4b147e0e3c152807b00f20c1c2f188c8809705dc00f832911c201d41ad87ff0e9a055c3d5804b15fe201c0e88ba514e227b45b482e5028605b40968a6102ce1a9424489970e2a0c020b6c2e516d201d40e88a7117c609d402a8a0d0dc2124c38c87170e2a0f6c34786a5135613ac2e986f082cf2984639414382ee0d6c03a8ba505ca2da45f18aff0ffe26344d08afd18e5012e0bb835b11c2007c0ab87ab02c2047c02581b301161fec32985d5101619d40a185fd100a13944d081211289055e115832701a22d241288915189603c411280450255012e0bb835b0e9a1ffc00f88e100ea047c1dd82e300961eac5388aff05ca202c33a8143100a12244d080d302ae26ac2a187e30b9a082c452847f195e1914529880882af27b434480fb0e021a9c096894513ea13d4139805509ca0fa45bd866b138e294a0a1c67502c214145f7892d0bfa18241ce87fb13de07bc045404b80ea08ac19380d116920944557401f82ee23841d4807500d6050c42f880d0fea0c6c025888103a20eec0ab801f0f7e27b41dc401f901a0c6c19982bf10be2e5435382e3066a03c4440826d045622cc30a8683003e03445e982050412059c3c980cf02920d5a0b3c247030a19b200fc89506360ccc15f8b95011e1b7434a86a7136e2b1415588ed053616fc00f415780ea074a025c177075223840a1804b0f7e20343fa831b10be01d41dc80db009204bc4db83b110f2055c2d08b0f0931012e0bb88e10752050c40687f5063601d44db833510f203c42828167024a055c025816d0a0a211c25c84b082af222c658815682db12dc1ea8c9482cf05dc470814300ea1fd4406831b136e21e4282833501e20ccc136885f02c20eec15f837b096e32cc25a83e3111632ec423886107aa0fec0b3861d041a081c2aa4167972a023c36e86950d4e0c6c19a80f50666092c00f85e70ac219442458a92809716242cf83f3110d007e381833501ea0ccc4db8bd30d1e092c097804b0b12007c1f389890ac9050e0bb807506b61f7c3ff874d02861eac57f8c770bea0ee45d38717063e0c742ec83d707aa1ff40b68a7102ce1b84403416d87720c7c03a8aff174e06ec45b8339024212520b3caff0ffe29c41dd880b05c60b9433a847f1386286437f8808828705dc1ad87df0e9a01d408f826d0456050c40381d117c60eec0e9851f09ca0b8c127816d01b6099c07884b1096e131c1f183ed080610144048971051d050e0bb835b0fbe050c3a68075075206c40dd81cd07621f7c53f8517045609b40b3880b0baa0ab406980db02420bd419a42ad8c4a322460a8b250565091e03e8aa9178906c60bb835b0fbe01d41dd814314fe08ac136874d0ffe0ea40b3880b10c20ba42ea82471912) (ReplayFast.packedGroup 6 0x270c160827c871f0fcc3aa827b18ee20da1bec03d00820fda0e6c3f3066a0cdc0088007001e1ebc6678745039e1d540de82c90d4e07443a783f3008200f40088007001e2da439588fb0e8e08e445b8bd30f2d031e063849b098500964a780250aa5031e0638cab0eb5062e046873c818f024404c809711ea00440c58ccf000e003c3d78011000e003c1f98a6509da1cdc0e689a1003e034c06d8763018e243c1f982ad863a0c6c5c18656818f007c3a783f313420044003800f14ca13b439b876309ce13bc06980db091203f43aa86770ec22d4406389b7063a194c53582ac818f0e3c06d83f30eaa0df406386a6880f0c6c4f743ff81f206f4094418b8022003c00387450f5e00f401f8145031606cc0688043007e2684516851a87ef23ec3a443f398821d2a1dcc01f010d0eae33d8b58871f025c048809913dd0d561ae865485eb02841ff42bd88e20bbc31242ad8ba222d2149c4ed1a06128a124c1e900d212f40a34137998e04dc4844237897a27e20fdc677061a07ea07dc0fb08de207a0fdc3c917e6182432086450ce21394231863d142e14720c8c0f9025209240c88896827703e40da812881f7221c43580fb0b361eec15680d105e903ee07d87f103f60d543cf813b06d20a4c0688327043a283411b83330636202211bc4930526036c1b482371112194c3308b190baa152416585f90ca22e1439842378ebe0e5c5f9823685272da41b4875f1342125424c88750c9e122c1ed83d507ba0cd4199884301e208d415e87bb061e22241cc892508422e8c033866907420a4a187c6530cc22c642ea8d0e857b0da4327833310ae08e420342ad8ca6153c24c41fb910e07ec1aa879e83f7221c0fd878103d20fdc1e641fb910e10f409d83c1110e1d7c0fd8889046f31fc1d541fb857a145c32d867d0c2a221c09d878106d2324410e838f0b36194c2ed85d30cc619842748404827708dc20e87d7088603ec11b863b055a1d7c0fd8bf30f3e21ac467887d02761e0406c81b3157a04bc62a851b008a210c2728c5f122d07ee1e2813b0886025404d830f064e1f5c1dc81fb0cf60eac44343b982c205e44ac86e4861f0fcc11b413b846e110c07d875f198e0bfc3eb81f303d208ac31d80eb0276242c13588fa846f110c11b878103d20af61dc879e846f1eec4358443075203ec3f888570b3631dc11b879f03e2221c43e8b1910122da407f86530bb2175418782bd02ae29ba11bc86b0f7603ec3f8859b18ee110c0d983a910ae036409781c1025225fc02280fd106e210c43a8447131609dc1e983db05c60f1411b887d097219ec29885b0846f2a9c28f864b174e1554160861d046e0bda223c0d90b3603ec3f88c770366215c10f89a31011110e1e183f7110d10f643e867b0755107618287d687ef0eac18687d68757276c442437b8372146a175c3dd0d1d03ee40480fb110d070e1e683c70726108207dc0fb038621d4193886b042703444d041a58cc6198404f84f309f2267a07dc21d038621d41fb83a910ae1d7c32b835d0fae1e7c1bd822b01ca06943dd886b10fa166c2ec84890762044c3298ce109262c6c3c088b1194a2c642ea83dd0a92055c10980fa8387070c52483ab07ee070c1a0833f083a096c55682eb0f3e07b456d87d685d7070c175841d001629240b0843381de0c9a20ec88706aa1b9419344198cee19b20e1c4190f76070c17ac63b0fad070e1fb839511120da41dc83a30ebe0fdc1c984190f76108417a89ff05d61e7c3728c5d04a20a341458067038619ec2d7441985ea221c40482eb0f0221ac42b859b18ee02342ec832701a21b94562820516d2101e58c88b485eb221c1fb8395111220243af89ff013e0da4175878110d6215c10e832507e61eec2cd8c770cc202342ec834b0f3e194c5b48b190baa03fc17a87d7034a21f2202c34b0e150bae1fb82eb111225ec1b48111080a12f45dd440587ee1d7c4bd89ff03e604440a280651995100e0718a0887ef207c1fb8781003e21aa1fbc3b90f3e03a467783b107560c9a1f9c22b0fad0f86071832687730d5444343b180260424552834087570dec3eb438f99de1eea1bdc23104521cfa1b2c3810636166c4f58239127e2e541ab866101ea16fc14e8a750dc61b7c20c808f0e620bbc2fc42fb84722c2414e41a583e21d7c0d28ab9030d06960f8875f034a0e4c4ff839100f205fc64c80cd002618ec1328342834b13640f8875f14760bec1b28ab903490d9651d833d060a099410a832686ab023440440f78946128407b8b9e81f703ec5e484a2800300041a7c653104500063e388231032205400085a5186e1dc463b8b6901fd000641185d51046174c1a785db00010d3e2cd881907ba0c0611082479466262a01dc0db1315000641088130002196c2e688190a2e0c0408f86c30b3600ec1aa87e1048e169c1a7881e86ab1d3c4fd8365192205b43a8434f8b0e09041a7821f0aa22e64249434f848225841a5827b0bf6028c2288732848f206441188130b36145c2e6803b0d86047c00081610e9e20541a78751017a0f5c2a883650fc2091c1aa827712c208d411c881f0aee22d41f183ed13ca206a1b2c9fb188d0d561718815048e190c23185190a3e064405388b703aa09ec22886cc869f08a4648430f8a96154406483d6807703a402f823106ca076c01d43018002196c40c882302c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee4429812f0252013c0788a6f0fde098448242878bb2166c0698ae317a60f5c39884910cae194c58c85490bf219441a4866081ff27b44bf80d301fd05ee00f881d0cee117203ac869100e1f543bf801f103a0c342fe87b910a601d4441867707920da41ca852f0fde027c18d883118ee02b203ac881100e05bc3bf85fd0f72214c03a87ef0702194c33189eb12d6176c18784cd06c905be2fe87b90b1e220c434877f003e201c56e87ef103a0c1c3ce80750aa60e442c887d5061a14fc0bd816f0bbe0a8c301828705c105be3ea879d0aa60e440f681dd0c1a01f403f817902de32e41938229120e135c3d785130956251a306c60d0fa905ee2a983910faa05ec4f9860d990a25a419f407590d21dfc00f88810faa0c1c40e830d0f3a17f43dc808b13e6194c2e683c307220e4c03a458f90d21dfc3ea8307003e2074186879d0cee15c2269c4950c962b1424c8b1907aa1444378845184761c042d14307860e22020ffc30d0cee1142098c81d0faa07fc48681f30ae614dc1e28c470cfa273c19f813104b6134a0ffc5fd103a1f544188c170b1e34b4193822904621ebc4348291188e042420e83c1027e05040228065108213041ea8c9503fd0c1e046880685f30c1c17c809c8bff15cc12a8975121100462c580108bfb220440385fd0bfd18161c78bb48bfb201c439877f0faa17f440e8161060a08ac31d80d115a621a4102860507860da43068297043223ec022812f02562b140c680f1122a1fbc18d80f506ae1a341ee84988c1b1f542fe881d060a08ac31d816115a618141e182af043601e411a82510a5e1fbc4f588828c0b154c0bc89588bfb17f43bf87d514421812303c5ad1855181669088068bff02343ce45fd803e21a22b7c22704a60d1c5fc44eb84a613aa219c25f16ed002e0058013086511462b783c503e614ba21ec8ab087a0c0c22845f597ca14dc1a045d19282348c09f45bd84b227a429b84b08b67010c33645b18b1e07860f083028b5f2b7440343b58776116c1da45ab871e042a2d4c3591681169e021866a86df0dbc0db83b68b2715fc2c184068b1f11ac1e283910ae5162e25880630a6d15562aa854c8b1308d45678332868b0efc1a2842089eb17b42c483e5178213d207dc25901f515f607e893e816f0f1c167819f016e02720e1c3e3071e2ef443b4007800e070a09bc007026d07ee00381fa82cf001c0b34075800e01d2099c007026515ee0038cfc8af3001c61444a5800e12922bbc007147d15ce0038cc68843001c2104571800e31122b7c00718fd15b60038b4c8ad7001c62b4561800e31622adc00718b915560038bb888a3001c2284553800e2fca17ec00705f91076003841c8a9f001c55c446b800e11aa2a6c007157d14e600388b0885b001c216442f800e10ba211c007084514de00389fe85a3001c1684531800e27ea297c007124914b600389208a57001c52242d3800e0b4a181c0070605149e00388d2813b001c04e451d87ce2cc2288cc77158a2da445a450f8baa21b210bc7e1042e1e32285c4f115da146a27ec01f0e8913d62f6858b01e2328452c411b823612ca1d8c609072e19c2148c55b07610a1e2ad828681f70a4407d44eb993e03ea0c2c55b03090e862ad83a089c3254c07d44c592ae03ea261ca1d01f512d667c80fa8963269c07d41038ab6040a257ca1f01f5129e61080fa894b302407d449f91d603ea23eca2501f511e645f80fa8407080c07d4473927203ea237c57b01f5117630680fa88a3254407d444f938a03ea223ca6d01f5110e5fa80fa887b2fb407d441d92aa03ea204cb5301f5101e51880fa87ef2d9c07d43f3905e03ea1f8c60f01f50fb62ad88da8757246407d425d84ba03ea130c26101f5095e12b80fa84a7094c07d425f84be03ea1c7c3ed01f50df630380fa84b3096407d43478b5203ea178c5ab01f50ab62ad85b284d7169c07d42698ab609aa132c55b04d107462ad826481e7156c28840c78afa03ea04cc57701f5025e2bc80fa812315cc07d40838ab62242021c60501f501062ad8612807f156c2d7403d8ab60fc2008c8a701f5003e1b48b56800f024404c809711ea00f43ad80c7007e0fcc0088007001e23cc47784e513e100fe3ad80430022001c01f800f0e6e141425b403d8ec600f4008800f000e1d4404c809701220d1a01ec4891146031c02083f30022001c007837d0e7a07446678a6509ca07c43a983ab0ec203f41d4849b0eaa03cc0c3803d081219e43b187650cae194c279893f14d617445af403d8022001c007873d03a2265c1e98753018e07c40488043007a104423c8083122e022c3a34041818e0ea41be8011000e003c39e81d1199e0bc45b489970ec6268406d804113b61d82020c3d300820f543a982ad0b5a1d1a156c3f3055a099a020c3f3008601041fb875317b60e3c3af43f7808600f423f8410871f17fc2bb437d956e1d0c06381f7007a00fc109813e818f0044003800f018e23cc0468762818f00440078007018e1cf40e88011000e003c3a88097012202643b18347918227ba0e8c1e9007a00fc074813e814709dc051827a818f0fcc04c80970122101c06341cd86961982063c011000e003c3d781cd018e00fc28d84e5068d07360088ccf039a04941f980f5000e003c3d781d10e9e06f40e787550e8a0df43a3859b071e31dc10f88b7015a) (q (ReplayFast.packedGroup 6 0x1411083d904fe02ac200447b8c82101c2f2866110e1020634385cd0afe1654436847b0102323a0b8c30d079216bc0b8417985720ac405882d681030c34115863b057205a401780b102f20202345c0e912f91a1e329886e85af068416b468398a20ad223dc599191e20f4184847a8d030e3c501467d897214ca33dc52b0c8919e60f281f9013919d624280748a4b02340fd8798876307c41e44171861a13840f2809d0c120ec42818525142619142f087c8826304c41db80a702e10b5e16b809c86f316b41bc46698a0a19ba332c37d0c85105608881f7028a019429b897a86df07c4235402d88fe09ac25c838f06de10342948415140200b21b7c4e103f207941b745dd8872177232ac08d101d16be0fc83170791056605085ae81ff056407f44d382b2134a026c159009918fe0ac8ad684230564108422582b20892127c159049d18f60ac8ab082e305640b8400382b2000a1ebc15907ad18c60ac88b480a70564029462f82b231ca311c15912f118760ac8a98871705641c5461382b228a2307c15919d502160ac80848c1b05645f042f382b20bca301c159186517f60ac88b6871b05641c645e382b21aba2e8c15916e916c60ac8a5c8b5f056457540ad82b202b22d2c159169d052e0ac814a8aef0564476441f82b2107a2b6c1590d0d14460ac86928a1b056437844d782b21c4a22cc1590d31115e0ac86aa88ab0564353408f82b2023a229c1590d4911160ac870c886f056434a442582b229ba207c15915250f3e0ac89c2876b056446b436593d624fc586823914c5085610a81d0861f07e429b42b7846a0cfa131c09b106507662d8846a83231934197856883131204207417d89120ed20b9c15901fa0644112812a82bf05642cd8b190bb21442079c56d07860e4c29b8079055e0a942f184250892057a044c0e501da03a404180f30ea208a40b987ad1046000406887710b3631dc0b087f902fa1f841028183031202240ec823504be14fc5fe824b173212520ecc2050ee20584068834301e204a40ec86cd16d21a3a0c4c15901a21dc42cd81610ff205f43f081830312086c1a1829701e204a457589bf144506260ac87710b3631dc3fc82050432097c12d853f01921a243538189013a01e44e682b68307013c095812f01e2029c4dd834282fb05642cd8205063631dc5ca896b158a2a2457580a7009e04ac13e80f5046a0cc434689bd0435057e0af818282e703cc074808304c60c3c2e680e501da1d4411488230baa23e44108a55167a0ae4158817300f205f415084d70a1a0272187c26301e603a407280ed0ea21fe4068881b132a1f84151c31b09122352131c34f01e7007c0748785003e03a45a240838ed6007c3e3405b80b60e54131405b997a195c02d839514ae1e341ae87de80b7016c13181590912273c61f833f04a203c411a8083128a125424984e509ce03440118327045e0a0433983c30bca03cc0d985670b6e10bc28f8547017a10dc45a420789fe0564390871f0e061bc41f3820680b7016c3fa826394ae1e3404687de80b705641318583067e08d41288c3f0546276c43b853f163215dc524856900322a7c02d803f07ea0f9c3808b71158a194c24c843b0de10a8e0ac82630b060cfc11a8251187e21e44458577149230bc29f8c710f26179c2b48b7100b62b1401f83f507ce1c0468e86f084c70c4c60b4175890207e403a415985460d94425845508a60564187883882b316bc0ac826302ea20e20acc45508a60f4c50881590afe09ac507415988b2212c22283cf005a16943238159097e1ddc00f8815061a1f320acc84b08ae115420a838f02b1111622c84450c7e169602185a48b5f284423f4175942211fc135884b08ae05d4206c38f0972103222cca1108b20d92131c2631095116628985a486cb216c42f845908a60d92151c5830a7e0a8a2d5c4850a5d0d962ea83648b4b2b9c431437988fe1922131c45508a60c3a04cc26301310dbe04e830306fa191a001c00306f105c61ad817085570d641b741338b1a0aaa049c09302650b862d682e08b1f12f42d543b18cee0ec20b3c09502cd145e28b867c8a7b145c34044c18a2e1302263c517098d137628b84dc8a77145c34144878a2e121a1efc51707bd137e28b84de80eb14ec03a45358a6a01d2299c53300e914a629e807483eb07d403a41f983f201d20efc1df00e9078e0f1807483cb079403a45018a0201d226cc4d900e907de0fb8074897712ec03a44b9897201d225fc4bf00e9121624280748a4b149403a4481890201d223fc47f00e9141e28380748a47148c03a45098a1201d2281c50300e9141628280748a43148403a44db89b601d2289c67500e907ae0f5807483df07bc03a44e18cf601d2255c52900e9117633c807483e307c403a43658b2a187a04bc38f012d0c3e2cc8a4e860f169456842e186262782151c45508b21592143c51f0a3602ac5e4417b88ca147a0b7c38109c104c61ad8b4080eb01d443f89db110101d6440816f02f601d4183879d03d21f5418683a90bfa03a40ff83270262104c1e1888304521fbc1b48a27100e0c6c270833504d603c403785d082f701d42fe87b90faa05ec1d4830d03fe04c444185af0fdd05ee440816f99ea207203ac80702de0c1c434877f003e20743ce8615110217f43dc885300ea06cc2a982bb02f6220c4f682870bfa) (ReplayFast.packedGroup 6 0x11aa117c25905e208ba1c3c4e106f10dde05582f286cf08d45338258868b097c135809681c312fc070433b8fb605de0bb8656865b246c24c41a78a2616ca075c15d12c612ec07580e30e56069c12f432589d2304c643855f0a16184a14ac09f0a6d09be13786208513072c4cd42858f8a0764319865708c20d743c540938a6e0f04241809285030f0c1e285170cf108be1c985370842279a0c4c4831999057625d8d34828b02742ba81f5031205141f186ee81c30cec16d809d0aea0a52031c11f010e2fac679405d845e018c25e805d007a09644b1405d845e017414488bd04aa038c070405d851208bc08884b7035e0c9448a805d0e8a10b419683df0e7a0a04298405d845e044402e815d036603ac09f415d82ba08bc1428288865b057411783b9022212dc1ec85ae80c70a24031822f03660574142c28506cd018e144822f02220514034806312c6095412c832d01390c96144822f022212ec4b1825504b20c94483809d00220cb60d7803d14710c96031829583ea0512144c97b045d069e01e899282bb08bc14280070cae208a070c11101c2033c62981a709aa0572142c111122a001c1428d010c761f1a142c111122a0a141ac835b0fb630c431d42858cfe2032140c0e919ed08be3e98a210f3621e40468804826f038c31d413580ba199a003c007045e0a241428135026d08be1178c0d18e2001a117c00704aa0a042b9822f052a0c940034295921215cc09f4285800e0a0c03185370679004603484bf0289001e00880070d5e17fa117c33b078504de03182948023004409b82550ae608bc0a28063050a0a5629b83c2845f04dc12a8573021a0cec21083c2826f0d1414580630a6e08ba008c13700220a5425d845d09c212fc1c383c306d214dc031828b067604fc068832d134220f443684f510e10cb643b8a5910f50a56196829506221a54260429586ee00441968137078614dc031803f05290dde09b831306ee14dc031828b052a094419d8639027e27dc01785251922062c3c9432d865a0c4c303432d865a0e1e18883bf0a590cb609b83c3072a145a0c5c18b11e508be2ff83c28023096425280110b160a2a008c4a50022096420e809509621494113822f12c60e5421786110405078e0fa81e3013908260fa848100e907262cd85d907de0f5a000c0010f210596276865f124e0e2427683870abe114c38a851902ca072410484a113ca0cc432585e908ea106c23485830ad10726276832d070e0e2454e851d0aba158c24e4165924e0e0440681c9124e0e1c1c484ed02ca197a0e4cb7d124e0e1c27681c917d21a9a0e4c1c910dd0dde18983c28393249c1c3838906ee13b4329851b0abe14642dc861308ca03f4247857682cb13b428d86570392194c28c81650b72119439d85768d5f0bfc2b946ab9632194c2af85d50bb61a82353c55f0912124c51781008bd317a453e85188bf316e42fc455f8a3202a428d415188a60542196c64f065a128a24ec49d066d1476276864b0a3a128224ec49d0ca114762af8b7c853b0c4c14e84e107890a76270829c82b304a40ac812a866703f407c8437079e1c0c28e429f970a2b5419980f504721a22107cb190ca6176c20f84450c621b8c353820f04720a7c162833281bb03745b246a78d1e188c10f831d14551a9658585fc8d33088454345eb8b2e31dc3528277043e325c3478699051e10dc2f5848b158a048c2498b21067117ae2e886250bd61882352c6990b2e0b9c13a8ac70d4a2b1456483ff04211a960918127066e0ce428d819b0c191a662cb828f18ee2c2c34c827d043e0b9c1e78bd508a90a3e027828e8d332c2c13f827b05ce0bbc11c83cf17a217f22fac56d117516be2d785f50f0e1a4e00f88708b5f16bc2fa88250d26156c4478999064e01ec4ca870f04a21a541df828b015e267432946938d26223a34ac537140e15822d7c871111e17d43c385af07aa212400f86550f4a194c41285cd0baa1f7447c888d04560ac431d85ad17f201ec13482528b5f126406885ae82d313840b443e587ca14fc1ea8be913ea313c2b2858512860fec0cc82cb1292185c03546938caa1e920b3c2370222059a2fac5f510921a4c447416782ce241a349c6530baa22340e387dc8d23124c24c80d10c162832346c59919b517d643883d50fba21c431d80d1093116be31d87dc8a4b038c08485f481c304240708cf702260272023c2ef008e09fa23dc52f0ce10fce0f7809c87b313944748504800b00143e84307873214bc21081f907990a7629b81f9000d05c61e283c703ca1082002c86f100600140b88555011a1e620b8c081103103161158259068e0c2414640819182200a029c30912e500163f586870a1e200c4148081000a1a1c2e6880313ae1ed40298add10e1020618680810d0e17340bc816881030014401831b0d0e1734115850f0f6a230456e881910e227f4029c52502e10016401800506d20e0443886870b66143a002c6870baa200c32b835d0f320c6c34388c110320ccc2e6886d061a11ec2ed85d3068e1ed44b58239000a0d5c14b829d056a1b8c36f807f083e1cc426485f90f9219841f98870800b200c18d868711822064040833310da1734186847b068e1ed411c896b04d620f42e983350326031402980050e7217e43308871008607fc322877b08c626dc183840107d60f6442c4005811e))) (q (q (ReplayFast.packedGroup 6 0x2c5404387c7006a1e9c2cd8b6500b613840fb80670f96246c4e4848d07ad019e222870307ea11fc25f807509ca335c4d083e71535016e01587c30b362d9456284950a1612341b2820e806b0164018802b0f862b1458a80870f8e111401a86bb0fb21dac2e688f9065a0e1c1708165092a08d424682b280b31f743ec803100561f0c5628b15093212544d0844507aa0f74327848d0fa61aec3e5868f056600ac3e18235047209143d3804308dd00d6327831d063e0bac24b40318ba62b1408f8083003e173401a87a70baa1f6447c8031070e0cb2018cb150baa00d401587c30062107c37b850d003e126424a865707ba123402c8631038a073c1b08603048627aa01ac5d500561f0c0188b15088a1c0c28687d900b600d44c380fd02e60ff202dc59b16ca057c546831d0b4a02b201ac11f010613843e9859b0932134c016891a806300ac3e18031162a00d408f80830fba1f6433b841f0e721f145ca896b054617ec2bb87d30b0e027c5468505008611ea01ac031162a1f1401587c30b421444362841f0dc6007c18d8b95011a25ac108857716a2013c147815906a603d41988a9080631f7401885d50fb100c63d38b15088a047c04185cd062600c41a384068063047c04187a70626164c33b80310b5a0cb2018c53f00561f0c08f80830f4e0c4c36a87030c8219242f284630ace1594122803107aa2a84200801d044500c64d083e6805700ac3e5859900ce00c401587cb07ee08743e8833b006a1e9c14e87d90fb60f5463d4035806a1f7402d8369067600ac3e586610ed600c41c8867907ee087458f82e3079a13843ed87d90c32194a033c03100561f4407587d31236265a02dc031041100d6018833b08ba00ce1ca833f016e273a018c33b00621f741ca833f139e1f6c05b8677094900c6018803301e20fdc3e8826d18c6045c66e4033867600ac1a0834306d2249c3e98031000e0964263803d096500c601587cb07ee08743e88a970f4d00ae19d80310ed600ac01987dd0fb6194c2ea87d90cee0a14489403380621dac015803508a60d02018c02b06821f4401887d3091200ac01a833b065203c401984b10fb6016c69887dc80671e9c08f803100560fdc19f8033042a026c119811c806703c401887d3005600d41fa83f7043a1f4419d894509da139c3ee89f5016e0fa433b87010fb2166c0a5403180560fdc524816d0e5600c41c7833f0682098455687db13b61f641358188806300ac24d83f507ee087419d83a9006209b42c8833f046a085413b80a3057614fc4a785670ad2186437683e6806300ac5248c6307ed00ae19d8391072600d401880330ed6126c1ca87dd0f8a14dc04f83690fa20ca4330866315ca139401581b303da1e2c06c812916d203c431785f708e500ae19d8391072600d4015803100660e543ee853706d20fdc1e680b9062e3392019c573034900c619d83950fba0da4018402b806a0cec1ca87dd06d200ac018c9270fa500ae19d83c1072a1f7401a853707260e441b483f7034a00ac05c8a590fb2120c01883ef0126019c2d689e90a7e00cc4b7841080630cec3b583bf078214dc1c883f70f4e0854018808b117a0d0c05d8b9301e2011465a813881731dac19d83950fba1f1429b809f06d208743e8822f0f4e19843318ae516d213a42cd8c77069610dc04784550d1e1ce40a585f9135500ae19d839107260f040d2876b072a00d4015822f01721e9a015c33b078200ac1c88393034a0efc1ca87dd0a6e0da401a8a590fb2120c05d80310b5a00cc20b403187ee00c419d87d10fb61dac1c887a7042a022c2c888bd08961cac26e820509922da42ec8c77046f2c64318402b86760e441c981a50ed60e543ee87c5006a14dc04f836907ee08743e8802b00ce1e9c05c82150b2222f439582050cc22b945b48c770d1e0d2c21b41a58aea08da05cc38f023e022c34083df095900d619d84c1067600d429b81a5097205d4272833b072a30d43ee4035834a0cec01a87dd08ba19a201ac1a509720cec01a84e107ee29243ec865b043a0cec19f8c63046a168413b8a4105c609841404035806a1dac3e880b9067506963e9833b04120e441c98679034a1f64270848e834b0cec1ca87dd034a1f6a104c33b093a051627083c708ca0f1205cc3c7078a06cc33c81f1059e1e2c19e80d912c900d61fb821d0fa20cec00384bf082a07dc3d387d30172138422e87db0fb21f742d081a507860b8c131809506320b3c19e8109131e0fdc01a816d0e55025624484bf012a01940a28635028d06961b481a50a6d02e60fb84bf082a0f1c1e68395072614dc05c82090a2a14a21fbc42f07ee0cec3e2853703da1e2c04687da87ef0cec2178393072a1f7424087c50a6e027c1b484a107ee0f3418187d90cc6198457284e9133e1f6a1fbc33b085e0e543ee87c50a6e027c1b487d10a2e1f6c19380d10cae194c1ae85d30bb61e2c3318661093203b454785e512361cac2fb83f689430cec25084c189c21272252c9db0fb1128619d842f07260f34181849d8fb2276c3ed448f86060f32240c7c50fb60c9c072808d0f1510be21784698b860c9a05bc0b70789067e0cf809c88cb079418144538fa203c40888cdc885f1f443ed832701a20cfc217878b01d203b43b5872b0e1e097c3d3859113421764269442f8fb6106e04687c487df160c11743d989c2) (ReplayFast.packedGroup 6 0xa2c1468069007d0306339866b0a5e14ea055c2af0055029624584e90cbe17c4579850b062e2b14249855f0a3610dc360802302c603043478b1b02a502862f68586811f0c6c2c382410b2226bc4b588cd06d20dfc17e808f023e029405580a101ae10343d186530a3e185c01581ff0f41035e4d782fd000202ae4d7808d1046023c2c8896b048227ac18d8337119a0dfc17e811f0156029c06880f106d226bc2c3832712ee08740d98277085a106a055c08d10dd029612089eb014a223a053c9a1158a125451b86bd0d76115c39084ff0abd029618d88cd06d6023c2c8824106d227ac046844a811f164412082fd063623341bf8369066e27ac4b589af0b0e02943c3836b111e023c28f80a70ca616e4035804f01562e22047c2410b2206cc0e78125011e09f437582e305ee0f2430a8516814f0904147861b08da0f7a052c0d70b22090417e831b119a0dfc4b589af0b0e0fdc05080a70f0a27ac4b586530a3e16e430b80a500d5029e2c88241135e25ac18d88cd06fe035c1fb80a10ee20bf41b4833713d6161c2f2827d014e16c435d877b146e2cac035842d8c36147a053c2ef0f0619dc33884e51569028630980a1014e09f21fbc31b119a0da42c385e514a20bf4120831b119a0dfc19b896b135e0fdc28d4419809e2ad45c443f78b0e09042c881cf024a023c13e86eb05ee186c28c43df96760cca06bc9af011a208c2c882fd011a0c6c466836904820cdc4b585870bca0fdc3c281c501ae0f7c20c888a87ef023412089eb111d0f7e0e28241051e266c19942fd85fa09044f5888f135e0c6c17e88cd06d2161c2f2866d08ba208a17ec241135e0bf41ef881908ba00121efc9eb10e10ce6468802a85fb0c6c466837f06d2090419b89eb12d626bc2c385e5011a0bf41ef8a6b00560fdc22783390ee10fde2c385e7048216443c3828f1372122c56286510a8e0fda1efc08d06d20c6c01583df06d61e9444681f108590f7e2f2844f07be2082227c45d0ce21414284853907621d9c07e879a85fb113c22c81f708ba0bf222cc587063626bc466836906fe113c08f8241066e0f7c41085e714d6114c29f865088a7122c51b86bf09ad0f7e2f2851307be19c440d84e5091233b45d7444f811a0c6c4668369048227ac2c8836b089710343d2436b86d624aa21ec64d0a8e2e72217c52b005510b627088d0884707dc0b4c1690055106e13b80a3082f0b040a8440d9922118410e8b0688172b7440644018e021c1c344845900422a321fec24b16762e5a1fbc123024200845c482c1079d0fce22c871c82e311740b84087810e1dc2183c9d7005505c6183817083cb00ac2a681e503f214e41adc537078904c618d836b06b604c21f8c5e100550fbe05b834087bf144c2828670877f09ac22742fd85fa00aa1c9c23100550cd631282c30c3d02fe05f833482cf11fc0b343898cf600aa059c17f0a7202cc5fb4133959616342f6846d08e2119c27684f10bc615145478b9102650dde278838914c2347c576819c86a713c44e58458867b19dc21e402781fa2f4c013407789b201da19dc4d100e90ce612085970d320a3c2ea89ab079e0b9c2f7862086632ea4352432f8b120a32196c3e315350cae211842d09b90bd634d8ad9003101de03b8b60815302a417a416783c601d2032c1110682273c0b380650a6d037e4d089970046037a0bac45d02e90c6627c8662862f321c2af8454862b04e42748c870d55041e083894d0d7a151c11d87050b450c362a6802a85c317f419c82e1066d020e2ce83d518ee020a182c30d00550bae2af8c870d410b865c285a485a7055c31e42cf88fe09ac20642a389ae081434b429d881601b2142c63b00550a061e68263860a00aa124c4e90cbd090e249848d091618c211ec1df07e508ce56286308447139c0d842098bfa0cda0bac4b90a0a19a40ba852e80571f4401587da82db06f41c4816c839312fc0fb8146834b071406b81898b3609042c38a9b192e0f9c380829f0d122e14166821f066e028c199418583ca0b4c1e241778c2a23e42d6864082032f24080417397ae2e1a0b6c0f91a3e13c40ce40bf803e074c53084370d6a1aec51b8493092a008c05f80de82bf11fc3224159837a2cba09ccb190ca6176c26b403186d216ca015c03101a2182c01540838926019e325848d023900ae04187a70b3600c450684930ca6246c1ea80310046020c3d3859b00561f0c50685d50a92019c01a80830f4e00ac3e1823d04721f6409c868f0d2e1ccc38385f907d21944195832f0cc227d43ee84790fa5019e1ea80310046020c3d3859b00561f0c5068177075202e413d80a30392195c5c280670d3a036402b413982ee0ea401587c301061e9c01882410b2202e4010853f0b0e047424880eb0b022584051834b05ee0c54374411d9a760f5a075c5510ca5008600d802104f502e618f8c9a812712440118549006a194406f831d0d09020e0bb89db075209b401880d100561f0c3ec88f908361e2c193821d18c6020c1e687c50aa60c6c1f8853f030a12443284083817a1e2c01880d100561f0c27086770fba05943e98a0b0f9616b4124876b01b6194c2ed85d30f8a27ac0b788ef048a13a4318406780561f0c18d831d1705016e31083770c3d00c632985d50ba600c202cc47f097e01d201ac31f0df900c63ec80310ed600ac3e18059158a)) (q (ReplayFast.packedGroup 6 0x2f3c374400f80f6223c0078027037a073c2cd80990ca6203c4388ac51696049c571855104f62f4c13f82bf08a902662cd880f10e231dc5b485d9163204e434b8b131371003e013888f0b5e1f04349882509c2166c0d9887118ee020c424800f0f4a0f6455b87f710f60624016400f8b5e1f04270836f001e1fda03dc5af0f81009e447809900f6009c28f84390ca5026658c888e80f7185401385af0f8201ec43889ed111e147c5b4863100ff166c041821f05a501ee013807f0fee146c27384cb10f621c400f8ac5154e209406887a5060a0c9c149807b02160e4c1e08a490e6d01fe44784c9004e16bc3e086530a36173427384cb0b3601fc07f887080ff21ec19485af0f8221240ca826b071e111c4388c27003e2a9c41287a5060a01fc04c41958b360624120869882d706540b540278b5e1f0443882b90f4a27b4167880e801f007c41284e103e2003c4248027119621ec26d84d9088e309a167c5af0f8221c400f882509c207c41b787f7001e0c6c19c8369053e26dc056870110f60fac027802d14f62122007c01f104a0ce4007880e857316bc3e0888f01b226844bf849910f621241e982cf0b220f6c2694245848a08ec3d442b58f0a0ac600f886e82a70f2c270807b911e0f0c1c88537101e02343d2865300f217340b18153084e10c40ba84dd00f6061a00bc06d0f79003600b800c855f166c1ea83d6854f0c6c530843481ab123406a84948127023432989a10126265a152c75707a2023c13584ae85431f843f5801f0ed904de56385590aae175c2a1824280770f7401d4015838a2392006c015001a13f43b9409982a60a6404c4089811a02243c8402b826e00aa09ac1350055014e029802a85331a0c01542938aaa00aa062c0c5005505e60bc802a846f104c015423185f200aa0ffc1ff005507ee0fd802a838f071c015422d845a00aa115ca55005508a6153802a841f20b401541d18a7200aa0e1c9170055064648f802a830723ec015417f854200aa0bac2a5005501f603e802a82c723240154153856a00aa03fc07f00550496158802a822b0ae401541138bbe00aa085c229005503e6184802a81b70c2c015400990da002406d40eb919a1bfc0788a790321036e44580db1a26208206dc7830166222c06d87f303ee00ac209854d101602343d080e91922153c600868b021212ac69940db8f06176403687bd0b36194c015841301b60c0403687bd07ae03e405e80d118020c9a06dc5d300da1ef41ee8549006a036c28886310d7a0c7411c865109120aca06dc48b02c61942059c88b016620843c1806d0f7a166c34883d5108a0f742ec8b190056104c06d89a1158a125443b8445091a1a3c0758c9c81b71e0c03687bd0b36194c01584130d220f5442280d1064e3004075887701b6195a075c06d0f7a01942c784bd02160cb43f940db892215243c18651017a036c3f980930636049422d889281b70ba4149888c8167344c445401980da324a004c88b00121e84046880a801301b43de886d003e208406d87f3003200ac2cd8c770aaa002444685170bb202cc068869b158a08145b48236816720840f8802b0aaa01b43de859b064e153c10e822902fe061c17a84ab0a42033435b8343068221dc11a83690632028c13b866105860542004c395139e2ddc219826105ea1a6c2a98009123a033405983c2803301b43de886d0b22036c3f9801f104200ac29f8c7701d6253c2e985db022a08a41188019017a046c2458ac50ca2034406c87a10aaa044c29c865710160d3426784e502a60e541c8888d03a213cc45e887682a70cfc1e1821505ba07c433985168237164428686310dd208ec2b380a302350456436801f01b61fcc03687bd0b2203ac4a785db0ba631dc29f8b71158a060c28686e9022a08ec2b3811b84ee0d2c17b411590da2dc45628b690c6103ae03687bd0b2221b463b821d16e203ac07cc067092d036e06d806d0f7a023c40540db81b601b43de80f9111a21b400f882102a61e84194811f02ea211401381c310ee12e4015811b097207c419480e5075612b4473811509ca060429c86630a420da41d840db81f221b406d81751089036e446850b01b61254327820e81b7059443b8b6900da1ef428580db045603c4090851b09ca11ca115cba905c105d603687bd010621b20acc0d313bd03e603687bd10da03e4041884481f3007c410806d0f7a0fd4013887702c605d40ac80f9041f2da403687bd003e166c63b85d90ca60f5c2a881570bfa106c056415996d201b43de83370b3608e463b8ba90bb22c6431881590bf9058e18d880a804f03f413389f5063a0c7c1f480270e02278c024868882a721b406c8ac516d21264046812580da1ef41ee820e81e72c5c1f184c281af24a401540c1845600aa036c80b00da1e84046888a80db035c3c1806d024a2082036c0c1111603cc28b856b174601b416882d702c503ce0f8806d81820ea444680d70f06202c01588f90c7608ac1e1869b01ca03b41b48c1901e60e9c3f98a27035606bc18d89b713d60cbc43b823518be01b447d40c181ae1e0c436801f1042222c060852f0ca61734015822b0531030606080d70f0621b400f882111f20f0a060c88b0366054c410855303e207b417f851b09ca030416c81638ca6173441d802a80f301e4015415381ae1e0c092c01f10d9035e510802a807f) (ReplayFast.packedGroup 6 0xc6c25c89b710350586089838881df0584077400b83be002a0f7c1ef00150b1e26d800a8587136400541db83b6002a0eec1dd001501e603c800a80fb01f400540e781ce002a076c0ed001507b60f6800a83cf079c00541e983d2002a072c0e5001503a6074800a82b7056c00542bf8cb6145a15cc65b0a790ab632d83a68083196c02042a58cb61842007c673001d0a76335800e852719bc007428b8cda003a13fc671001d09f6284800e84eb117400742738732003a12cc397001d09261cd800e848f0e74007423f872a003a11ec609001d0896300800e8087010c00742238cee003a03dc1e300f507fe2858316810b192c04241738b4205ca012c53f004907ee2cf89c082cf12fc0b340ab818202aa0f8c313070d07ae25f841482f30b440bc4081877202020ebc081103106f61638a76834f08f4005419f85ca0db41d9419b8a06003a0cbc34b070619820c9c3ef067d06362ca80dd0bfa05ca0c5c5e70bde29f20c4c19311f90206040886e830f144c00741818a0a003a055c263015505c60c3800a805b1384016415f8302002a0aac4b90a0201d20a9c4e108d60c3c0a24143885e199404e407780ee002a09ac18304c625a4055413386ba1ff2095c2b51045049e280867c82370cfc1a08261033d041611a84e2820712ec283895a80ef058403b400180021eb207fc31b09f61c7c360850d02aa16fc3ae40b7816e1eb2070c08d0f5502de00f87b48167050460e813e815f07ac0054099876a04aa04ac1cf17e204ba049c55b001501fe25f80690129019e12384930442019a007c5af0f82003c424859b015a21c2007ccf3104a223c03f87f70126003c00540938caa223a048c1f10015003e2d787c10652203c18d8091001e0c143c382371922118408582a506d22334438858f012621ea048c9db111901fe447807f111a0c140078787046e07640a981e9078215cc19f8c4704b6062a03fc88f0baa194c44740338f0a0d4443c400b80161e62018c5cd0249002e3d189db00661e441dc87a500621e240198791003e1d9c00587a1068e13ac07c813501820f8439e403380161e840188789068e1e8c18980330f4a2734203403380661e343c7800b0f4200c43c4834702dd00ce01887890f420c4c005834704b216f43ca828d043a282a018c7a1006601fc0a2800b0f4200cc03f87a3060a00c42e680910f4a176c58c84e106d219842f286410c8a09ac24287950a6e0f543c6878f169625ac3854091860a138402181a70b56191203fc033015e1e543d18b190bb2166c1d487a1001602643d286530a160c5403f811f01220c9434883690aa21014330407f8f462c642ec84df0b361d9c0458c7716d206cc34b851f182601fa048c305001609ac65283c30f3615cc1c7837d012102be2cd80ad87aa1a4204cc7a3001607fc19e876701061e52019c0330f45015e1118630809b09042c88b3b04fa23345c286cb0d721a7418f86ff003e0eec4a5818d03ae015c02681048017002c3d14095980a01ee04a809c8097018c4bd80e112c5002e00580338f22012c32b400b801600c632987a280171e8c00585d50f41002e01887670c2a17343d1800b0752160c29f85d30bb60c140198285064e1e2410e8393021631dc550873d0f2a02f408d807b06d205141e181b3182501ee33088dd0bca13840af40338ece1e8c00585830a7e18541d480d1158a107c28886f70d8a00cc10e80c1072600ec3c480ef017a046a019c0d1158a0c140928115052e00bc07780bd019600cc0bc80b1120e05143c6850b0f1e0c6c0aa875c80672b1418283a902d20f0c32b850b092a0da41b081550c9e0d5a018c5cd0f46002c1d4811f0b0614fc2e985db046e0c1401980e30e7a081408581250f1e05fc2b981690d2203241ee8030806708dc0058285064e1e24085873d05221e3456e878e8017002c3b387a500661e8c0ff89db0165002e3d287a300161e341ca8b77139e02dc33b807a801702643c487a30652047c13180c1050a002c06889a10ca61e6c2e68125022a08b4134873d05160a340658103015e0a742594099811e1e3a03dc9db0f4100ce22e807b00661e3203dc07b02e21e2203dc2fd0f1d000e29f842916362b8c4d583210476087c245898b0876000c2fa40498b0617b45348133049208fc634893b05de09cc2e785d714b2050c2bb4031864a18c2013c00f0cee0c1401380310ae20cf4021867707521854024852f0ce213945e187950f1e2c7c5ca896b156a0542024c615013e03fc3ca878f163e2e544b581508063166c33b803100aa012403d852f072e027c04c80ff044202b207fcbc309ca169a056c78f063602b204cc677060a149a03dc6770b650126021867706d219c42728b0b075218540248ab5082d00c619e86770ffa088404687950062010c33b833d0ffa0c6c05689b7013e20fc2978cc508fa07ec1f88cac80930da45c481b30671009e182800f0cee0ea430a858700f60124013407b8bca0904136861507ea015412582ad16160b0c0a886470882027c2434049811e16442c38305001e19dc30a85e504820ea402488cd066e0da40cb82cd079219c41c681b309ca1062024c241192e193418e856900922c2c13e82c3080205441f380fd17510126120864d0ad20c743278c9704ea0ff407e84a30dfe066c11240278b2209041a5827b014609dc02482f70666)))) (q (q (ReplayFast.packedGroup 6 0x2a025c00b00fe02fc06f87bf00961ea206fc0df017707f43fa81910fea02ec0eb40df8012037c1b488c10fbe195c17483ad126a09fa06fc1d7118200243ef859b03a61764174806707aa0a2c14e84e5035e146c28c839f037e11d415d83f281b7226430e831d063e1a1406f40bf801601fc601807f13b61fd40fe81d714e2072c05dc80d01130c6c4b580be80ff341c000400b8016022413a807f05150226005827504b207e406d83cc8033165400c407f830a0f1a034c0910791002e00580bb0111002e005808900fe126c0eb805d02ce1fd4073818700da33ec06080f9108e01a40b987e7011103e624d805d0fea0f543468b4b0b9e175c28687e7087e330c22a81b706ea0eda073c4bb0302039c03680f905f2044c11e8043013a00f408740e7893601743fa8cfb018207bc098884700d220341ac80e68263126c02e87f507aa1a345a585cf0bae14343f3843f19860edc0db8454822707d433a407f8176075c089816700ba1224098807f1146211a03fc1e300fe0172089c16710f205f43fa40f981f212fc23f811306f105f667d80c10fce2154423806902e72034073cb4101ce26a20b3c9d102c3030415a40898112208a098c255056502de59b88128113002c03dc1d700eb0a1404487f88017002c0d087be809704c43d5400b80ea002c0eb801f009627443c2404b83ae01d400580b7030e01ec004816105da059c02587f50b5220320b3c161108e0f545a5868d0b9e175c3f38903183610fc0db83690aee25ec1b987f480f700240b082ed10f205f40b38903087e215442381fd05da05f41b4801f00f60cfc15d82350c1e1a7c0b94167801205843f3407b80c601ea05bc1d700ea002c0d081d1001202dc17c84bb0302179411e804304ca28e40b3803c816f21e442a8847097e11fc05b819b02260e220cdc23d00f5044e08983af033614ca0e8c2ed03a206043f38c8b052507be1b4897b03f907460e882ed10f205f41b481fd00c60d0419f807b01e20b744a284e504fd074623b8846834301d44e8800a82c30d7c4ae407580ea208a05bc09b03a101d6682800b801601d405b8768801701d400580bb83ae007c5a2812a801701d441189dd03ae061c3b880bb02c2022c00581ef013a08f43fc82f90602206c150831b04cd0586041877081771dc40c382c3058e0164006822505f2206c4cb83d5102611fc1c4827d034209fa03ac0bb0f7e02ec05781d705fa061c18784bf08fe14a403a807704fa0582187c0e90c16211c1ea81871542010c4cb82f910f10bf605d8823001203a417e84bf0c1603a42cd80af05da263a17ec0e9108e182c54b41bb908e0f5403b82fd0b6e175c12140bb83ae02ec49e81ba817706ec057830b030e0c3c25f847f0a5201d402c827d085e0e2411e857501760272187c0e90c162a5c461430b93b600220ddc7ad015e03a40eb89db1042061c18584bf08fe06ec29480750fc2016413e82e907110c2e40983d50f5a166c03342278c961234214811c837734cc11b8327021206ea105c2230416089a0e8c27d02cd06a61e3827303a1033606681a90a690b3613182cc8413041c239412382460822181c30311b10c2611181e9078e0f34139830285ff13a416742e98bca0ba2104c04f0c1a082217ac2390c61091e0de824685d708bc25842e3861a07740f681d106b50ace124833e84c3303420182610ae9046e0f3809d0492046a0b0c22502c102e64e686448043164412080b900420acc1f3843d0ad10ace3808707170a1afc15942cf8a160baa113c259044d043e25d827d021d0ad6074832684e30f9c4d842278086088c1454193847e064a0c8c7e9101905561138cd8827b12fc25c82f50f09016602c89cd075d016608985cd01020164270834e80b31734329813d02260204268882302aa07dc02c41558b9a194c2e682fc827b173409e865305f904f62e68687022617340c8813d0ca61e1209ec47f0586173406c813d05a20ad432987bf08fe0fd42bf826b059e253c0aa8c77043e06cc097849504e22e62089c13d030e0b8c08982fe8603092414542ff889227345b042fd908e1a3443742f983020a7217bc40b0fe90bd655b887885c7134414e42b5860a191a0c8c087003e0d3a09ec13d02a60ad40c886290b9a0014040823d0086194c1d784d102ce0e9215ac5cd069d06462e284490b9a0034161819110460d543fc41918cb20ad209ec62d0c52189c2e68615027a064413682e305ba0b6400282a1069e0ad400f81310edd064609e86290b9a064416c800505420d3c2f2801f01021da4174c587008506462f2819106f904f631686270bca173409e82dd06fa0b8c0c8c65304c904f6316862703c604f40c882e381820a320c8c4230c56171431484490b9a064403a84d116c21ecc54141918bca12ec25f80050322010c1f682e30b0e16143f242e38f6e0f943d842658f7e161c3fa413d8846173409e826500860646040834e827b078c31586290c4e11240608191064e03a409e833b14290b6633c816885a702441e6425984e6096404e42d18b5a11fc27088f0801b003454142cf8ca6268443c42cd83d20f32165c2cb12921c2a105c26b0415091e1ab8ae90cc5050e27280f108e5008e00581ef0285006e011801b03f5039e1718c0e80bf017c0738146817701e405d41df848e0a4a0d0c369048e06843f087f900ea) (q (ReplayFast.packedGroup 6 0x16b4005816506520c143be82850182070c0148bf90062007c12b80cb00a100c613480310ca5014e02b8017038e014c02fc5990159014e06082b50266195a020c0570016005c04087ad01822cdc060800b010223e402f80870572204c02987e1018a15ec329809b0b9a05dc09285c90081014e005865300a617642e685d3039e0bfc28681770b4a281202fc0c100c5014e329851f0b9a118c029405790de002c04087bf00ae0176491828480af23e400b8823108e16b414280c117f2070c0148c61046a015c3fa81550a6e11a43c94057801601564f5880c80a315e44ea81a3035e0f0a026c25301ad012e3f08d35103500e617884b9071e181404b8327050600e2023c4e106260b4a01fc4bf01d202bc02f8d351a66051c40d80f1021a04242ba84890ea20df412e84b4804f03446808ac505450096074877a803f1da42b78772803b23bc0a1893e802703c422f8d2e801f0e044b585c111ba1c2a005c00b001e004c01f801d003e276c00482230042001200fc01313b6003c00f80990446002200fc03f00160074009800f004e002200ec00f0026009400e8223003e038201fc00f002600fc023808d0edd011e185822300b9010e1ae876e807f004c4ed80250b36004c007800904460c2404c876f011e010c3ba800500770f5403340258026003c012801c80571dec0b087b4804b088c04e401d93b6005a009c00f0016007400980250fea08fc1a080f10056071409480d910dd00ae437859b004a1fd411f833f046a064c34c834101e22ea4111888b00560c9c154821d149204dc563827710f20f6c1738bc9128900ae2cd82350d3203446188ac912ce0814042825e804b0ca43fa880d004a222c4378b9512d60c6c2cd8c770bd608e401580d302460cc42fe8121023100ae5468ac9158a15dc1e781ad158d00963fa880d10de0c6c2cd801b108e099c0ca8042803731dc4b583d5152e015410f8159189a0f3c1274013801e1e1443780130fea08fc1a08c471a5e084c15440138016003c00e801b0b3600943c2886f01ba088c44582370076004c3c980e3101a0c9c4b5821d141600aa009c86f01aa0ea4009820505521a3c34480d10de61a74562863f009500ee00e808f1019006e012822311161e1443780e9056a07a4154880d043a166c05f87f5011e25ac01583d5152a006c09b402b8b362b1c05e88470b1e21e42448b7b0202028c023823900ad00963c2886f0b36064c02e87f5101a222c18d896b004a037406a885d054e17f421b83370d1e2b8c053402580e607a40d4401d801e002c3df828501a221bc0158785003a007c111888b0032315442381c502522adc5e180f1033221e42728ac9158a013200fc0c104c60c1c1e6825902f202c405a80ab0b8e04d200ec7bf00561e140078285001601fc61882231116006400f801d0fe9007e11f870e803b1efc142886f040a0344060826307fe00741298183051a011417889e3003e211a00ec3ff158a2b2429f889b007e0144012803b0b9e007454585768057003c142886f01a20304131823700561e4c10280b7044626144458019108e02ec24c83dd07b60216042849481770bc461540518176073c1e78050817704a408c83ce816f0a0418381f304b1010e021830504150276182807281330ea40c9821681131ed400387ea80ff01cc188842104b207741e34073878a0f340f6825880db036406a823280bb01741e281e1078d0176139830304b101461ff8098807f0f542c28b4b03f6173c2eb80510aed007e2ca83d508da2d2c0fd83fb00a20fac41a87030c7e0cd2007c073003e003c03f878503ae030401f806d038e2cdc423403f801601fc3c2800f00e6030415a81cb0c2a165429d828911d2147c42384e5101a1fa43fa805d01f6224c277818b03be0d9c118803e80ff01cc00788c113a205843b7407b822a049403c807d04d22142039c82300f6003a035c1c501b22eca031c1c7016d0136103847280971a8c2cd885d01ba03543468b7307b601cc025843705ce0632025c1b9054e0dec1b1816a801f012c00782b11045012e007804b003f007c0eb404b8096002a010c1c50a3e2c6406c898113b6176456281c10c79003e605806b00fe0084005800f0b36075c09580630366022430a880d009a0d6445c80d501ba0fe4155851f134a2c141b48bff08aa0cfc34786b3046a087c4d5832108560a6c2ee404d856a046c1488b8a801f276c00488c10ede06cc28d84e500c6013404e8249047a003a035c00b00fe02ec03f802103ae002c4ed800911821dbc0d9859b0a36139428f84631632230402687df05d2019c4e883d503b61ff404e842f0576194c2e68643001e09ac1b4858703a61bfc530806a809b27440f3402180fe300c010807f03ae002c026812b0b3602fc15a81cb01ba035440688b906b20aac0cf8369077a2f2c22a897b067e1a2443c8235043e26ac190842b16f616ec14340bf843a2e2c201810518190226095800905da20340448b390569022610e8b8b120209da026c8c10ede166c46080630d220f543fe865706be08dc0748327021623cc1488260809734140004021809601fc005853b1806075c005802100161fd40fe880d0fd20222010c6a90b360ba446089d10cae019c1ee83d500420da41d6851b09ca003a010c7fd05d2074c06d8805077e013437f802105ca2984053407f80fe) (ReplayFast.packedGroup 6 0x20400887f9002e176401980090032008c04582c70586194c58c865716d2020c00683d7102615242a88197007201740208a0d0c621a3c32883490cc613dc2798437020e013c226812c807309ac2238443098a206c11a83e3175e028c51a4023802e194c014800b0102001c043859b18ee005c2ec81b30072204c00881a70576006401980090ff217342e980230a7e03241eb8551008218c43478657091619441a4866309ee13cc21b810719050106005859b04762c6c57180a309162c042bb402388fe09ac0114039855e034c4bf4019801600a40438017000e166c2ec80810ff231dc008893f13d6170400c80f5047206f2019c9db002f005c014c011012200a40b480088053276c014402d81d205c403c841c805300b40148423111500b6003859b0f0a002c63b802900220244040880d11160c14270806908d60da410b82f700660a7c2128bdf005a1c0402783eb14f6211a014c007005200440488037801618542cd826d101a03a415a80bf0fea028449f89eb11de17040b780f1046a13942f285b518be02cc063402980520ca400580070b361e1463b8011012201c403b8b69101a16dc57081e50a4212ac01b83f5007201044d58b73049a1a2434b83db051e135c22a838515da13dc560814f033900e60058b690b3631dc2eb803901a22b8c15482430c621adc248887909e62b2c07b40398bae002c570859b160212645628577042215445aa40378022001c2cd8c77108e06ec57189848053002c003859b0f0a31dc0088b690fea203449f89eb07020c6c5ca85c10472091a003c00b0102001c41180750f5900664778019099a2d8a00bc00b0102208a003c0110016020404880070052005c18284e102a6011c1e4821706d2176433085e50172118c23f87b10b320f543d58b4b07f627ac2b182ca805f002c11a8a6904a500a64ed8006803315f45ca893f11de170407a80fe800f00443df80470012001c3c2800b0b2a004404887bf04c60a1406083c301a230c41b4820514b22bd43308253009a17942f88ac5092a203414680c7008a193c2468b0105e20f8c097840f0152211a008c01110de014c00284e110da00bc4ae401180a6004401b859b003200a4004830509c2054c32985cd0bb6037401c876d00aa1dd406a82ae80ab11fc32286490bca161c1354039803200dc2cd800b0052037432985db0ba6036455b8b69158a2614311805d1606335c0da8afa8053276c00cc0370b3609b4008805300161e1406c8c77038200e41fa801900120c14270815308fe1fd409d8029075e015402c812710f1015613380fd063e0b82014c6490c8a09ac2f28264803300e4008878501b200dc2cd8c7700a6268406a8499158a347400c83d3001604f443c87f5031e079420483ab071e0aa407784ad0052148c254403980221e1406c8985108d00de02a803900a6004401b876913b6016a01bc05507ea00e402980d90ca617342ea85d30bb6005c55b8ac5060a138423f81f10f6e1434322802d0e0200da02ac0110072014c32985cd0baa005c27080630ed231543d8403980a600443c280d9130a211c3df805b0f7e0304029800b00221e1406c8985108e165401c80550fea063c175405b802e051416c82df05a101563df82630016020409d805b05e20a3411a8054807303040298263050a00443c280d9001616542e68125045a03bc065806b07860da401c834300c208ba01cc00b14b21fd43c2800b05e200e4079887880d706cc33c812f05aa01140c140638182098c1838179079901862f683668033002c0e0859b00c604ec56f85cf1355004602984230012276c02984230032002400880ad108e07dc035887901ba12244d08ce301aa034419381c9043a02fc02287f504f608e4030406b801607ac3fa80a1003a2032008c053084600244ed800783ee002c00387bf050a03041078c49183201ac423801103560ab2035c7bf018207dc1078285189230641b48263000e002c21180090d1a173409282ad043205d452c8103054a080a030c00b0142166c0308062800f001c3df4063801618c43448af515860bbc2d2406189e606c202ec9a1158a18c4286845080b7002c29f85ed1136016a029c00b0102341a028c383187501062cd800b0bda253c1378a68806f17941384035803e015c08f802b0063195c017c35d1005007e0058057002e010400f805f0f6200c43d480350ca6174c2ed82cf09da1edc1c7803d071e0d14135830518c61cd41938029006e00bc20881150c560efa01eca4918a60da41d14035801614fc2c186530ba6176c17f82cf09e22e444d885690bee08d42bb8295067d00c6005805f0f62059401887b7003a1eaa018c329001614fc2c186530d22174c2ed82cf07ba2e4417f80350ad20914318401f80ba002c02b804100a6005c00f80310fca131c062803d0ca6174c2ed82cf09ca13b4256883e80630c142d6803100c616f414280c1038615bc0688bf900c21d5c12b80cb134201443f640638016194c2e685d30bb60b3c5c889b10bca17dc3218a8f08c62cfa018c5ad060a1db406081c302aa31842bd806101362fec3b9401f802e0c14194801f0eea0a14060865300d6173403d80ed01ca15bc392401f802e0c142d6801f0ca617642e685d316d200c41ee8551050a03040688bf9024a2b1424a8235052e18c4327842a806312640688284803f))) (q (q (ReplayFast.packedGroup 6 0x3e00080070016185415f800480130004437800d023e001c005816d02ca219c1d4859b13b6002412081950b0e092c1fa85f702a22ad426384e50cba03aa004c3a900020024437400d80021dec00781e905c6002c00683a90002001c40182bf060a0f0c1b48537013e01e4413883d00a22b9433086630c2617cc0bd8a8e801f0034000877b0fd6003c0478802801b00341948001000e002c3bd886f01120b8c0f4859b057e0c141e18369072214dc493807910ce209c088883d094e08a410e866311ba19840128237005a04fc1958045007a04e413c83e306a50036000800d0055003e000800700161ed401a82cd0c2a0afa006c00110de0ea400689db042d00361d4800993b6001c00586531632000c2ed800e8007002c00386570ca62c641b085db0dea1ab401385108003000400580811046002c00380010022015c2cd800301ba03540048329001a26040e280d9002a211c28d812910f2139427880f10411003600480070002004402b859b0006002c3c28013068220341b4814d00321984331887909ca019425b884707c60f5434683fb12921c22001c0090652002c00380010022015c2cd888b060a005c3c28c77101a2b9400e853f0006032434b801f003625345648ac5151a259c00684d6803f002c6528006803b002c00380010022015c00480170f0a2034572859b18ee222c194826d003221e400d801d108e2a5c4b389c9043e2bba00ec03318620c9c1548117019e00a40ad83ae8037000443c800b000e004402b8ae50012166c63b832901a2034c571832705522534347821d14922ea421b8369039900660058d0b000d005e008800111160c1400480570b3607a41e1853700f2209c42382b5043a3382004c011000e000402b80170012002c3fa816510f200644c081c501b226cc0d28847025e1264231838f04d6080200cc0070002004402b859b00160ddc06e80d506ca203200bc0070002004402b800b0102085c0b2859b10f2005c40682f7003600744234017800e000400880570016020410b81650b361e14074880d05522b944b58381127e2b7405e836511ba062421485410045004600580010102208c00c83290022002c00385950102029400f81c501b22a9c24c885d112a193c1ee850b002e2f1c330838b05920b041628ac30c4201b42a8842a802f002c003859515ca2b84052801701020bcc5618576803f006400b86150002001c00582bf01261efa00cc00b0002020441180070b2a002c05280170022185400082bf0fea1efc0b68063060e0a142e6836901a2025457a8ac915bd005e00b80011019005e00580070b2a004402480a518ee2b845728019003e052c00b821f0ba212340698323057a20445648576803f1b6422a804f05de2bda00cc00b000e165457280a5002231dc4f5893f01ea08e400385fd0d1e18fc15e401180021e14000800b01020044411401786e2052a008c0110016001c30a8001057e004c18681f3120d004600087850002002c040882300221854003800b00020afc3df8263050a030418383cd189207cc16b802f0435004600580070b2a004406e80d500021fd4406837706c9004630a8001001602040038823057e1e1416681e9006e1efa006c5f30bc5000600f826d001602040038019001a00040108086801b006400f8007001a008432b8043001b004400f80070016166c32985db0ba6195c4ed80810076003417f82cf02ae04e454786f9032e0d82008c00b000e007c4ed859b0ca6176c2e9803b002e019c2a8850b0022195c0408361032e1a8404f80a30a6e0ada00bc017003d00e629b856104b60cfa019c345093d00a618288bd14920b6c10a8537077e111c03c8298804f13a40ff4019803e09b4003800b0102047c014800113b6166c32986570ba6176c06e803b00ce0b3c06a88130aa2142c2768027103612f400c804a803f001c4ed801e8053047c003800b13b6166c32986570ba6176c285803300720d7406e80d50012076402f86910fbe154400cc019005100e608f82e3002d00ce00580070cae194c2ed85d30b9a0afc1828033194a00e41ae805f100a01943fe4039800e002c28589db023e02040f483c306d214dc46e809f00f204e42b681150da61c5410e81d514162cb2019c11f0cae005c1ae87df000e002c06a859b01ba195c28586530bb6174c4ed811f00520344193805f043a0062014cac5092a193c22982f5066d0066003800b0ef2301c27485cb0c79005e003800b0a16195c32985db0ba6276c040821700220d8456e800e8023001c00580810dea1bdc28886d109d2304c2af81d4800f001c343800710de075c28784e10009001e00b80070ca500362cd82210a96154411383d70186125a003c029001602043fc80170ba6001c2ec800d023e166c008801900660b1c1618a83007214fc550842901921ac402e4039800e166c0058017010200a400c8197001a004407485d50012174c2ec803f0fc2057401c881b10aa204a01fc00b0b8223bc68680228067001c2cd800b002e00a404087f9032e003400880e90baa0024057815f00662a8440984bf08fe03340a040338022003405780e902be05240b8807900fa00a400b85d50012174c005800704da020401187e1064e00fc085806f08061d42011c00b13d6170417d8b62803308842a5855101920472006c00b0052021c003859b18ee) (ReplayFast.packedGroup 2 0x2c15d81970ac2087403c8114801f0024006811f000e002c17182bf05c6098c0008285018203b4072874504a205544ca80390456086c0bf863700f2058a004c007001600043f5816510ce00243da8263001e030440189eb127e23bc11a80f109ca0e84146400f80021fac00487b5001e21b4142856f0419)) (q (ReplayFast.packedGroup 1 0x1ed4647800906520ea400282bf060a194c0018ca50b9a219c008801309d22f3446e40138016001c32985db0a162c6409c85770d7e2ea463a8a8c8023) (ReplayFast.packedGroup 0 0x886f0006000401840038002075c000886f001600340038001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289484 : (runProg 6 (evenMask 217) (s2289484,get4 s2289484 0) p2289484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h59 h60 h61 h64 h90 h92 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2289484 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4055 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,Z809,(R (R Z1844 u44 44) u164 164),Z2834⟩,⟨⟨(R Z295 u69 69),(R Z4151 u126 126),(R Z295 u69 69),(R Z295 u69 69)⟩,Z997,Z2055,(R (R Z3313 u124 124) u126 126)⟩,⟨Z512,Z1215,Z2409,Z3644⟩,⟨(R Z701 u94 94),Z1566,(R u50 Z2648 50),Z3955⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4075,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z880 50),(R u101 Z1889 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z339 7),Z1050,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359⟩,⟨Z547,(R u57 Z1253 57),Z2464,Z3753⟩,⟨(R u71 Z739 71),(R Z1601 u93 93),(R u60 Z2665 60),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4107,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R u101 Z1934 101),Z2907⟩,⟨(R u1 Z392 1),(R u7 Z1137 7),(R (R Z2270 u106 106) u124 124),Z3443⟩,⟨(R Z595 u92 92),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 (R u50 Z2493 50) 57),Z3868⟩,⟨Z769,Z1642,(R u37 Z2719 37),Z3998⟩⟩,⟨⟨⟨Z183,(R Z4129 u126 126),Z183,Z183⟩,Z961,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z467,Z1177,(R (R Z2380 u106 106) u126 126),Z3521⟩,⟨Z652,(R (R Z1521 u22 22) u26 26),Z2607,Z3932⟩,⟨Z790,(R (R Z1763 u106 106) u114 114),Z2795,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),Z1861,Z2841⟩,⟨⟨(R u7 Z314 7),Z4161,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1008,(R u57 Z2067 57),Z3319⟩,⟨Z522,Z1221,Z2418,Z3661⟩,⟨Z705,Z1572,(R u60 Z2652 60),Z3960⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z895 90),(R u101 Z1895 101),Z2887⟩,⟨(R u7 Z343 7),Z1108,Z2203,Z3385⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1341,Z2473,Z3810⟩,⟨(R u71 Z746 71),Z1606,Z2680,Z3982⟩⟩,⟨⟨⟨Z155,Z4113,Z155,Z155⟩,(R Z938 u3 3),(R u101 Z1939 101),Z2911⟩,⟨(R Z410 u137 137),(R u7 Z1146 7),Z2276,Z3469⟩,⟨Z599,Z1448,(R u50 Z2547 50),(R Z3902 u22 22)⟩,⟨Z773,(R Z1656 u94 94),(R u101 Z2742 101),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z187,(R Z4133 u106 106),Z187,Z187⟩,Z968,Z2026,Z3247⟩,⟨(R u90 Z478 90),Z1191,Z2385,Z3546⟩,⟨(R (R Z674 u46 46) u142 142),Z1553,(R (R Z2618 u59 59) u179 179),Z3940⟩,⟨Z796,(R (R Z1788 u3 3) u33 33),Z2808,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z830 1),Z1867,Z2856⟩,⟨(R u71 Z319 71),(R Z1020 u92 92),Z2126,Z3323⟩,⟨Z529,Z1225,Z2432,Z3668⟩,⟨(R u7 Z714 7),Z1584,(R u60 Z2656 60),Z3965⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z907 90),(R u101 Z1901 101),Z2893⟩,⟨(R u71 Z362 71),(R Z1124 u94 94),(R (R Z2219 u105 105) u123 123),Z3412⟩,⟨Z573,Z1358,Z2481,Z3820⟩,⟨Z754,Z1620,(R (R Z2695 u114 114) u124 124),Z3987⟩⟩,⟨⟨⟨Z159,Z4117,Z159,Z159⟩,Z945,Z1958,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z440,(R u71 Z1163 71),(R u101 Z2304 101),Z3473⟩,⟨Z618,(R (R Z1470 u61 61) u157 157),(R u50 Z2560 50),Z3914⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),Z2755,(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨Z247,(R Z4139 u106 106),Z247,Z247⟩,Z973,Z2031,(R Z3262 u123 123)⟩,⟨Z493,Z1202,Z2392,Z3599⟩,⟨Z682,Z1557,Z2639,Z3945⟩,⟨Z800,Z1814,Z2815,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4070 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z849 65),(R u37 Z1875 37),Z2863⟩,⟨(R u71 Z328 71),Z1034,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3328⟩,⟨Z538,Z1231,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3691⟩,⟨(R u7 Z723 7),Z1589,(R u60 (R u50 Z2661 50) 60),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,(R u37 Z1908 37),Z2902⟩,⟨(R u71 Z370 71),(R Z1128 u94 94),Z2254,Z3424⟩,⟨Z581,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2485,Z3824⟩,⟨Z762,(R (R Z1630 u64 64) u160 160),(R u37 Z2703 37),Z3992⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4123,(R Z164 u3 3),(R Z164 u3 3)⟩,Z952,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z453,(R u71 Z1171 71),Z2359,Z3500⟩,⟨Z629,Z1503,(R (R (R u50 Z2567 50) u58 58) u178 178),(R Z3922 u106 106)⟩,⟨Z782,(R u50 Z1728 50),Z2767,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z287,(R Z4145 u126 126),Z287,Z287⟩,(R Z993 u148 148),Z2048,Z3300⟩,⟨Z499,Z1209,Z2401,Z3604⟩,⟨Z689,Z1562,(R (R Z2644 u113 113) u123 123),Z3950⟩,⟨Z804,Z1831,Z2829,(R Z4050 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4056 u93 93) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,Z810,Z1852,Z2836⟩,⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,Z999,Z2056,(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z514 u3 3),Z1217,Z2411,Z3645⟩,⟨(R Z702 u94 94),Z1568,(R u60 (R u50 Z2649 50) 60),Z3956⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4077 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z885 u22 22) u26 26),(R u101 Z1890 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z340 7),Z1053,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3375⟩,⟨Z548,(R u57 Z1254 57),Z2469,Z3754⟩,⟨(R u71 Z740 71),(R Z1602 u93 93),Z2666,(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4109,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z928,(R u101 Z1936 101),Z2908⟩,⟨(R u1 Z395 1),(R u7 Z1139 7),(R (R Z2272 u106 106) u124 124),Z3445⟩,⟨(R Z596 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 (R u50 Z2497 50) 57),Z3896⟩,⟨Z770,(R (R Z1653 u92 92) u94 94),(R (R Z2722 u61 61) u181 181),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,Z964,Z2011,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u90 Z469 90),Z1182,(R (R Z2381 u106 106) u126 126),Z3524⟩,⟨Z653,(R (R Z1522 u22 22) u26 26),Z2613,(R Z3936 u126 126)⟩,⟨Z791,Z1765,(R (R Z2800 u114 114) u126 126),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4061 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z825 1),Z1864,Z2843⟩,⟨⟨(R u7 Z315 7),(R Z4163 u126 126),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1017 u92 92),(R u57 Z2070 57),Z3320⟩,⟨Z523,Z1222,Z2420,Z3663⟩,⟨(R u7 Z707 7),Z1574,Z2653,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4086 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z901 90),(R u101 Z1896 101),Z2888⟩,⟨(R u7 Z344 7),Z1114,Z2214,Z3386⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1352,Z2475,Z3811⟩,⟨(R u71 Z748 71),Z1608,Z2683,(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z156,(R Z4114 u106 106),Z156,Z156⟩,(R Z940 u3 3),(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨(R u65 Z415 65),(R u7 Z1148 7),(R u37 Z2287 37),Z3470⟩,⟨Z602,Z1450,(R u50 Z2548 50),Z3906⟩,⟨Z774,(R Z1657 u92 92),(R (R Z2748 u113 113) u125 125),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z188,(R Z4135 u106 106),Z188,Z188⟩,Z969,Z2027,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u90 Z480 90),Z1199,Z2386,Z3550⟩,⟨(R (R Z676 u46 46) u142 142),Z1554,(R (R Z2619 u59 59) u179 179),(R Z3941 u22 22)⟩,⟨Z797,(R (R Z1791 u3 3) u33 33),Z2810,(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z833 u145 145),Z1868,Z2858⟩,⟨(R u71 Z320 71),(R Z1021 u92 92),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3324⟩,⟨Z531,Z1226,Z2433,Z3670⟩,⟨(R u7 Z716 7),Z1585,Z2657,Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z913 u114 114),(R u101 (R Z1904 u69 69) 101),Z2894⟩,⟨(R u71 Z363 71),Z1125,(R (R Z2220 u105 105) u123 123),Z3413⟩,⟨Z574,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2482,Z3821⟩,⟨Z758,(R (R Z1627 u28 28) u160 160),(R (R Z2697 u114 114) u124 124),Z3989⟩⟩,⟨⟨⟨Z160,Z4118,Z160,Z160⟩,Z947,(R u37 (R u7 Z1962 7) 37),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z444,(R u71 Z1165 71),(R u101 Z2311 101),Z3475⟩,⟨(R Z620 u5 5),(R (R Z1471 u61 61) u157 157),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3916⟩,⟨Z778,Z1712,(R u50 Z2758 50),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4140,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z976,Z2033,(R (R Z3263 u123 123) u125 125)⟩,⟨Z494,(R Z1203 u22 22),Z2394,Z3601⟩,⟨Z683,Z1558,(R (R Z2641 u113 113) u123 123),Z3947⟩,⟨Z801,Z1817,Z2817,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z859 u89 89) u113 113),(R u37 Z1876 37),Z2869⟩,⟨(R u71 Z330 71),Z1041,Z2170,Z3351⟩,⟨Z540,(R u57 Z1248 57),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3694⟩,⟨(R u7 Z725 7),Z1597,(R u60 (R u50 Z2662 50) 60),Z3972⟩⟩,⟨⟨⟨Z87,Z4104,Z87,Z87⟩,Z921,(R u37 Z1911 37),Z2903⟩,⟨Z386,Z1129,Z2256,Z3425⟩,⟨Z583,Z1384,Z2486,Z3825⟩,⟨Z764,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2710 37),Z3994⟩⟩,⟨⟨⟨Z179,Z4124,Z179,Z179⟩,Z954,(R u101 (R u71 Z1988 71) 101),Z3211⟩,⟨Z455,(R u71 Z1172 71),Z2370,Z3501⟩,⟨Z632,Z1504,Z2594,Z3924⟩,⟨Z785,(R u50 Z1729 50),(R u50 Z2770 50),(R (R Z4015 u22 22) u126 126)⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,(R (R Z994 u28 28) u148 148),Z2049,Z3310⟩,⟨Z500,Z1210,Z2404,Z3609⟩,⟨Z693,Z1563,(R Z2645 u123 123),(R Z3951 u106 106)⟩,⟨Z806,(R (R Z1839 u44 44) u164 164),Z2830,(R Z4052 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4057 u93 93),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z811,Z1853,Z2837⟩,⟨⟨(R u7 Z304 7),Z4158,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1002,Z2057,Z3317⟩,⟨(R Z515 u3 3),Z1219,Z2414,Z3647⟩,⟨(R Z703 u94 94),Z1569,(R u50 Z2650 50),(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,(R u101 Z1891 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z341 7),Z1056,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3382⟩,⟨Z551,(R u122 (R u90 Z1334 90) 122),Z2470,Z3756⟩,⟨(R u71 Z742 71),(R Z1603 u93 93),(R u60 Z2667 60),Z3979⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,Z932,(R u101 Z1937 101),Z2909⟩,⟨(R u1 Z398 1),(R u7 Z1143 7),(R (R Z2273 u106 106) u124 124),Z3446⟩,⟨(R Z597 u92 92),(R (R Z1392 u92 92) u123 123),(R u57 Z2499 57),Z3898⟩,⟨Z771,(R (R Z1654 u92 92) u94 94),(R u101 Z2729 101),(R (R Z4001 u22 22) u93 93)⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,Z966,Z2022,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u90 Z472 90),Z1187,Z2382,Z3525⟩,⟨Z655,(R (R Z1525 u22 22) u26 26),(R (R Z2615 u59 59) u179 179),Z3938⟩,⟨Z794,Z1773,Z2806,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4063 u93 93) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),Z1865,Z2850⟩,⟨⟨(R u7 Z316 7),Z4164,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1018 u92 92),(R u57 Z2074 57),Z3321⟩,⟨Z525,Z1223,Z2421,Z3665⟩,⟨(R u7 Z710 7),Z1577,Z2654,Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,(R u101 Z1898 101),Z2889⟩,⟨(R Z360 u136 136),Z1121,(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1353,Z2477,Z3816⟩,⟨(R u71 Z749 71),Z1609,Z2692,Z3984⟩⟩,⟨⟨⟨Z157,(R Z4115 u106 106),Z157,Z157⟩,(R Z943 u3 3),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨(R u65 Z424 65),(R u7 Z1149 7),(R u37 Z2291 37),Z3471⟩,⟨Z609,Z1453,(R u50 Z2551 50),(R Z3908 u93 93)⟩,⟨Z775,(R (R Z1658 u92 92) u94 94),Z2753,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z189,(R Z4136 u106 106),Z189,Z189⟩,Z970,Z2028,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u90 Z483 90),Z1200,Z2388,Z3551⟩,⟨Z679,Z1555,(R (R Z2620 u59 59) u179 179),Z3943⟩,⟨Z798,Z1799,Z2811,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z840 65),Z1869,Z2859⟩,⟨(R u71 Z321 71),(R Z1022 u92 92),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3325⟩,⟨Z532,Z1227,Z2434,Z3689⟩,⟨(R u7 Z720 7),Z1586,(R u60 (R u50 Z2658 50) 60),Z3968⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4100 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,Z1905,Z2895⟩,⟨(R u71 Z365 71),(R Z1126 u94 94),(R Z2221 u123 123),Z3415⟩,⟨Z577,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2483,Z3822⟩,⟨Z759,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2699 u114 114) u124 124),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z161,Z4119,Z161,Z161⟩,Z948,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z447,(R u71 Z1167 71),(R u101 Z2317 101),Z3491⟩,⟨(R Z621 u5 5),(R (R Z1472 u61 61) u157 157),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3919⟩,⟨Z779,(R u50 Z1726 50),(R u50 Z2764 50),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z284,Z4142,Z284,Z284⟩,Z982,Z2034,Z3298⟩,⟨Z496,(R Z1205 u22 22),Z2395,Z3602⟩,⟨Z685,Z1559,(R (R Z2642 u113 113) u123 123),Z3948⟩,⟨Z802,Z1818,Z2821,(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4072,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,(R u37 Z1885 37),Z2875⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1046 u5 5) u22 22),Z2185,Z3352⟩,⟨Z541,(R u57 Z1250 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨(R Z728 u143 143),Z1598,(R u50 Z2663 50),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4105 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,(R u101 Z1932 101),Z2904⟩,⟨Z387,(R u7 Z1132 7),Z2258,Z3427⟩,⟨Z587,(R (R Z1388 u89 89) u92 92),Z2487,Z3854⟩,⟨Z765,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2712 37),Z3995⟩⟩,⟨⟨⟨Z181,Z4125,Z181,Z181⟩,Z956,(R u101 (R u71 Z1997 71) 101),Z3231⟩,⟨Z458,(R u71 Z1174 71),(R (R Z2376 u106 106) u126 126),Z3505⟩,⟨(R (R Z649 u69 69) u93 93),Z1510,Z2600,Z3926⟩,⟨Z787,(R u50 Z1732 50),(R Z2777 u22 22),(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z290,Z4148,Z290,Z290⟩,(R (R Z995 u28 28) u148 148),Z2051,(R (R Z3311 u124 124) u126 126)⟩,⟨Z503,Z1212,Z2406,Z3610⟩,⟨Z696,Z1564,(R (R Z2646 u113 113) u123 123),Z3952⟩,⟨Z807,(R (R Z1842 u44 44) u164 164),Z2832,(R Z4053 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),Z1854,Z2839⟩,⟨⟨(R u7 Z305 7),(R Z4160 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1006,Z2059,Z3318⟩,⟨(R Z519 u3 3),Z1220,Z2415,Z3651⟩,⟨(R Z704 u94 94),Z1571,(R u50 Z2651 50),Z3959⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z892 90),(R u101 Z1892 101),Z2886⟩,⟨(R u7 Z342 7),(R (R Z1075 u69 69) u93 93),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3384⟩,⟨Z557,(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),Z2471,Z3757⟩,⟨(R u71 Z745 71),(R Z1605 u93 93),Z2679,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z153,(R Z4112 u126 126),Z153,Z153⟩,Z935,(R u101 Z1938 101),Z2910⟩,⟨(R u1 Z401 1),(R u7 Z1145 7),(R (R Z2275 u106 106) u124 124),Z3449⟩,⟨(R Z598 u92 92),(R (R Z1393 u89 89) u123 123),(R u57 Z2503 57),Z3900⟩,⟨Z772,(R (R Z1655 u92 92) u94 94),(R u101 Z2736 101),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z186,(R Z4132 u106 106),Z186,Z186⟩,Z967,Z2025,Z3246⟩,⟨Z477,Z1189,Z2383,Z3545⟩,⟨Z664,(R (R Z1526 u22 22) u26 26),(R (R Z2616 u59 59) u179 179),Z3939⟩,⟨Z795,(R (R Z1787 u3 3) u33 33),Z2807,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z828 1),Z1866,Z2855⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4167 u126 126),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1019,(R u57 Z2076 57),Z3322⟩,⟨Z526,Z1224,Z2427,Z3666⟩,⟨(R u7 Z713 7),Z1579,(R u60 Z2655 60),(R Z3964 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z904 90),(R u101 Z1899 101),Z2890⟩,⟨(R u71 Z361 71),(R Z1123 u94 94),(R Z2218 u105 105),Z3390⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1355,Z2480,Z3817⟩,⟨(R u71 Z751 71),Z1614,(R (R Z2694 u114 114) u124 124),Z3986⟩⟩,⟨⟨⟨Z158,Z4116,Z158,Z158⟩,Z944,Z1957,(R u57 Z2928 57)⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1161 71),(R (R (R Z2299 u46 46) u61 61) u173 173),Z3472⟩,⟨Z615,(R (R Z1469 u61 61) u157 157),(R u50 Z2553 50),Z3910⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u50 Z2754 50),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z190,(R (R Z4138 u106 106) u126 126),Z190,Z190⟩,Z971,Z2029,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z488 u106 106),Z1201,Z2389,Z3598⟩,⟨Z680,Z1556,Z2626,(R Z3944 u93 93)⟩,⟨Z799,Z1813,Z2813,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4069,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z843 65),Z1870,Z2862⟩,⟨(R u71 Z327 71),Z1023,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327⟩,⟨Z535,Z1228,Z2435,Z3690⟩,⟨(R u7 Z722 7),Z1588,(R u50 Z2660 50),Z3969⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,Z918,(R u37 Z1906 37),Z2896⟩,⟨(R u71 Z368 71),(R Z1127 u94 94),(R (R Z2222 u105 105) u123 123),Z3417⟩,⟨Z579,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2484,Z3823⟩,⟨Z761,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2700,Z3991⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4122,(R Z163 u3 3),(R Z163 u3 3)⟩,Z950,(R u37 (R u7 Z1973 7) 37),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z451,(R u71 Z1169 71),(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨Z626,(R (R Z1473 u61 61) u157 157),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3920⟩,⟨Z780,Z1727,(R u50 Z2765 50),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z285,Z4143,Z285,Z285⟩,(R (R Z992 u28 28) u148 148),Z2035,Z3299⟩,⟨Z497,(R Z1206 u22 22),Z2398,Z3603⟩,⟨Z687,Z1560,(R Z2643 u113 113),Z3949⟩,⟨Z803,Z1819,Z2824,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z868 50),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z2880 u64 64) u184 184)⟩,⟨Z334,(R (R Z1047 u5 5) u22 22),Z2188,Z3353⟩,⟨Z546,(R u57 Z1251 57),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3752⟩,⟨(R u71 Z736 71),(R Z1600 u93 93),(R u60 Z2664 60),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4106,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R u101 Z1933 101),Z2906⟩,⟨(R u1 Z389 1),(R u7 Z1135 7),Z2267,Z3430⟩,⟨(R Z593 u92 92),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 (R u50 Z2490 50) 57),Z3866⟩,⟨Z768,Z1641,(R u37 Z2716 37),(R Z3997 u126 126)⟩⟩,⟨⟨⟨Z182,(R Z4128 u126 126),Z182,Z182⟩,Z958,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z461 u26 26),(R u71 Z1175 71),(R (R Z2378 u106 106) u126 126),Z3519⟩,⟨(R (R Z651 u69 69) u93 93),Z1516,Z2606,Z3930⟩,⟨Z788,(R (R Z1759 u106 106) u114 114),Z2783,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z293,Z4149,Z293,Z293⟩,(R (R Z996 u28 28) u148 148),Z2054,(R (R Z3312 u124 124) u126 126)⟩,⟨Z509,Z1213,Z2408,Z3613⟩,⟨(R Z699 u94 94),Z1565,Z2647,Z3953⟩,⟨Z808,(R (R Z1843 u44 44) u164 164),Z2833,(R Z4054 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289484 ok2289484)
