import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 155653) (lf 4362477615) (lf 53332690051105) (lf 10201194520)) (node (lf 1302663) (lf 106115691389105) (lf 8389501029) (lf 109964048269376)) (node (lf 10537361555) (lf 1794243) (lf 140754468831452) (lf 10537361555)) (node (lf 15235113123) (lf 8191327264458147414166) (lf 3309885) (lf 15235113123))) (node (node (lf 1122437) (lf 434227) (lf 6913040483) (lf 1695900)) (node (lf 7674638256168252833928) (lf 42336097181701) (lf 7449960551) (lf 15302418532)) (node (lf 6375612447) (lf 15906480269) (lf 1153061708849987774) (lf 6375612447)) (node (lf 1026915284316078212) (lf 14967087323) (lf 3211601) (lf 1026915284316078212))) (node (node (lf 40134926082057) (lf 106115288703145) (lf 61029808136231) (lf 117659019165736)) (node (lf 702645114753925252) (lf 1468220762757857351) (lf 7449747505) (lf 15033172047)) (node (lf 53330676293663) (lf 6510223433) (lf 3252619) (lf 53330676293663)) (node (lf 3221561352) (lf 12839492372788973043788) (lf 3211631) (lf 3221561352))) (node (node (lf 112710479126669) (lf 173731159187508) (lf 1925227) (lf 15436447846)) (node (lf 2147688470) (lf 8560262138234951729288) (lf 16510632146) (lf 125358687682646)) (node (lf 123705863938201) (lf 14698569875) (lf 3277079) (lf 123705863938201)) (node (lf 130303739125901) (lf 53332690001951) (lf 1105999) (lf 130303739125901)))) (node (node (node (lf 1106053) (lf 4362477585) (lf 53332622835744) (lf 123155503644696)) (node (lf 927837191354318982) (lf 869299194036617376) (lf 13429788191944845590604) (lf 117660629778496)) (node (lf 88521223397525) (lf 1679437) (lf 140754468831452) (lf 88521223397525)) (node (lf 15369347235) (lf 9076798001593970114710) (lf 3227973) (lf 15369347235))) (node (node (lf 1613957) (lf 417811) (lf 15504023779) (lf 15302099044)) (node (lf 10403094675) (lf 55531042086981) (lf 7449927727) (lf 13422420040)) (node (lf 423355959239458838) (lf 647239) (lf 141304359002305) (lf 423355959239458838)) (node (lf 56628003282983) (lf 14967070875) (lf 3178845) (lf 56628003282983))) (node (node (lf 84122371432581) (lf 105565532881064) (lf 60480052314150) (lf 138549740404776)) (node (lf 2080579607) (lf 7896134315035445444742) (lf 7382630448) (lf 15435874383)) (node (lf 53330676293649) (lf 101553310987325458780586000) (lf 3350935) (lf 53330676293649)) (node (lf 163830319898658) (lf 139103322218701) (lf 3342703) (lf 163830319898658))) (node (node (lf 918828891648401540) (lf 17114341567) (lf 4501501009324950700074) (lf 13087703092)) (node (lf 101715631349911) (lf 745549) (lf 8523849851) (lf 125359358771296)) (node (lf 106113677861009) (lf 6174711890) (lf 3293473) (lf 106113677861009)) (node (lf 3288719399) (lf 69825364418591) (lf 15033491552) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 106114751783081) (lf 141302345474257) (lf 139648178307096)) (node (lf 5435957257) (lf 1153027619828400288) (lf 139104127590605) (lf 138551351017536)) (node (lf 121506572230805) (lf 6241755205) (lf 8523825262) (lf 121506572230805)) (node (lf 15369347241) (lf 123709622395033) (lf 3342663) (lf 15369347241))) (node (node (lf 1630343) (lf 434226) (lf 15772442787) (lf 11544100904)) (node (lf 945840594210685075) (lf 11953940565911115702276) (lf 69826438291503) (lf 125357748158536)) (node (lf 12819095707) (lf 1695943) (lf 141304291885248) (lf 12819095707)) (node (lf 10847144907794660253730) (lf 53332555817045) (lf 3277151) (lf 10847144907794660253730))) (node (node (lf 92919001391241) (lf 1556650) (lf 9076843046387410583718) (lf 1597612)) (node (lf 5838725143) (lf 40136939708425) (lf 1007667) (lf 17046683727)) (node (lf 88521357631641) (lf 1728595) (lf 3326217) (lf 88521357631641)) (node (lf 11745452195) (lf 1135030266232520908) (lf 10201653272) (lf 11745452195))) (node (node (lf 385055) (lf 17114325151) (lf 16040943843) (lf 12080283700)) (node (lf 6789122479188201341064) (lf 876635) (lf 8523833435) (lf 126459138850916)) (node (lf 8265006124671624773776) (lf 52232641470487) (lf 3260715) (lf 8265006124671624773776)) (node (lf 11745452199) (lf 140202833862875) (lf 17046757502) (lf 11745452199)))) (node (node (node (lf 1597603) (lf 106114751733905) (lf 9445746397716005126304) (lf 12886179904)) (node (lf 10805715085) (lf 1859779) (lf 1135037413930598572) (lf 1695939)) (node (lf 990879889489084556) (lf 14832771277) (lf 141304358756543) (lf 990879889489084556)) (node (lf 12148121733) (lf 123159866572952) (lf 3260747) (lf 12148121733))) (node (node (lf 40134925950981) (lf 409638) (lf 6778798148) (lf 109962437656616)) (node (lf 86321931657349) (lf 1026930679425286276) (lf 1076488969238724782) (lf 688207)) (node (lf 14966841503) (lf 53331750395977) (lf 3187075) (lf 14966841503)) (node (lf 1384489) (lf 68725987057749) (lf 3309923) (lf 1384489))) (node (node (lf 7379454317793297612932) (lf 68723839311925) (lf 128108608659625) (lf 1409108)) (node (lf 963857191877664902) (lf 43985364631560) (lf 67076786634802) (lf 15301640276)) (node (lf 123705863954585) (lf 6107619411) (lf 3260687) (lf 123705863954585)) (node (lf 11879686315) (lf 53332690034775) (lf 12080701492) (lf 11879686315))) (node (node (lf 1187975) (lf 4362567728) (lf 1941613) (lf 126455917625396)) (node (lf 7969822190145161576584) (lf 1794253) (lf 68727664902204) (lf 139653412798566)) (node (lf 1368227) (lf 47834259308566) (lf 3178813) (lf 1368227)) (node (lf 16040583343) (lf 8265145767599913156766) (lf 98966247473176) (lf 16040583343))))) (node (node (node (node (lf 286725) (lf 35737416572945) (lf 53332689952801) (lf 13892780056)) (node (lf 1433735) (lf 141300197744825) (lf 7315693645) (lf 12885549120)) (node (lf 14698127515) (lf 1925315) (lf 17181941996) (lf 14698127515)) (node (lf 11611218083) (lf 9076798002144061571222) (lf 3326269) (lf 11611218083))) (node (node (lf 1155205) (lf 3557187619) (lf 7181475939) (lf 1278036)) (node (lf 1204243) (lf 55531042054213) (lf 8523735147) (lf 15436636262)) (node (lf 2080595991) (lf 8707854109071898083468) (lf 1153061708313116862) (lf 2080595991)) (node (lf 1368103) (lf 14832853203) (lf 3244369) (lf 1368103))) (node (node (lf 9740061028098951421956) (lf 106115288703129) (lf 60480052543558) (lf 123156577386536)) (node (lf 810731505810817156) (lf 1468229558850879559) (lf 7315529777) (lf 15034081376)) (node (lf 35736342700049) (lf 53331750363153) (lf 3260675) (lf 35736342700049)) (node (lf 12416524425) (lf 139103322218715) (lf 3244399) (lf 12416524425))) (node (node (lf 95118293049477) (lf 1423205656265465908) (lf 7449976939) (lf 16912842876)) (node (lf 1677901832) (lf 8560262142083443769480) (lf 17114783975) (lf 126458199326806)) (node (lf 106113677893777) (lf 981902380672499858) (lf 3178785) (lf 106113677893777)) (node (lf 15906218125) (lf 69825498701855) (lf 1695879) (lf 15906218125)))) (node (node (node (lf 1204357) (lf 11215908654132681310224) (lf 53332488618016) (lf 125354526933016)) (node (lf 1187857) (lf 1153027620231119024) (lf 139104127639781) (lf 123158187999296)) (node (lf 88521223397517) (lf 5436448837) (lf 2089087) (lf 88521223397517)) (node (lf 15369412771) (lf 123709622509769) (lf 3211591) (lf 15369412771))) (node (node (lf 1122439) (lf 1482805) (lf 15772459235) (lf 15436316774)) (node (lf 14161191059) (lf 46734412128261) (lf 8523735087) (lf 13893173320)) (node (lf 10805829783) (lf 778319) (lf 141304358772929) (lf 10805829783)) (node (lf 6912548903) (lf 14698569883) (lf 3277149) (lf 6912548903))) (node (node (lf 110510650499205) (lf 101716906541208) (lf 9076870068535266394310) (lf 139649252048936)) (node (lf 5838675991) (lf 8486430125394151096454) (lf 7248412720) (lf 15436734566)) (node (lf 10625612834976808763408) (lf 123709085556937) (lf 3178761) (lf 10625612834976808763408)) (node (lf 11745468587) (lf 123709890863261) (lf 3252619) (lf 11745468587))) (node (node (lf 253969) (lf 140200686117039) (lf 16040960235) (lf 109963242962996)) (node (lf 119309428007063) (lf 876621) (lf 8389615723) (lf 126458870415456)) (node (lf 123705863905425) (lf 5704925252) (lf 3326241) (lf 123705863905425)) (node (lf 7449485359) (lf 105784551419033653416149022) (lf 15301927012) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 106114751766697) (lf 141302345474209) (lf 11275567144)) (node (lf 3288604689) (lf 1614019) (lf 139104127590573) (lf 139650862661696)) (node (lf 121506572181645) (lf 7315497029) (lf 8523825246) (lf 121506572181645)) (node (lf 12148088965) (lf 123159866687688) (lf 3162443) (lf 12148088965))) (node (node (lf 1122313) (lf 4026966066) (lf 1876069) (lf 98967321215016)) (node (lf 86321931657363) (lf 125907840344261) (lf 110621361574202983892762670) (lf 126457259802696)) (node (lf 14966579355) (lf 1827023) (lf 141304291655872) (lf 14966579355)) (node (lf 127004935774371) (lf 68725987057755) (lf 3318163) (lf 127004935774371))) (node (node (lf 110511187435657) (lf 1556634) (lf 9076870068535266164902) (lf 13423181896)) (node (lf 10256777031044749778962) (lf 44535120437257) (lf 811091) (lf 17047347326)) (node (lf 106113677910173) (lf 5839167571) (lf 3162383) (lf 106113677910173)) (node (lf 15772016811) (lf 1008927827197264028) (lf 1278087) (lf 15772016811))) (node (node (lf 647199) (lf 1144019871287591070) (lf 16040943787) (lf 117659824472116)) (node (lf 7969714099905612644488) (lf 1486246157188972620) (lf 2072701) (lf 138553766936676)) (node (lf 8265006124671624741008) (lf 52232641372183) (lf 3309867) (lf 8265006124671624741008)) (node (lf 12819226795) (lf 140202833862871) (lf 10470227992) (lf 12819226795)))) (node (node (node (lf 873787397950718084) (lf 864788446912544936) (lf 9445746397715736690848) (lf 1597596)) (node (lf 14026940557) (lf 1613893) (lf 1067481769849749676) (lf 1597524)) (node (lf 990878240020267148) (lf 14832738501) (lf 140203773386943) (lf 990878240020267148)) (node (lf 15369412781) (lf 1794139) (lf 3293515) (lf 15369412781))) (node (node (lf 22541666230281) (lf 409622) (lf 7248584772) (lf 11274936360)) (node (lf 99516339658901) (lf 1026932878448541828) (lf 1144045712696787118) (lf 1695828)) (node (lf 1318945) (lf 5436448841) (lf 3195139) (lf 1318945)) (node (lf 26940786663433) (lf 68725987057741) (lf 3342691) (lf 26940786663433))) (node (node (lf 86321394720901) (lf 173727132655668) (lf 128108608430249) (lf 14362706006)) (node (lf 963857191810515078) (lf 43985364615176) (lf 2023651) (lf 15435874388)) (node (lf 123708011454623) (lf 5839151123) (lf 3293455) (lf 123708011454623)) (node (lf 97318390292621) (lf 69825498701915) (lf 12886007872) (lf 97318390292621))) (node (node (lf 1302673) (lf 4362567712) (lf 7315742821) (lf 138550545711156)) (node (lf 7969822190145161560200) (lf 1925325) (lf 68727664771132) (lf 139654889193596)) (node (lf 1400995) (lf 119311441748167) (lf 3195197) (lf 1400995)) (node (lf 1450033) (lf 9371954918371161129118) (lf 105563317338136) (lf 1450033))))) (node (node (node (node (lf 286739) (lf 4362477609) (lf 53332622934096) (lf 10201235480)) (node (lf 1695903) (lf 141300197695665) (lf 8389501005) (lf 13893107776)) (node (lf 14698111123) (lf 1925339) (lf 17181941980) (lf 14698111123)) (node (lf 12148088995) (lf 9076770979996205891734) (lf 3350935) (lf 12148088995))) (node (node (lf 1220741) (lf 3557187603) (lf 6778806307) (lf 14362574934)) (node (lf 369322658980085779) (lf 46734143692805) (lf 7449960495) (lf 16913031292)) (node (lf 6375596059) (lf 1695823) (lf 1148553160883421374) (lf 6375596059)) (node (lf 2751782947) (lf 14832853147) (lf 3260753) (lf 2751782947))) (node (node (lf 9740205143287027277828) (lf 101716973658265) (lf 60480052543526) (lf 125355600674856)) (node (lf 1237015) (lf 1468229559387799623) (lf 7382859856) (lf 15301640271)) (node (lf 53328528744465) (lf 5436416017) (lf 3285391) (lf 53328528744465)) (node (lf 15637881001) (lf 123709890977949) (lf 3285391) (lf 15637881001))) (node (node (lf 112710479093893) (lf 12953575599) (lf 7449960547) (lf 17047060606)) (node (lf 17593863946248) (lf 8560262142083443753096) (lf 17114783959) (lf 138552827412566)) (node (lf 123705863938193) (lf 51132995625029) (lf 3211553) (lf 123705863938193)) (node (lf 1062946280693907596) (lf 69825364451415) (lf 1106004) (lf 1062946280693907596)))) (node (node (node (lf 1335429) (lf 97318524526761) (lf 123710025212065) (lf 126454038577176)) (node (lf 2214731785) (lf 1153027620231119008) (lf 130307900350637) (lf 125357211287616)) (node (lf 121506840682651) (lf 6241787981) (lf 69827243663455) (lf 121506840682651)) (node (lf 12148121769) (lf 123709622509721) (lf 3227975) (lf 12148121769))) (node (node (lf 1237127) (lf 4026966066) (lf 15772475619) (lf 16912711804)) (node (lf 10403111059) (lf 55531042021381) (lf 69826438324327) (lf 13422461000)) (node (lf 12819112095) (lf 909391) (lf 141304224555201) (lf 12819112095)) (node (lf 6912532515) (lf 999920078253867162) (lf 3211615) (lf 6912532515))) (node (node (lf 110511187370117) (lf 105565532782744) (lf 9076870068535266394278) (lf 12081004596)) (node (lf 2080563219) (lf 1646665) (lf 1007715) (lf 16912449615)) (node (lf 10625756950164884619280) (lf 123709085556881) (lf 3211529) (lf 10625756950164884619280)) (node (lf 11611234467) (lf 139103322218653) (lf 3187075) (lf 11611234467))) (node (node (lf 385041) (lf 140200686117023) (lf 15906726115) (lf 12080242740)) (node (lf 119309428007061) (lf 745551) (lf 8389615707) (lf 138553498501216)) (node (lf 123708011454617) (lf 6174711876) (lf 3227943) (lf 123708011454617)) (node (lf 7449468967) (lf 105785658228184424664121374) (lf 15436144742) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 8302034753247350751392) (lf 1409180)) (node (lf 5436088337) (lf 1630403) (lf 130307497500845) (lf 13423370312)) (node (lf 720662262378037388) (lf 7315628109) (lf 8523726942) (lf 720662262378037388)) (node (lf 15369412777) (lf 123159866687640) (lf 3195211) (lf 15369412777))) (node (node (lf 22541666164741) (lf 491573) (lf 59380406698052) (lf 105564391079976)) (node (lf 99516071190675) (lf 125907571875973) (lf 140203773485287) (lf 138551887888456)) (node (lf 12819095703) (lf 1958095) (lf 141304157438144) (lf 12819095703)) (node (lf 127005338443943) (lf 68725718605909) (lf 3342687) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 12752076954) (lf 9076870067985174806694) (lf 1409103)) (node (lf 118207768879251) (lf 43985364631620) (lf 811059) (lf 14362001492)) (node (lf 123705863954589) (lf 6107603027) (lf 3211535) (lf 123705863954589)) (node (lf 15771984035) (lf 1135028616763637916) (lf 11275395112) (lf 15771984035))) (node (node (lf 647215) (lf 1581121) (lf 15772442795) (lf 123157382692916)) (node (lf 7969822190145161576596) (lf 1695949) (lf 68726792364093) (lf 139653278580836)) (node (lf 1335331) (lf 51682885648454) (lf 3211569) (lf 1335331)) (node (lf 16040452267) (lf 140202833862815) (lf 92369177608216) (lf 16040452267)))) (node (node (node (lf 1089541) (lf 864788446912512144) (lf 9445746396616225063072) (lf 13423050824)) (node (lf 11879587985) (lf 46734412161093) (lf 1135037413527748780) (lf 14362894422)) (node (lf 990879889489035404) (lf 15906611405) (lf 1153061708850118878) (lf 990879889489035404)) (node (lf 15369347205) (lf 6376104027) (lf 3342667) (lf 15369347205))) (node (node (lf 40133852274697) (lf 3355754518) (lf 1062977070778040516) (lf 13892911144)) (node (lf 99516071190661) (lf 1630279) (lf 7449976913) (lf 14362001487)) (node (lf 35736342749209) (lf 6510223437) (lf 3219847) (lf 35736342749209)) (node (lf 3221561382) (lf 68725718556749) (lf 3178861) (lf 3221561382))) (node (node (lf 95117487743109) (lf 1423205656265465908) (lf 128108541313192) (lf 15033794656)) (node (lf 1253401) (lf 128107668971721) (lf 2023635) (lf 16912449620)) (node (lf 88521223381137) (lf 14698602707) (lf 3326223) (lf 88521223381137)) (node (lf 11611234445) (lf 53332690034719) (lf 1597575) (lf 11611234445))) (node (node (lf 1433745) (lf 4362469408) (lf 8389501035) (lf 139650057355316)) (node (lf 1269787) (lf 1794255) (lf 68726725247036) (lf 1269787)) (node (lf 1859747) (lf 119311441649815) (lf 3244349) (lf 1859747)) (node (lf 35737416622121) (lf 1843297) (lf 13087473688) (lf 35737416622121))))) (node (node (node (node (lf 141839281831940) (lf 3288670225) (lf 53332622934048) (lf 117657945423896)) (node (lf 1695919) (lf 141300197695649) (lf 68726792429645) (lf 12885590080)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 16980476124) (lf 981871590655615122)) (node (lf 12148121763) (lf 9076798002144061472918) (lf 3178821) (lf 12148121763))) (node (node (lf 13221666949) (lf 417827) (lf 13060772241828668530722) (lf 15033663584)) (node (lf 10134659219) (lf 55530236715013) (lf 8523735143) (lf 17047249022)) (node (lf 6375596055) (lf 663631) (lf 141304359002337) (lf 6375596055)) (node (lf 3154452519) (lf 14967070931) (lf 3342673) (lf 3154452519))) (node (node (lf 9740205152083120300036) (lf 106115288604825) (lf 56631426072614) (lf 126455112319016)) (node (lf 1677910035) (lf 127008023060679) (lf 7382859824) (lf 15302516836)) (node (lf 53330676293657) (lf 6510223377) (lf 3326211) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 139103053766813) (lf 3309935) (lf 8560118009301034123400))) (node (node (lf 112711552966797) (lf 12953575583) (lf 8255299691) (lf 105565196386356)) (node (lf 2147688456) (lf 647245) (lf 16577781975) (lf 139652339056726)) (node (lf 123708011454621) (lf 50583239802948) (lf 3277089) (lf 123708011454621)) (node (lf 1433647) (lf 69825364451359) (lf 14362402902) (lf 1433647)))) (node (node (node (lf 1597573) (lf 106114751783085) (lf 141302345474265) (lf 138548666662936)) (node (lf 3288473609) (lf 1153027620231053472) (lf 139104127639725) (lf 126456722931776)) (node (lf 86322065875085) (lf 7315529805) (lf 69827176546398) (lf 86322065875085)) (node (lf 11611218053) (lf 119311441666201) (lf 3260743) (lf 11611218053))) (node (node (lf 1368199) (lf 4026966066) (lf 15504007331) (lf 17046929534)) (node (lf 14161240211) (lf 11953868503918762827780) (lf 69826438324271) (lf 117661166649416)) (node (lf 10671579287) (lf 1712335) (lf 141304291885280) (lf 10671579287)) (node (lf 6912598055) (lf 1810525) (lf 3244383) (lf 6912598055))) (node (node (lf 110512261111941) (lf 12819194011) (lf 8781695141208057757862) (lf 12886310976)) (node (lf 5838659603) (lf 44535120453701) (lf 1007699) (lf 16913129596)) (node (lf 10625756967207516225552) (lf 123709085524113) (lf 3227913) (lf 10625756967207516225552)) (node (lf 15772000427) (lf 139103053652125) (lf 3219847) (lf 15772000427))) (node (node (lf 647185) (lf 17114325167) (lf 15906726059) (lf 13893009460)) (node (lf 119309428072601) (lf 876623) (lf 8523833451) (lf 139653010145376)) (node (lf 123708011454609) (lf 1761367) (lf 3309863) (lf 123708011454609)) (node (lf 12819243183) (lf 105785658223678075989245982) (lf 16912539772) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 9445746397716005191840) (lf 12080873524)) (node (lf 5436219409) (lf 1728707) (lf 139104127393965) (lf 1597519)) (node (lf 990879889489084564) (lf 14027432133) (lf 141304358953151) (lf 990879889489084564)) (node (lf 15369314437) (lf 119311374549144) (lf 3244363) (lf 15369314437))) (node (node (lf 40133852209157) (lf 12349513876) (lf 7248584802) (lf 13087604776)) (node (lf 99516339626131) (lf 918844288368394372) (lf 140203773452463) (lf 139651399532616)) (node (lf 14966579351) (lf 1712209) (lf 3162371) (lf 14966579351)) (node (lf 783718705347707014) (lf 53332555767885) (lf 3228003) (lf 783718705347707014))) (node (node (lf 110512261243017) (lf 1392794) (lf 128108608659657) (lf 1695916)) (node (lf 711652314142883974) (lf 40136872591368) (lf 679987) (lf 15033172052)) (node (lf 106113677910169) (lf 5704933395) (lf 3244303) (lf 106113677910169)) (node (lf 1053937981860438178) (lf 1826911) (lf 1409159) (lf 1053937981860438178))) (node (node (lf 1216014783430770704) (lf 35738221944865) (lf 1071986469458690218) (lf 125356405981236)) (node (lf 7969822186296669536392) (lf 1679555) (lf 68727664902236) (lf 138553901154406)) (node (lf 6644097059) (lf 51682885648406) (lf 3326257) (lf 6644097059)) (node (lf 16040452263) (lf 140202699612375) (lf 11543969816) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 864788446778294416) (lf 1859683) (lf 1278031)) (node (lf 14027202705) (lf 55530505183301) (lf 1957999) (lf 15033983072)) (node (lf 2214846487) (lf 14832738445) (lf 1153061708850118846) (lf 2214846487)) (node (lf 15369412741) (lf 4501428942933745877018) (lf 3178833) (lf 15369412741))) (node (node (lf 40134926016521) (lf 311318) (lf 1892455) (lf 11274977320)) (node (lf 99516339626117) (lf 56630687899719) (lf 7449976881) (lf 14362992726)) (node (lf 53328528793625) (lf 5436448785) (lf 3227907) (lf 53328528793625)) (node (lf 26391030841352) (lf 12839492374438441861196) (lf 3162479) (lf 26391030841352))) (node (node (lf 95118293082253) (lf 173731159212093) (lf 128108407095464) (lf 15302230116)) (node (lf 18143619768329) (lf 7969930299079227113608) (lf 1859795) (lf 17046683732)) (node (lf 106113677893785) (lf 14430134419) (lf 3227927) (lf 106113677893785)) (node (lf 15906218155) (lf 69825498701911) (lf 13422878792) (lf 15906218155))) (node (node (lf 1695889) (lf 35738154827808) (lf 68726792478821) (lf 13087801408)) (node (lf 10671595675) (lf 1925327) (lf 141304224653533) (lf 10671595675)) (node (lf 11476983971) (lf 9076798002144061571270) (lf 3277117) (lf 11476983971)) (node (lf 3288719401) (lf 53332690051153) (lf 109961363914776) (lf 3288719401))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186e2f786508bfb17442fe45e58bb618da2eec5d90c35174e2f2869a8b9f179c2e745cd8bda17322e5c5d30b9517162f585c48b7f17c42df45bb8baa16ea2dcc5d70b7116de2ef85b6860f178c18345858bc2161214ac03105290b2619882c885970cc416545b38bc616ca162c32905890b0e19482c285830ca416043078bba0c1a00cc019060d003e0078306802f005c183401b8d3e006a328c6a5003517f62fe801a8c6f19fc00d461b8cd2006a2e7c69d00351736351801a8b97186c00d45c58d42006a2dfc6a7003516ee31b801a8b73194400d45b78d2a006a2d9c6990035161634b801a86030c0400d4295852a006a14bc29700350bde17b801a85270a4c00d42998532006a2a3c5850a8d160e2c285828aef16142bb456b8b0a15aa2a8c5850aa10bce2d982f280ef16cc03b45698b6615a2003c5c5000d16962e285a48ab7172c2ad456d8b9615b22afc5cb0abd16362e5858c8b2b173c2ca453b8b9e14ea2bdc5cf0af5154e2e685528b3717342df44278b72109a2adc5b7084d155e2dd842685e7166c17940778ab601da2a9c55300ed150e2ab8076800f150c00345478a8e001a3a5c3350efd0b8e3a582e28efb139c3be44b3865a12ca1f7c32b07dd0fae19583ea87db0cac1f64349864e0d2215bc293056d036e01680da81af00b406b40d9805a036225cc335097106de01781b687f70ccc1fd4363852e0d8a15cc293057112ee19a84ba87f30ccc1fc42c9852a0b22165c2950595016601580588fab07d43ea477786661dda097c02d025d20de1a78088906b129c419c421088920c627382c7089520be1a980cb06ed1ede16387b68ab3156403b482d86ae136229dc53b000d20ae274882290530a8c16b4827898a132c25182070e6120961eb852490470ee427b474785460b5204ec09d0e8d208626a8436903f10dc40ec4d50461206e080825290330734128481787ae144a40ac34f0829204e275847d09ed0c7e18e831f03c9204602b80fa901f13a427b480d84d209423fcc7f90381202e1f483e50e6120261aa83688a7b14f403b4807894e14422a4c2f30a9215aa2b1c56300ed0b3e20282cf06e9201621484e708a9200e24f8454900301dc0a585638aa617342b147ff8a561f9220dc333065e106a1c3c1ab094e11221c0c38109ba0e1a3fec1ab094e111426983688ff7139c16383868ff300cc07947f7875e1e9432d47f5834606ac3ca86608fe7115c21e45598b8a15623f8c347040e13223f7c3af0f611fb6110871e8fd70e9412947e9844208e23f3c05f02290aee14982ba8fcb09a414747e3839e094210cc3a307420dfa108c21904211f861a7841a80a3014405047df899e0d9a3eec35306f11f6e18283d08fb30d0426547d789d213ea3eac47303ad1f4e08081168ee31dc411747d189d2144a3e7c05f02ba047229bc5cd0a6e001a2c4c5cb0b11071e02b81c68f9b0d0426447cb87721e222a7c5cb0a9d1f26271842f09c11f1e08b811507460c7c1e847c5870a0e1c1ae83fa8f871ebc11747c184b21a4a2cec59d05e51efe1d787bd88f2141a3ddc34305b11ee626f84548f6f015c17047b587720da22a0c0c9018e15023d9c34105b51ec611887af89ae0da23d6c3d707111eae065823a857f0afc22347a9842e083c04445558aaa01da3d3c4210885167e03b859f0b9a154a3d2c35306d11e8e1a0840a8b2f165c17947a186a60d9a3cfc2a308751e760a380e08f3710e4269836a8b330a8c1b6454585e615142cc47998082038a395c1590e551e5e1a082d88f2b10a427382c708ae11423c9c4e90ebd1e4621b84cd09f11e3e0d581bc8f1b120427c478b84d2147a3c4c4f70b27133c1b445398a72164c1794787894e0f7c28a4785884210da3c1c209068e132a3c0c4e909f11dfe23584bb03f207d4128477d858e1d4426f84508ef7129c3824779811e023413e477782660ea41fd477586a60dda3b9c4d10a251d861c887608ee3134427d476f894e13123b6c5290a051dae16383888b2b1654179470d84de1c323b4c5270ecf0fcc27285208ecb0ee41b64763839a095a3b0c16101e515262a4859c8e9309943a4475f87be144a3aac25304ae04b43aa475d84de09423adc26b04da02223acc2590c1d1d5e12c86628eab07cc0444753885210f2280c479075e14022c7c5c50b1d1d4616384e707091d3e26784fa8e9b006c3a5c293052a0b823a4c26701111d1e0f7812d0111084610880888e8b09a4129431784d21482171c2e305c20c5c15d474386a60daa3a0c4e507051cfe05a82368e7b124c281473b831a197a39cc245048e199a34dc69b00351cde2f286bb01111cd6293868a8ae317142b847338486091431a473180ee0bcc2aa85cf0b2904be09780ad01ad1cbe23c85028e5b06ac222472b82d60222394c077008e154c2e6854a8e4f03fc129423d888a135411e4725875e13da391c5910abb01dc2a4855c8e43056c0b780888e3f06ac11c471d828e09ea38dc0bb046d1c661b084e08e2f002c00a81a08a83001c03b853b0b9e155229fc0070a8214fa38ac221045d1c4e1c480c504751c4611082308e1f001c179853f0b96165a386c27101111c2e12781e48e1305940aa80888e0f05ec0eb83038606006a29ec5550a7a14ec0d280068e0b06ac222870389aa08e2380c1af0952111237fc0d107c21bf61bb84d70475) (ReplayFast.packedGroup 6 0xcb449b4837864e21121f0c32b07c1202e195880a8837106c41b48598656216247fc61f0e6112a60ff84a883ef115c0fb48b789da23fa428c22910a10e7e278839e8fe710a43f948b1817622da39ac8b10e691a8e21686a2907f195c41f42cb80620b2a260c11d022e018c08085be89431b4c00784c086ab0d541ab85470b22167416084a092f708140de4869884221a24bcc1cf04ad25de247850292bf0d0416a44c18da6006400b85be874f130c26041df80ba002c014802103b2077c12980a106460434083413982720e9c1fd467f84ca095c0bd81d6820b041400a800b060a19fc4af8256922b116448a49758916140a164c03105910d0e1a18149081525ce080811a92e3108415f496f853e0a9c387496d87be1d7c267837492d71ddc1c44969830a064c14b496789d2201a4b2c4810f01258e2e280b70c5125861d7850492bf07cc0eb495d8aaa0f8c28948398902208a260c845098211a2310c6211071256e12c8959840a09e2229c4e708b60b1c229481786a2133c40b83ac92af124c3b6495584861cfa4a9c36b09a610d24a8c341080923b621188ec896f138c25b490f8536243a25bc4b704d6147a4a7c0fb025603da4a6c16302a602220fbc4290f2a07dc4184091811e024426542b1803e0ac24a5c091011a10224a4c1ab08911d3e1dc874f0f69251e0a280e48a7b069c29e413587e60dfc1c0835f01ae04d4290494586a20d9a4a1c3b9080d250626b837889f70ecc27684fa87c30f841ec8730927f12043c2493d926610d249dc2a3121d24e623e89388d4308043508731127313ac27c49378956128c398493586821dba254c4a909911e9e25387a69267133427b493186821022497c38506fe04dc496c0a701ad24ae40384cd088524a6260884509de1442431c27d0a2a1d7c0a081490956128c278873110c6211418a8404856f0adc21e492389de248a493c35306e92496100827c910f11ec443492389e21cc2490c29f05a9247e45c8554923b10b4270450f89e2143a422c3471089246e06587ab09ae0dda48cc4d70d4d0ade01482b690ab081442a491783120674181491588521142489c14104f524460f8817f03ad243e40e8438921b16342cb4723888a110c0d48723058120de20b841d07ea20da485c4d10a21242611382290a75241e27b84eb09da1672482c1ab037d240e1b6887b053a1cc20fbc1f7036d2406151843509a60d9a47fc3b509f523f60cf85b891f7185442385b891f318ac05f88f888cb119426c48f98c5602dc2e648f7823e049c20348f5817e02dc2e948f383da07ac0de48f1884610d2252c1ff094923be05b80bf0b0923b62cb84250a7d23ae1dc87d6911b223439848e99126239e06480e091cb108c43b84a303fe072423448e383fa09e2470c2ad0f35237e1aa836691bb10c423b48db828609fa46cc13f0192039246bc4a30a21235631380b7017e006a469c04105b123461de88cf890a13da466c32706561012465c327065a1312464c425086d231e32a8730918b1b14398476b89ce1daa250c4a108851a9e11c86a70475230e01a81c0894b1294263488b90fa222c460c4830b29167e26384cb03da167c1a448bf893e11da45ec6cf0032003c00b861a8ca31aec32848bb8c9a125c247884a917315ec13048638996218c1a38554877f227c1df48b7816e02fc2fe48b58762101a459c3dd080d22c6294852d0ddd1cd639a8692915f0c9c19684c8861b0c34185836c915b171c25948a7828e229a455c03501cd22a614b829909c1229e193832b08112296189836c91471b44294868291430cf41db8404913f0da4188836a877f15142d583be8b5322542a985590b5216c41f583530e860da418883be913b22541f5486f89ce115c437489b8926141a44cc203028609f244bc13d024e038244ac355073a0da21cfc35507620f6c1cf48938242144a448c563029d223e196832b0a1d218e26584c7067a218a446c4ab0a21222e43e843b05521652442c63d110922260d18802910f120c2cb4885801e006400b85ba9107129c2874881858e115243fc4090982145243ec47b084610da43dc35507620da243cc4c90806145243bc4a308f6131a3f9c2b30fe521d624585068ca3003c32848498d0a212241cc00f1071212e337884a90e7051c3134871889611440fb84ba90df0b1c214879510db112c0fb886b82f206da434c2a30871219e1d883b70b3921961a1833910b1218e251859490c3150c42fc58d058521760d58421088d216e151879a90b30f6c1f1873090af00ec0a280e690ab01040e047b98f720e22429c0e701c200ec2a0485186ae031c052483f801e20fa427c207038121361ab83689097006400b800f0bb9212600c8017001e1792423c0b7046d211619e873090870e041c1803106ba0d7c00c829690830f5c15e8380907f005c00c85b8907b137c1bf483b840a09f241cc019002e172a3bfc0410f2d194600c86508d4f069c0d285408d4b0ca439182c48d47138c25a844a8d43080423e87308d3f15742da469d896a10b423b4697883a146420a42258fc6005a111c223044a14fa33fc67f04a5083e10782170d2d1a6e21184d88d33120432246978e92022407f82548d2b0e9412b44db844208ea227c44f09b6114a33fc105060119a635d81cd039e003c328c0170ba518de0e581cd0b66022200dc5e90035)) (q (ReplayFast.packedGroup 6 0x3960dd80e480171c4400542f583461fa2155c20904f909fe0a4820904fd08762a38590836f13a441c408788fa2232005c66f0cae0634005863c810b12144bf407f890a13f2005c08700fe1a1400589830cdd002e32b800b134101fe32b800b00fe2684337407f8442021c00581b70bc6021403f8657066209a438f8239134a136c36986bf01a213a42898511019e0f941b884a309b2087400e8636843b069404383250a7e151c29e8597040e155c243833f0995002e388800b0cde028c10e86c70d76021c19284811192267c27b8547099a241c1548434801719bc15580870146002c0db832505fa0bfc17a83af09ea0ccc3108999022e066c09d86c711921aec1dc83b5077a267c361853f02c2165c30184a511010cce17e82ff05ea0cca155c087055612043638657046a066c3374333816e1882198c1b704a50aae04381b70f021b4c3a289590d0906de0db82ab0e2219ba155c101137908760cd8656836f0bd417e82ff0c41021e0dc808706660cd436781b70d0a1c4433782ab0d86087436985b30d56180c4df84d1100e1d7c36586bf0ec604bc43583308ec71aac043808504a6095c141817f046e24b419846ab85fa021417f824312aa1c6c08389a10cff19fc129433186620ccc19a87b88b6706dc34287110cde1b3c15585050b66180c2818479137e195c39e88210d8d16ce17e82f5048626e2197c1ab10690aae0db86850d9e0bf417f832f06660bd43b18620836f09d43678087010a1c4433787790da609cc0db85330d86081419286bb107605240a081ef10c612ac25186bf0a0a15544d283af09ae1dcc4848367055621620dbc6bb040a09f409d832f066606dc20a89b70d7e16cc1c886ab0f7a081419284cb098e025419d84ab0946202c289877509e221e22d9c27503720bf417f82f5049a18841288237103600940bd85b2936f26dc1c5860310aa1aaa0dbc2fd05fe0bd40db47798d9e1c444e086c30ef20814192823b047226940d386bf01a220ec0a485590afe098413c4779840a0cc4192833509aa08a40de81c1034606ac365827d0ef2138c0a084550a7a10a400f84390d8d270617e82ff05ea149c28281b7879a18820bfc17f036d26fe4d287ab0d7d26f64d086568c6f18dc12b49bb875e141a4dcc71b07a526de1988333066a0e341c080c5047e068c0d586cb09ce20f641e8454936305242ae49af83ba095a4d5c1ab047d26961988333066a1c7c11c823b0d96068c06287b89343061c0cc85b2826b139409a4881864a214a3dcc4e70f711d8e2968167079a106210ec2690a52148a0bcc99b013a1d8c49f8183043a1c444d084e3085e005424081870ce2199c4d587c906c605e4263879f093e220433549a1830e1c440c189a10c65268e09d827c927f004c0e689a5031224fc10781e508f2061c04f87110f0a19e249fc189013a268c0c1893e9347061c0c4809d135e08144d149a9835625ea4d1c95b135124fe322893f0c8d037e11f80df037d267e156899e934302744cd84810e2213cc0c389b90cf9266e3888189030e19da116c259045921e608f873085a70964475421d839a26940098189013a083c0c381e508f2203413a87110cda19dc338867d13621e041da83bd04b615fc43e854483df21e413e409f8e2219da04ec01303de0734128870d011626940c1880d0ec608744d181e5030e07ec04e809f05a626ca487c0f1117f031426d42d385a622be388866685a722bc0de827904fa1c4433882610afa15fc0d3899b0ab217e4090811f02821dd433a8673079a0e3434b421d830e10c20f7c763039a26940c481ef043a060c0f2847913461bcc37d8649136e10ec26682d2903b14cc28144318e2219ea10ec1cd0026094412b8131134107be40e8763039a26940c486910d261a341288183134607940fd81ef043a027c0c386830d22199c43e890f003226ec21888be9377131c288848309a213c411685450afe097a487c3cf121e0c8a40ec0130ec607344d28189041e07940c389a30cf61bcc40e89b685a7144c102827d037a0704265809511260b4c18584030b3d26e628589b90a62199c407820504fa0ebc265813b0fa20cdc20183d7083219d24dcc4e90cda09d4407878104b61f44288857f073a128c4cf83110a8926964d28818936f07944dac479086d26ce3888632936313dc26684e9086e1bd24d7c68f127e1a324d6c7110cf126ae102863293531e3c33c49a7840a190a3acc27d028e09e43ac85f8934b0734009876300ce017c00c87490e1a10c412b813104e607e40f184769347125c2478018934307bc1078272933f120421d499d8a060c74282499b918606f40e081a5007614fc11486a68f7700fc3dd4999822e046c04c80688fb70bec3ed476382061d8a4cbc20703fe21624cac57f04b5264e132825493230f34282498f86a20da24c6c1d504ad262e08181189313160c12d41d384ca074c12849878206094a1fcc52309ca0fe24c2c0b502c21f4a4c1c25904692606268822c92ff0eec27e497d87e60e3420b45638ac605324a3c1870332186a49bc7730e3d0eb608183ac9253137c21e48cb864e24a224ec03b128d04160088104893300bc018844e843f126417d849c8437086c03e821e90c70f7c43146a184121a82446c88f1119209e4658826874f0c9c1d3459f915e167a2d4c32b0b5121961958864908b) (ReplayFast.packedGroup 6 0x282c37140ed81ba0e4c1b780ed01df12c436d40ed87260dbc06e80ef01da12c42ab867881df12c433c86b312761bc2076c0dd09621b2433c86b30cc2136c3f4889b034e06941d78001868623dc2aa8543142e157c00080d281d703b4075824901de19740cc800b135e006a509c2a90f4227e618a843a90db21b4228496d812a158a323c4e1084b107c21c40eb8492191c21f84250d061a1c07583930d120b342b6c96d058615b42c5496b812627e22b6c3df0ebe13bc27888a10b2903ae07580ed0e8215b42f2800b0c9d15b60cc864e884b191c21f8a130c7e10941b7890d059a0e4a212ca130c820e3c31c864712d610fc31d863f0c8a0a8c21d859908720c541d884cd0846109438185970a2207b42b681b092d7191c4b582489427284c1b783931446191a4d7c101135e0452190c11d0a0e0c840344a25893e068c2274a23887e0b3448686b910c528860cd8658921b25b43af8329058613bc278890d0b160edc2ca4a138c8e09244b58a1312b1287e48482389427037450983930daa1b8416689d78d7a08ac50c820303fa196c4eb8199030e0f8c2e785430aaa028c2af80d3047613544848a1d855a10e250cc27d037a07040a08149034e150c2a788e10089284e07580ef01da0e3c5098a190cb2061c3a085d29433066432c4a138456284c50a818713ae28643a085b694330cac5048a18943704740f1850694331d042e249d78a2a1f4419688f304c215fc41d814113ad285e426853a942b197c32a86531372282421c84cd0a25284e0118199023a0ebc32f8a118b32194a507c35106ce26e632f82a30ca525ae0cd819f0316196c07580ed09ce10a450783d713722844288849f12d61d0414a4a1189d213841af861a9373139c21489b90a22127c4b5837b09c125ae273896b0712201401782969373139c21484d1047213840d189b8941f139c21487730a2a08e424f84e103460dec4024a0987c60f6c15184390b32133421183b7080214442ca827d11e6080c2aa46479412283c364864710c61a3a507c787141128361ef863f0a26134411c896d08821452504c24914121b8c36d838f0d662834378879f0b3211e41d783b90a0e1bda506c19b0cc128265048a0b0d020e3c3444a0b81ba282c1c784b10c81282e25886389413092407580ed059a0e4c50486870e82274c434868c9413037450484b10c7e21a43224a09941212c60d5871f13561c141148773065a12c41f180d30ac2156410181bc92d70d7c4b580b09413066c318474186be1d02441c445099a220a4ffc53313fd281e169861a940b1ad416986ac940702e42f24a01805603da4ffc73d0e9314144ce87490a05279e21689e693fb0eac1b149ed93da02e405989fd0ce2177400589f693fb27ac4be800b0cb127ae05982d313d6027433145578aae1b6a4fdc9c7059f0d4c16787a093db27b431141398eee04e412949ef93de1b524eec0ff13b927e604b840893ef19ec4df88ea916b0f6c45a49f58eee0fec1d0811693e702e4059801a93e30f7c32d49ef8ce60b4c37249ed8c2e0b4c316490782a2241a4f5c99901720b4c2ee49c9866627224f4c40104f5155e37b855711d5279e0e7847693cb025440049e384f209ec101856293c326f432488eb0c7d277e49184d893bb054408a497f878e25fa4edc08d0ac527661e784a093af05242ac48438056210a431c20510c51f9e00881010fce02224eac7870db5274e0c5819f0bc927460c389cf8332006a4e6c0b5017a22a24e5c0b90bb9269e4d3827c92db0f7c493486186522182486c3df0ebe25b43d0840509de13c4161830b1219272631188eb0c59271e1d789c58a6614124e1c9b70c29270603185d2937f1d5c32649bd8c6609643244065879e019408e49b986f624fe4028533127d26de299873c903b122c40e49a5854a0d9a4d0c141080d266605980b90c3525f605980b90ba524fe3a5850286fb0af41be82d9006603c23a0c10101611aae0078019127d18f61f9880b096a0fcc293874107020d74018863d12fa0f2400786aa92ff0f3c007494d8a4e1cf20b4c6a505b1055e0b48157011124fe00b85fc925b080413c490782ba022234ec1cf0d3922063f583ac8d9f184c367863090f31974247875a8eab18a432f83c71336123c3aa486b893e21022a4c5490299210e0298088908308143e64835816617921b8c505133a140c31783710cc904d61c581349017149c28e47c5896a10b422a47c1802200242e647b98d0e096436e4173818a2102095c117023604ac04c81728f530d7c27047798a561d9a09ac2c702691d8e00780170032173a3adc017001e006400d4755802e003c2e2474989160f1c41f472b802e006400785cc8e4300642db470d805a00c41c247098dae0f3431146d38a0a123c1e386508d9f0f1c24788848d971b7439e86588d8f102c1ce83ee82f30404454400b801605e2361c00b127d08460058210813b002c04e46bf80162532007c00b001d005e0058016844b002c11246bb80161ea2355c00b1085083e005820e8033002c00c468580161c32337c00b0eb5195e00587c48c7b002c395463780161c82301c00b0ea9178e00587488113002c04445b380161c222abc6f704b21a3a1b8c3c7091e128219fc067063e009408e43358eae193a199c62d04b21862198c7c10df50c960fa84ba85ff0f1417ec35d0759))) (q (q (ReplayFast.packedGroup 6 0x145207bc0b30202206c12b81cf039604b408a811700ce0f1c00b40eb820225e400b4001800218d407580f6827306ac41940f78d0e037407b868d02720f5c1ef868902d21a3c16786810b320a8c1dc8a290d2104e634386830a261dcc26684ef047208ec50e81a7034a04e406780d10a8e219c4f241398d0e1f4434887730476031449b868f0d1204e43c3868081ef186434380dd01ee0f7c3448741036e06ec170c69111d60cd4432800b140506de1ef86890e8206dc0ddc9d30ccd06de1ef868907ae1fb434782cf06f903de34187d10ee61a4411c823b034e27141d788f713c903b64858238800303ac06e80010c26188c076862d09d20ee43c987d10a22189425883d707b60f8c31582cf0abd03b6000862301da18941ef81b681db03ac00086130c4603741b784b10c5603b431480f707ae0b3c3c3861c81ef144c26789c706d103b64e18001800203dc31f864107be283407689fb121903de00080f701ba06ec17086d50f261b72170c2e305c20f7c37086e5077223ac2cc89d685c7066c4f882e18fa20b8437241bb8002285c00080f701ba06ec17183df0dc20f7c1f1832b1412286410181fd0b6e156432d8561030e066406980a30b9d0b8e28987730a2a133c2778239065a069c1b48a2d10cd0b8628a832d10c506ee0db83df0336196a0dbc515065a06da000c0f7000228aa0dbc5130ee6145426784ef09e208e44e281ed075e10142038367061626c42ce4169884206ac4d580c507020af422340ef85c600a4170400186de03dc07580dd00021ae4077843f09ce06dc36e8a210db205a43e841b781ba0dbc07780eb036e1b64273843f0d7206ec0b4c3d7059e1ab41f183db07ae0dbc31c82390476069c0b480c506860e0c1a883388c73134426a822704522084288843908c625ba19cc3e30472069c0b48339053e2164491869a8b6f08ec11f84d109aa20840d385110872118c189885883771dcc289823b099a031421b813908f21ab428383af12a106de4db8658800303dc07580010b6e03741b784b10c720f5c0dd82cf0dee06dc37841bb86de12c40dd86b5036e1ac20ddc3e306560f5c1b781bb047208fc2688229018a144406983810ac20af43dd88f30ab118e61b784b10fa2144c3b986f70de6133c11d80c502721ad4151836a8b6f1d040cd8151831623f2000c0f701d605442db8000859f0b1c16787fa8b6f03741b784b10e820b2c1638139059f031441e42cb8cc2061c14ac1990b99000600087410ca6061c0cc85b683770cac0d381a502d20b2a000c36f01ba1d04000832b141228540c381990b8900063b98515047208ec19688f3034a271c000415181ba0dbc25880eb02a221bc3a082ce82a30a540a8416988020ffc13e8203037605a2165c3430002155411d890909ae269214ac42909ce1d04270818b033e0a5414b802f127d054606e836f09620b2c359815107ae0e0406a82cf8316067c2e640f781ee18e431d863f0c8218cc1ef8a0d121a144c27787e9059e14540f68867136224c231cc0f70e2219cc33688628adb07b411c4151938e254207bc0f713c203dc12480eb0c72281406e836f096203ac2b689ad09ce0b1c41e80c50ff6195c1eb81510fa203d44f5867a8adb26bc388867b0ada19da31cc0dd06de12c4124881d0dc618e421989f70cf2266c0fb481d8ce2256c36e46e393aa18e626d80c513da273407a40f7849203ac371863f0c66136c3a080c5103a288c31c8631001616ec05c80f68dc70dbc07580dd09621b8c4d684e7058e20f406287fb0ea20f5c26f87730a2a222411c483d89ce08fc11d81a309a21dcc28883d7093e20f209cc7fb02721d4207bc04d01ed1b8e50289ff01ba1b8c4d7c6a9135e1ac2516c9b11075273609d883a8e8302cc3a04971835625c21c9c9cd046d03ae1c980eb0c4d28a64e283af06d90e4e07583930c3126c60a089b0872703ac1c986230c5a13a41dc87930fa2144431283db07c60e3c2afc61d0686200a1c9c0eb072603ac312838f0c2a187431189b70f0e18a21c9c36f07260b342af862281db19043c9864881d703b4075871b144f1c4433a40ed81da18d431f8a290726289c32482d30c6628ae05d86310e82002c0cc85ba944f03b45138a298c7e0b341c78641141a2432513c63f0c722074511c7870c89282e1d78598903b27141e783c7103a22124f2c40713ca101241ac0b9106921960058741033a1792076c0eb0e3603b23a0c0d50e8115b61dc859881db037407686830cce1a1c3f68865059a0e3c2b6868890cb1fa40d381a30fda1a3c26d86870d060e4c340893b0d1a0df434884e90772208c3e8851111ee118c24f8865100a102c15e87bb10010df6343868112761a344db864e81db03b41be838f1416285e35c88630da9282e1c78a0a843b08741614a0b859a10fc06e890d0d7a27bc32d89b7135e1b821bec37d140b1c443384339868623dc35282d705aa06ec19c827d1246100c28949af840a28621bec0ed072603ac4d7837d13ab19ac33d84e907721f44288834307b60f8c401c4e911a221121bec2d3140a1fa40d1893b13da1bcc214837c825b04b4139437d89ce20ec1a0884102760df440149af935e1c4433549af93fe1b8a3c3c9c70b311b8e2998503133a141423c87550aaf0ebc48040ed81da0b341c785570abe2752364c30b06cd157e3c3890c8aaf) (ReplayFast.packedGroup 6 0x223c3e888d10a22128c25582ab112e225439842ab82860aaa33cc8030cf22712495c4e91256144233cc1eb09d2201c288849f0d66185c326867902c2002c45a890d075e0f141e584f7109611e44f3492b925613e24e2c8030bf206342fb480383d60ff440186490d9a081413e89c5027a050c45cc3bf0a22144c25585a8877f13bc27884cf077d200e401895b0c76096427487d711a20ed413c827b11261a82401c8030c921b3410289c704f222e425584c70a221324187886491731924366820504fa09e445c875a938f200c4e2c649040a1b340f583fd04fa27142688239047607040d3811f13b52716102827d0d9a07ac1fe89c50a2125461d787a09197232c289480392a2200c3198631033613a4468863b0d32203c1da85110a26128c255859d0b2a1d6c13e8209112e1572401c95109d220ec2888513028604f444a880292a313a40f589c70c66144c1eb8950938f13a40f583fd040a223c288827d138b12ac44989c393b607024dbc5bd0911121e1de8486935f02f40b4c1690c29269e38c85dc934b1254246884a8eb704f43ad4551808a15441a449a1893611bc38b81069337124441f4721802e003c390498b8792125c284496f891e0f0c31049638a0614144ce848b078620fa4b0c04901412546309893f04e60f141b083ac927f184c318887504e6238c49bc97300ce03aa361c62b0d8619821c1c3830c5924ae25f82788f8321d43e08272923f16cc08c490d8016047408b80630202177247cc10111c6045a3e0c01112191b0e36187c111f206642e6890d8202238c4b988fd822e23ce02f860291c70f141e580ea9197238c13d812113c522d605989ca911313a428847e187221f821d5c4e1020e0eac12b488389c208dc0558025052d16ee2dd887f82f60942139c27310c706340c281930b7109ce3188199030e16ea0f5c1eb0e2219d413987c3888e190a3adc1430aa909ce13a850b03d61c4433a865d0eb609cc376475b84ea142c00081eb0e2219d431381b9001623543e183af0eb6203a411c24d046d1f0e00582750256006c031811d0276269a3adc19b09021ba22f4c09d11a904ae080812b12e602c4033836101d50396072823e83d7142c13a81ea8b4f08dc4238025030e186a0f7c6290cbe002c4b141eb80021c440f781ea870702dc05f861a83d7169c0a38383028e1b340f583b707621f0a23fc47f09ed121e24384f68b4f183c27483b910460b8428886950d3620f21c1c4e907720b8434d83828b270f3c2d343bf877e164a0f7c1ef10c61974139c6270bd2002c4e286e7078e1d6c075827290eb184c318800b016e02fc2dd46c992121a9a0f7c1ef0e2214cc4b084f303d7051c205869b0d2a09f4074827b0d9214440f5891e8d93133c364886589de13c413085830b39218e388867503de051c45a866d067a1f0e13e82090f850bf61e382fc8f0f061445841ef8002182429989610d2a21ec1b4836d099e0d4c28888070f0e181c24f860d05520c4c14e860b03de17fc21485f508b620c20f7c69b040a06f40f784cb03da128c1708836907b12144224833892e21222d3c4910a0d15462a885a68f0f14443c38512903b0f1c4c547c785520db219ec3b7067a102a3e1c92504fa0b8c1f1887e8f0f0f8c4224469884611a2373c3cf0dc3125c28346b18a0e125c24786ab020604640f082568ac713cc04e889b033a0f3c1e380eb0bf914ee29d854d008d0e0e1c185108963151c2da4331862227e2170c4f107b6144a000c0010dde0b8437d86df06620ee4332867d0c5e002c0cc85bf0e821e9437343318df60ee419887c285c3000431780010e2219f433289c5030e0f1c1e7819901d616fa0ddc0b5017a16fa07bc03f0a7900060dd80f70d16000437686c101ba0b8433a8447831a1972170c25909b60b843f4437d894e24aa07bc1bb0002189c32e80f70016063c00d42e184f209ec0f48093023e158a0ddc001088e06ec34386dd06fa0964169c671031a19620ddc44700020b8416981bb13de063432d42d385a612c435889c885a70b4c37042e185c21b8e333818d0c9d0b8634884e90c32208c28983df0d121d0417084810d1912c60c680dd0cf60ee425846e18c2a27dc0c981850e8216e2358c18f0d610b4e16986628d631d040058a06888f000435884f30c46111c32c46b180021ac438886388d67091439f81850abe064c2e546b181ba271c258c7af0d2a1a6c11c84b104751a6e1f189a0870709f420581eb119506ee07483df07061bfc0a481ba8d2b052413e8097081518e639c8667030a1cfc0c985e48b6f13cc04e80f70bb9157e122871a896303a41b484cf036e14442b081ed0ab1111e04e80f7031e174a074c32d06561452000c0010d16190c22384b10dda256c33a86270176197411b800b0332006c08080b101d2045408b806703ba1a541e844b18dda256c33a8627017619742f48199030e006c05787c702ba180a223c0010e2219d4000865d0c4e061c07b89ce820f09440838256872720fc43a865e87070f7c28984d109de13c411c86ff0a2a10240f6883684e70664181407d80fa09ca1bec4e90fae27a42894339894e220a098c131002a0e4a171c84512461442167c5150a2613c442241bb8a2a144c25588a1124506de1a9835701a504c61c9817d02f61384128825706ba041e098810682d3061c2e5412d894e)) (q (ReplayFast.packedGroup 6 0x16cc0bc87c700c10ae640d8251130e0d8c2708475130900361f9800d03ea16cc34f8685043f1c9c04441f584de09440fa8524801b003413785b300c205e608b8193030a05e2030c0bf016e0614454400d87e60bfc12882530a4a07d448880ff08e61f542d9808901a612e4006834d00c21f2420a837b122a087c15c83228137063404d87f7078a0f2c06983f30a3a11c4270835f031a1f1c4b4409b87fa008c3b3809b0b52032c41787ab01c6225c3a188950452089c00f84b107d9026e06e892b0f8e09bc2d9868501360e5c1a7841907e30f5c417865a81371a1413785b3082e1a5c1f8851b069a026c069811d0232217c05f80b7049e23741814767831a1d9c13783f30a3a0bfc3e385b30d0a10641a6809b01a6047423880b712d2138242fc46d08de205605784e08f8f004400480130b710366080881b016209c406c455f926610da1d6c10111c6206c075826f0abd07ce1f883c503e60eb23e0c6130f8218c203fc02300fe1f1c11a867c8f8f01fc01187c712b2192a3e3c07f00461f0e0c686648e3b106420b834f072d1a8642f85968d3f0e2c40a407f846a01fa13cc3b70f8d01fe13c807f0e3a19d203fc2790c2e0fdc03f427984f21c744ac87c284f301fc293899109e609e42828625078613941f98729101501fe03f869f046a19ea34fc07f046a19b448f45cf8202238c47945a98bce002c0cc85cf016e23e440d826f0b6509ee423827280ff01fc34f827981961dd411f827b04f207a409e8143028e16a234fc07f004609ec13c88b7027a050c0a380cb064220bc11f832907da07a434f407f84f609e409e807f0c5a187c48d407f84f209ec0a3807f0dca1bb41f982ff040a198c0c6893e80ff22dc13c827b028604f403f892d12720814350818d118d247e13d82790402247a299c3fd0a65269e194832b124d26861a3840a904b1324204849f104926160c081d70106064c14c497387421412394c99d0a0611ac069457388e607d425c40d3860e034a1fbc5271321034e00b80d2874f18b41e586ec85fb0fdc17e404780ee15cc2ac85b10a86153c073887b074e0fbc0e489310006011a1d3c5590b6221ec07383ef081224c4394801f06d6133c26983a692db0cac4a349638d7a1cc2350c63b0d41251e19488db924e1af2350c07f116e24e435088db0e61229e45386c08b9b173411b4941817e1e942e74059882a02841c58058923f22dc0a1813d123d24ae4c3881b0a3e09441b187d503021382488c4731221247e49c807f0e61246e45b86a100ff0ef403f490d8c2e242e486864c91db223c27486cc918326e41b54439918223b421c48fd8206232a479c011016e25cc47988f8919723f408d41f38206002c2ec84df09ba269c4c3825700c607cc48f40c1801e005c06042d383d6008c302862302c2242c01188cb0c7e09d448d87b905a5246e011892b0db9232e0f580230c0a188c0b088cb12170f3432c800b12fa047447c89c09197008c0f586050c46058435c83fd04ea1b7427488cb0cb21ee433880bb001623e446fc1990ba523061da88de8eaf004400485fc8d6301140e041eb8a1609d400081eb0c0917360c6824c8b77110411f45b787be246a2b1c661001603ac2e6446f88de095a2b0c48f1341157e033891e8a93107c21b432181960c821f5c9470cc50c864a087aa8527032c0a68a25047d06de00588f4805300a414940f7807203da011c023055603a40f583fd013a13cc3ab4177875e1e920a6c90b0f5502be05789fc81a7003c00c88a880fb12043cf4023813a034c0f581770a1616dc13a871102c20c842af83cd02c218cc05d807d130a047401185ba81a707ac2db861302ee1acc30b87e909b6088430a83fd029a082410080d3032218a2069c1a30c26187c069812701a2144c28a8625099a127c25384bf0c5610d422982a30c3905360f5809d0b6e184c30a861f07fa09f40f181910c5221dc0a683fd0a9218ac0f1896d12c611e4264849f0a0e0f241e189e70c4105de2f985b70bea07ac04e83fd0bee158c305818d0bf2088426d87e903461ac4104820102ee049c06885130a2a181c266849f094e12fc306843508a60a8c2ff41778c02034e03b855d0ab215bc2da856107d606dc0d8800502ee034c50989de8d6307ac04e85f30d6217da0a6c06d0956053428884c70aca13c4460496d83c6258c26545b7840a07ac1fe812501d209f40f189c28643185c32683cd0b6e02e448641e3823e224c268823a80fb02ec283811d022e008c0f180ff00fa0c82092c4ab034e03b2091c12502461dcc11d43eb894e0faa2a4c0e9094e201c26484c70a2a13bc278830f012a04842a4435586a60d520efc2f903bd18f6273863c8f6f116c3db42e381d20b8a0efc07b03bd0efe27483be90cb13a4432463d871a18f24b1c32712d9239e39e89628983002c26046cf863a1b3a3dbc38f0f6d1f860b587e0916b0f1c44d47c5817622d20f8c4e30f8905fe0f8817e8d630f3413e813b0d611e1e3c3823687270e4c2c9865e900718a433cc89b0c29027633c809d0d9a200a45cc9090475200e15581eb07fa1d5e45c813d11cd027633c880303d609d430789c70cf61c543ab833302c202744cc88f9031e186a4a8c29b12a1271e4018679138d0fae403851506fa1344278823b06e60faa4e3c18d0cc519e633c89c584b224aa33cc67909d2) (q (ReplayFast.packedGroup 6 0xc401785e1100a126422c84570bce17542ef83e5019e0dcc07b80c105b112560c685d688ff004c004801108e111d6296899088e3008c2e9412d89ce13940e8812d0be1106e1b284d888230d1c10384ca852b0ee414a43f990fa1cc20e8c1d113590ece45083ad908a1452084c10903090ce6148828d042e178a10fc5e3043d0be635f81850396042c0f241d1875a198431582f90dee141c24b848f0e56074434785ed067223f21d6c66105f21bdc31583cf078e06642b142f985f21b0c37542f98db619841dc819b0de20b2e240855e852b12043c441d18cc218ac16581d10506206440d8294850313b41d984f68043008405041d18c56074420d86f705021cac238841085030a0436186eb08361bdc2f6846103a61afc14783ad04d2178c37c808b0fa214441ed83e3107a22341dd880e850307441658281130e094439581cf0cc1074636182f90c5611d440682690e8a07442b980ff07f111d620d86f70df213a4208c6db0d861bac41c8410810f13a41a3808688e30eb44c3441b8a0a140c4ce862b078e1cac2478660882319840cd86f087ef032407081210df90fb61348778875b13a413486f8859718ac42382ca86f70ab429f434d85362514270433981761b6c006860c866b061408c432386461a443e586868647193c38886670d2212040cd868c857f1c0c15f430d89c62472172c335001620d417242ff846a1ec427a881e85cb002c08e811700c604042f242bb908e061c0cc8300857307fc103855881ab0d7c06a8384854314a428242618c6e106a10dc21b0c9d08f601f821d840e06fa10dc48f106507f610381ff0e6107ce275847e83d316242d141d184a215cc28f41c591ea188a0e1c0230c09064e0e7820f03c9061635f81cb132505d6240817482f71254246801682f312fc3c74175930213e20a1c2f9060a126a09ec3530eea0dd4067821c82570ddc1ba80d110c1046e25381ab02220ce40b984488223129c0d5823c81cb138c072410f805a2802072c45f08a1037e0cf818b052d036609384da81a700dc15082da81830cec1a282e281371b9c3698502808f120436c400d808e008c00680998e2219f2023c00d004618bc006802304ea037402386fb0cca002c373819900c216fc2e7812b00ff0f1c0754061817e02dc2df40478046003406e82750cca011c00580610b99011e00585cf033216fa00fc0bf11f50036006807f0136011c09e8143028e09dc439852711ce18a42818479003d011e0068047018209f410082ab0131030604d800d0a4e18544c5850512de140a023c27d0182034c10482011076008c45380e10192032c02340d38136189c060c00d013609d406e85270a0a140c4ce83c30c2a173424780c08137003413a809b028e034c51383f70019034e27980dd07ee19742f485cc8137026c13e82ab040200341fb80998e22229c279807f013219d204dc00d00fe0fdc11584f304ea037404d800b04c215fc2e688ef0bd20aac13e879d040203242ac409b801a0fdc11584f304fa01fc10082090cba195404cc2610afe1564064879c801b01fc13a800d0666185430b809b0c3e01fc309819b113218a447080990452089c069813d04ee14f406f40d3913209f40fe854101c9026e30b818d0c29007e265879f12a60c3400f409991321a9a006c7110019018646a814700c209f200fc59f055a0d2411c89090b410036006801f0cea19ec0a380dd0eb201861dc840b09861e2200fc00d0cf601fc4df81f3003e26f40f9800b0bb20eb42ee801d0cda01fc44c86a712321b24114822706d2227c2a383b509ea167441d84a50eb5007e00585d9075a063c2ee400d84ea0374006801f0016066403084e5031a09342d38847046e006c1dc894080c3007c13a80dd031a208c00f818d0332002c05b88d510ea23bc1c188a910ae0ee40cd85eb11c224641b4401f8cba007c272865b01961e7200fc27501ba018400f882280c31f1c00f818510c6040440d825704de1a1402c87db03ad016608d8099022d007e32e81470f8e008c05f80b70b72229c13e879d01ce21ec0fd808f019200cc00f835109ae138411c818103d2094412b855d0d0a043c08485b501420cdc20480cb07dd007e32e87b50cc50036006801f001606642e787c10b0a186c02c830111520bdc18184e509c61d8c36180cb1355016603f87c1033617ac470889912321a9c1b484f51041007e13a80dd0f8e007c272865b049a211c11b80bf105e16e41eb817b04a2095c28b81110135007e3e380dd00b2007c1e583c500c2034a02cc2751045007e3e380bf016e22a400f817b02fa205412b401f8f8e02fc05b88a904ea03741f981f50b66007c342869f031605f427083511181007e1f981f50b660bfc128825303aa03fc087821b01a602241a68058801b037400684dd09ca063400f83cb078a05d406c886282eb02fc05b81110b72263400c401f83721f1c00f88630202206c08d811701321a1200fc4e50cb6032c3e380dd017e02dc41785b907ae05d404d851704a6094407e80ff03a20c84428808901c61d0c045801f05a214ea04dc4e5013609bc34285b30e39026e27182510a4607540e884b8801b026c0c687c7001a0ebc1e583c5081e10440698061046e06540c98185038a070c15d830305ca040412b8475141e1382030c0bf016e04444c688a8801b1f1c00682b904de) (ReplayFast.packedGroup 6 0x4014444f8002232a226c001110504c6000813082af00040ab421180020842225c0010d7d10fe0008916885f000435d429980020a62180c001060110b6000874c86070004181429780020a5a107c001041d0bde00082f6885300043424425800219ba20cc0010c05105e00085e281130004044440180021c1a1d9c30d015d0e760b387fe83bf00041f987690fc219ba086c00106320c7403180ff021a1aec19f870b0396077c044433b8bfa00342e940d38676034a186c43f0ae5074618681d085270a4c0e8439790da074209ac13503a10e5634e81d0871b18f40e841f183e207421c4c7b703a10e063fd81d086f31dac0e84373896e074218bc83103a10c1e43881d0858f1d4c0e841f783ee07420dac7f303a106ce35181d0834321bc0e841718efa07420b6c75103a104b60da81d0821f06cc0e840f1858e0742072c4b503a1030621781d0815f138c0e8408789ce0742041c45903a1020622d81d080f3115c0e8403d88aa074201bc44f03a100c622681d0805f11440e8402d88960742015c42d03a1004e21481d0802310fc22e4009876a2022000c17100f2020c0408737000200c4016802f0bce002400685d1071a0e041f9847f0be100262ed80090022004c000802f0bce00ac1f685be8057176c00480110026172c000802f0bce00ac3ab83fd0bc20efc23a85ef0fa223a400085e7006200b41eb83810716177c1fe85e1077e144444e85ad0b6216d42b5803d029e156407381ed006e287a01ec5ad0002179c018802d07ae0e041c585df093e22542f0806d007a038c073809505b60a7415282a30b2a24242f584ad047203042f6402b805600b41c6816d048603e2017c0130022002404385e5001a17441b780010b9622c40b08023005e0d8c05783c5022d00be0098009002216fc04385e5001a17442e588b1005600b4000816101e209142ea810f0bbe00c4017812d0bd60a8c4b885ed084a0392096c013002200242f2800d0ba2172c458802b005a00040b080f1048a17544d48013002200242df85ed09c610a4270410f801a004c00480110b9617440158013005a22c43b0408786a60dbc11580010026002400885cb02ce043c3ab80cb105e0de41eb817708ea17bc04385bf0a56105c20c839705ba0b3409687a4810f000400480110026172c115810f0eae032c23a85ef010e01f42f581950f321752043c0010012004400985cb0456043c3ab80cb08ea17bc27488d1105e0f941a9808706f104b6417839d07ae032c009800900220ef404385bf0a56106419b812d098a127c24c85bb03a104b600980090022120418385b8810f05342f084a3094e1a82034c3b91025000600980110012021c2e5812d00260024008801b0bca00042f785d307721a5403485d90f5e08ec11c88f703420db43e382ad060f066c2f541a18bb217bc2f087b506ae14f424a85d480d3004c008800913061792000c0090022004c2e5808700021c443e24001862e004c00480110b96175c000818d02e10006000813b00260dca000c087005600b4078800100d209140b840698026004400485e500f200c401785d5071206842c98069023a0f1c18381f1135207421c4c031005e1b9c4d485ed03e20c1c1e38a1a862f002400880130b96021c096c711021f057c0158013005a17643e2824301e1030e1218236810f004c00480110036020c04080790eae021c26b80c30e6e00341b487b50bb60ebc18b85ee8187021c2688513010201e4041873700260024008801b010e08842ec822709ae1d5c2f0849506d2175420088ab024a214a043c17100260024008801b0ba604b408785e7006200b406185ef0772250c20583d7010e16fc272898f0711021e1dc880f07b60f8c1878086862f004c00480110961030e00980090022006c3ab85d3001a176c0618399025a043c2f384b9062e0ebc1db83b10a0e0a842f8874b072a10241a383b3019208ea1cac02f07fe1314265876f0946265c2f684530ba90c5e00980090022006c3ab85d3001a176c0618399025a043c2f3840708160f5c18b85f1068e0cf41ca431789ca14a418b439587ae0f6c1f18845059a179c2f0802d072912e600685db059a179c2f0802d08f2141c3b683af0be2101c20583e307ae0d1c25e8395892a0da42ea835109a61dac39181d0825b030c1cc87110bb2004c3ab80090022006c0a2810f0bce00bc2f085d3092a175438f85ed0f2a17ac47086a6821f030c1b78394818712e40968013021e00240088081006200b406184d90bce0e0425f85cb09ca23d42f8877707f60da41d08816897f00c40098009002212fc49744d98026002400887a511ea172a061c10f0012004406144b9825a004c004801100360204018802d0972179c1c083d7080e04ec2e584d909ca27d226cc031002600240168011070a12fe4c785d28973020c04080790e6e1e94096c0130012004400d810f0eae04b42f383af0ba600341dc882f0bb617bc1ef84b18a0a14a42df412d806200b41c083d7075e004c00480110036174c00683b90bb617bc258812d0e1912c60408031005a137415086568937032409f80e0821f043c0b8c7110bb1043e0098011001200ac016810f048603e40af85ca821f08ac0098011001200ac016810f01e61f142e5410f810201e409d8171002608ac3e2810f048a0dce2ea8011001220ec2f240c1824e))))) (q (q (q (ReplayFast.packedGroup 6 0x106639f8199030e16fa203c1bd10fa21ec13c849b03f9087601d821c87bb238443e81a7034a13ac20c8547027e110c203833d07ba1152275c357113e21ec24d83fc89cf05841c883ec89c70f1c4ec44dd8c22003436f433f80161a4c20b805f04ca112c133842f00c2093c08081030b7e0cfc250406180160454030809889ab12044a944b9890224f223fc4c10cc910963dc817483d310ec0f484ca87ab0594044428b88fe19620adc26904820a2c146815b04210c6e18d83d482df056c0b7842f084a0a2a258c08701e2086223fc4b909621b7c0cd804708fe203a25cc6dd0136188a25ac3c30a0912c625883b304d21a1c25a86228767148412883b30a4512c625c868709aa094c258862288ff188c1d7847e89b3056c0b780888973136436e89730971136626a874507ae1f4436f44d5830e066425fc5d30202188a25cc6dd0a0626742478650896b12d408086590016237a25bc47f0cb112d632c84b1940a002c47a84b101ba0b4c36f842900be057408a44b184ea1732256c167051d1266272839d0a41125619c828b02de105a23fc00b11ea11bc49b88de88eb002c08b811d02022702237c10300b111a61d483f288bb163c2d8445b88de19fa22cc671071a0f1432c800b01d6237a1fcc08d082501be03783f8857301bc15c445780de221a0fec06f03f910e6037843888ab01bc38740f780de03da1dfc06f077d114e0378864889f01bc491444980de26c2223c06f10010d560378354888701bc433441d80de257220cc06f0a7910560378902882701bc448440f80de1a9a206c06f11150ff6037873085e701bc179432d80de14e2195c06f0a890ca60378594864f01bc2ce42ef80de1572176c06f0ab10b9e037855480ef01bc03b42df80de154a15dc06f0b2d0ace0378542855f01bc429420f845e142200cc849002e0064007847083670d3c16f413580be105a074c083017601d405b80bf00161792041c0bb00ea003405f80b7001617f203ac5f7001a193a039c1950e7501be04182ef05da0b9c03a807300de0cb419483fd118a2524041820f081e19b2041c08307fa1b12041c0e90d52020c206866c81d303a419582ef00de01d403982e705da0abc4b180f1010e1ae403c80e90d9a0cb419381b3057613141c5839d08f20dfc494835d056604d2207c1950c750ff607486cd065a0c9c1fe440d833619521fec48109890cae47686d0855f269c35c40e9855e03a433642af86561a0c1968327055e18ec0c68654865709d417682e700e601bc19583fd075a228a1fec2ef05da0b9c03a807300de0cb419384c508f214241d788cd061623fa06ac38f01a90fee1fe852e87330ff41cc43d387fa0f4a1e8c3fd07a10fd61fe853487e70ff41fd401b882a006a1f6c41d003505ae0b5801a82df05bc00d415582aa006a0acc1590035056e0ad801a878b0f1400d43c38786006a1e6c41300350e2e1c5801a87230e4400d434f869e006a1e5c40d00350f261fa801a873b0fcc00d438d8796006a1b9c3c900350d2e1a5801a82c3058400d416582ca006a185c3cd00350a6e207801a84c3149c00d42318a56006a0b3c167003508be296801a83f312440da41358032005c007858481d303a400d832b065a0c9c20287bf098903a6074813483bf021c078802e826b1ae41958329026a236c04186a90d721a0c00686010da2149c1f987690fc210a209ac0830d521ae43688527041e0cac1b981df026a251a0efc6b90da2149c1c881df04c205dc35e408386520c9c041829b05a9020e35c8329064e020c3a386c4810707e431d820f0106004c1968327087a11e426241f986520c9c46986010d7225b40fc801b045e08c436682bb87722332118c32b065a0c9c42084c5080a228c280422f911e134411841f9865a0c9c11781f900461a0c262852d0e5d07e610780870da20fcc3b4880b03f222fc1c6422f91da1b441f682bb0d05083e35c822f0036083c21086c5119a0ebc1dc86cd11361952117c30b0da2083c21086c509aa0e743418655045e09644a686cc873b0ca4196844906161b440d586550c76084c1ce861e8617083c266888e85770cb419382af840a1322107c329065a110a0e4c48f0729041e00686dc80ff10a4292401b8dae006c345800d0c120724377865d00fe0ebc083862680ff083c37482cb00fd083e00d868b0cba01fc0cd82ae8037189c0e486ef0cba09a440c881b0036066451341d983b2083a0e4ca270cba01fc27486d70576190c46880230d8208ac0cd86e9024a12043c6880f1192096c1da857f0ae215140e484a308d1083610a820d01110aee2238a2680b3016420c8116855f19d412c877083d30c2c15781e90691071e12381c683d7004c27041db841e10bc0ed80ff066901fe31382bb0cba07ac37683cf00fd0aee32e871113a219d20f5c6ed0e2219d40f5868b0cba113c22a862708a60aea22ac6ed10f2141a229c5050506261a227c6ed089e125c32e444f8a0e1bb20f5c7110cea1bb432e81870dae003430481eb0dde066400d86270dce01fc08340d581e203521a2c41704a504261a286a4820f002c4f987cf089e10a407f82510396022200ac015039a002c08340018002042219cc0010671087e000821e85f3000417c433580020cd20c9c00103250aee00082ba81bf000406f418580020612228c001120d098600082608053) (ReplayFast.packedGroup 6 0x1d40a8864c82d702ec30a407580ea00440a1831d073619640fe847900461994110861505fa196c1a986ff098e132c100856d106d01d632c827502d601d2100c46708c9050e32f887d0cb209d403a814302d708141e086308287050c18481fd002211e43c18659098e05ac326822103e215b411a41f1828209f20b5c01108f2131c0a1830903fa1e0c32c802304ea01d43598631037a06ac0f684b30b82172419482ef089205aa0a1c65f0022050c32c81fd08f2008c332883f08c211ac23682b70402196c0f881a30f3e194c18b808112f618c2100c7830dfe0c443ec82a304021e8417784428623254c1a9878305520ab409589250402131c26581ed080608e4113813c82570f8409542b7802211e43c2423590f60ff20f8c1f1057a03c432989b912bd07f632c802303fa1992104c4b50639080e18586148023004428341d1811608240a4834708522092008c6590fde00420d7c701035e1c0a04ac8f704750046008865904ea01d432686b30a0e18c404a89a90cb209d403a86b30c6208140de82750cb201d435980230cca068c30a83cf0e2e0f1c41f81f103a203c41b140958cb2141c1d7861504ea01d43d280950e82196a008c6590046199413a80750ca6080c32f85030a0e09841d786150b260f1c41f842b056e08d432686b30022263c0e8423588c21e8c0a08343068208d426487e903da105211ac2770e29080e32c8a0b0a0d07f6099861482b7032409183e3025104ce185820281eb196401a8663045e14a449d86650cbe000c32d83930a0e0d7423c89350026021c27040e9826611a2071c0bb018502560a88374805b02bc01640738cb200d611a87cb006a0254039837501c61994274822b04ea08d4407825b077a0ed42be857f032a0cac32f842309aa0dec20d40e38462056a039c073014b1c543264073846a00d43c88072812b00d411a84f300ea18543c48161075e029438a84f90c9a133c074824506d60c4404a89b8814b01d432786b3137d025632686150fa6054201ac631046a02942fb8075001a03d449c84a50e22096c2bf8579012a0324071823b006a089c1148536812b0ae417684cb0122025407340f5846a1e241dc83bd00120bcc2c08711001a096c3c0866504d208c41d9849907e1029611a86310f1218541dc83bd075e0024279816106b6197c3cf899f09aa207c464865306ca0e4443e82bb08aa0dec17985c70576163430a864d0176194c08b80fd01fe029406280cd019e03d407981fd0582090c42184c710ba193c0f3809d09650d6e11a8789077218540b083af06b60dd21bbc3d700350d6e1fb8614846b0d6c2fb848108fa121432f83770c62002411a864d07be0ebc1dc861502c20fde0a880bb0fa50f7e3d2836906da196c26b835704721fd40d28653054a11521e0c6b306e90e16114882c86f7135c113822906f60daa1adc47d00120e141e084e906b60aec2c68481024a197c1ef85110cb606e425384bd058a0684469865287bf003400180cb07ee064a1e0c6650902197c11a80dd00ea19343a28615020205421c2c63106ef120403983758e2219321adc3bd114908d611a84f50f610d661c2835d07e50cfe01280a70b710c4e1178504861f0c4c18782da866b02040874137826e0fca18ec48b13350c5601584768407098428241df883219920c2c0230c5d05ae1d888b282b30c4c18782d4829f05ac0ac8088822302cc40d842904de09c40ae87e6821f030408781de81a7080c2f980cb01a6136c30b40d3840617cc069800d0c45034e10185f301a618b4274822b0006044427c880f04b615fc2c08569029e0614314414f8196065430980e301c20fdc01d814e830b032c21b833109a6108c19583e506ed044606584e909021214314819501c60614309803b00820d641f28125022204aa155c481029b18a40cd861481a7000c0698619045e14141d787a50e11034e10185f301960c840a6823f0dfa11040f683e907ca0aac173884510c2034c45c420384061c4430b82430e7e26bc11b43118722204217cc989064d080e06e82d30c31076e117867906e60f0c4ba862083630d6c067837681ef0ee433840d1865616ac1e0840480d71acc3c385f2800716dc1ef86fd0ebe14543b980d1019e133c27884ef04720dd40f68441106e101403582df00ee04ac227854b0ade0c4416d80f70086000c0d8406b87be1d7c278851509de1bf40688773047207b42678375088220dc202879300d6076c4a582db06220cac19684cb0b5616f41e082a3091101ae03583df0ebe076c26784f109de0dd441b82c3080a162c19483150995076e1ef896a83b3080c482419381c20fe4071418581960fdc07080e3011a21142884135865616c2000c665000218ba089c1a5047101860f988c909ee133421a8a1d05521152000c00b00020bec18280eb0b7e018c0c9848d091e1bd437d8061021b0ebc16540618016000417d830501d616fc0318193091e1bec24686f5004a130436f829502cd0006030810d0002044c2508103066a017c1a241138016019c08c8101004a16fa086c06103b6002c260818502ce0be408081030b7e12840ce84970dea1bec14a86de80c304340c281d9063a12841d183a100c2220409a811480c304340c2811300c1076613a833f021a09540ee81d8821b040c08684a083b3076417c8060821b002c080810d0b7d)) (q (ReplayFast.packedGroup 6 0x3b2074c0f1010e094c128812f01d20de426f831708e60c1a066c1b9038617ec28581fd0096021c0788605019a094c128812f01d205fc1bc84df01fa00f2066c125082e022c0668331067a062422340cd85c2049417183e30246078c2898773025213342778113019a287422a40ef865e07f40018275011f108425387a70e0203bc16085910b1a15dc22b84c5098e0d1c105404383fa09d42ff834100860cbc2538421126a03bc264870108f211ec24183290aea082c04989bb0815010e0fe85ff0682000c2198275008606e4092845f011e0f8c0f18408811f0d0404780f505d611ec41340f58682087c068c3410f76081c0c884ca811f0ba417880ef046a127c3dd823d057a068c01b404383fa0d0400184f305c2099c26684ef0086143404782d5086a03d4162408f853e0a8c0684043898a132422b858d0a9e0b1416a82d9054e023c021426783fa0b841a080030a2614441f184ab04ce0b5416d82c50d4a03d4048426785461812131c40b088e0234427425d875e06b211ac2ed10b2159c0a58930843f1a941778921064d07f60fe8261045e1844109c1c30bf507f6282820303f908262478010840725dc00841fd87860dcc355418d831a00420ccc1990021075640d82710fcd074e15487df090d071e24b8010830f061c00841ad913600420cbc2d905620b520c8c2c50d4a162c01f830f065106261f188f70246078c094417d92ae00420bbc3c5027105ce45a801082e3066c008416b831200420adc00d0c150306060829882a30644008414985ee0c041e8413982720dcc1d34139917a0c2c31041358776233a004c009026a227209bc7e3002104b600685f882130104414810905b5018627b84ed00c1046e1dc884d05020182087c7a30d5d0416109801081eb163422b40ef87b6143a071c14102920b9a052c30b113501ce0aa83d480b710fc008404f89260042025c6110006181a012c0030da9007e0018672802319640398615003e0c2c008864f045e142423c82090cbe00943cf8652803f0094329805b01ba01cc27986150096004432787110c9a098c2be858d073208d407185290cb619941a0804f0cbe007c120863111a6046c162405b80b601cc30a80250ca6004432785f702be029432c8529045e07f4332864d01de07ec14482470c62049407a8207075e1e8c0f1844681df01cc008864f0bee029411780250ca619641a081fd0c9a132c23c87ef0a0d029601280730c2a196432987490cbe26e44a984791416142202dc073040601cc30a80110c9e013c32f874905060dd400fc615046e062c00f404f8cb201cc30a87110c9a029402740258cb2009402d40e787b204f2071c0110c9e080c00186650a520ada01ac241046d0096012865b0022193c32c8203000619940bb82a0804b00941c5838f0cb217dc01a86630e22193430a8235014a197c0ca8025071619641c785f70e22185401a8663046a0b341b780110096098c2be858d0582029432f864f0a521994318838703410296008864f006a198c29486650096098c2bf887b04f20cac22988d6804b196402d8615004a0dd4027c0110c9e08d407185f6804b004432780250cca14a40394025814a009402786310e22193407385f70cb2046c0d0865f080e068c1ee8171018a1272073c0110c9e255431880110c9e090c0a8865f065e021c078839709be03040b6833f046d013e012850b014a039c08780ef0b72065c02740ef81e2021c1af810502da04dc1bf404f821e03c42dc804f01dd0096012808101cf129c40384d106fa08ec0b98514804b142c05283fb09e60dbc166804b002218c409681250a1601e40788087014a0fec008864f01ce0a0c133841704ca022c01284db018a0d641c0402589e6012c008864d04ba08dc2bf8717004a0bb42dc840103c6056c0be83ab0e3617da096c7ed04ba15f42c682c1070d039e05280f104a2094c07480e701fb11cc19240e7810e0dfc26f803d02fe0942052c0110c9e08bc039407b825a071a025c0a50cb2012c02dc0350cc5012e32c80110c9e05ac10182fd0a52199402d83b70762012c03d80d7108a0eb41ff84c481af04fc0ad404b80961ef203dc1450122039a02dc04b062219640b5820305fa004432785290cca0374283845b08f203f409780e9073e016c0a289a080b7000c32d879f04f20db41b4849b0ca60ab41a884d3108a0de422281ad06a9012e188865902d6080c17e8615078e13fc1d784330022193c29486650006196c06e83cf107e074c10f807b07e6012c02d81390c62090413d405b810e00ac4c784e08097004432781d3043e01ec22585290cca127c25380870056138423b87a906a2075406b8367089a16e44dc82850096016c18b838105ba0282188c2fd0022193c29486650cbe18542c983110a0e0ebc1e3883f0856080c001865b0cb2065431887fd010e1ea40a843118022193c30a865f063a040c22d42fd82d60ade30a8235840619643a4865f0a0a0ebc1e383cf107e28443a4865f0a0611b4235847905fa0adc11a42fd8e921e1432f42b78196196c04380f1062e00f404081a3080e18c2101c0110c9e08bc1018504846b208411d42098022193c11782090a0505ae2fb816b0bee0044061864e83fb0044327895502a2197c4dc879a8287129c396407587da146400d4011802201ce0398662802300440a1831d020a) (q (ReplayFast.packedGroup 6 0x44e0bf8476821b0f1c01640f982ee00b2076c1030059039e083869081bf008c4e286dc81b718d4006863e81a702ec01640d180061902060c5050786086c28140a581b2078c49840998b860acc25987f08003000404c4097856a0e22049c00b0059020e1c7808701a10186030802c80ff05840164061819a14cc052400182e2000200ac0a5005900063e1864b0dea018435b8001002a1a4c36f82a30126184402083710f6608ba00ac4dd0f86192c00080610d6e1bd436f820500fe020c3cf84790a0e0a6c00a40838e5e155c282407f84ea1f64299872e80031b7c37a86fb00021a4c03086b7001a0a8c308876500fe0ebc01680bb02c211fa03fc6f50df6018435b82a30971018603080de80eb059c01640618f86192c37a82750dbe00343088205005a020c03086fb0a621204265810d066e1204006861109ce11fc03481f1050204ec492883680c3079403085070a0a11e41048533099612841c88161066e045c1d4801a80c30c2c27185330405005603081990f86192c1e18015094206ec2df820b040602b41e687f880c30dcc11e405384ea091c3998632809709fc1fe402d8c461c44016804b013a185c316814d09d223442408965107213dc12d83b50afe169419588f1094621dc15184c5012e0d22025c02d0c5a014c31484810f96012a029c71102e2185a025c62f0182186400685f30e22185c02582450c26081407680af005a18b424084c7093e014c11483570ada080425985c900c20f5c0b781b10c49018603f808b04fa08ec08f82ee80a700b431682050902131c24f84cb133e232407680af00c214fc1de85a303060d24069808b00fd012e38880c10c32185c0b88629052e00342f9802d0c5a12043cf861d072203b405782051192267c26384cb093e0cdc06981f50a4a01fc0a7827100a601d407c804b0322036a069c02d0c5a03b41eb816f027a1892060c71101da02bc30b802d0c5a203409780c102e20aac08d8628818309a411884d90a4203043f240d18102015c19a80d5085903061e481dc805b00b4149407781ce1152016c077053206e427980ed005a1414397899d02720ebc1e9890107460e8430e87a506d2189426b808701e21c4a016c29900ee03b4068802d059a034c30c8533001a081405785f303a20304312835310fa06f450981a70255030606a819904f603040e183aa81a7034414c807701da14a431780d30c4a021c08985f3080e215c1ee4113848604c2016c0d1053201dc21981b901da187422f82a306820b6c16a8041057a17cc0cc802d0c3225540b4402d84ea2104299849f015e00b426f864681a308bc13081850c3101de3148077053206e4076862f01a618940d0861d004618640ed825d024a008c43d81890f46025410380d109461f3204ac6a50efe111a03bc62901da004c14c850b015e013c066880302fa09841d786190d2a05c430b8221012a01dc30e8079069a0b1a03bc20510821f64089846300ee22b214cc293052f063430940ed853203b430c800d0be60a5c149429f825e094214cc0ed0c3226a43094297848a01aa0cac261019904e631685050a0626741e1813912ea15820b7c3d7073a1f4431740ed832a18b44b3862f01da065431683b90e22185c155878881db1c4430b816f0482090c3098705093e09a407689aa82df08c40b782168517142c1fd4195851603340ca86130a521dec317419585160654149c7110c2d0a2e14585290c5e129c3828629051614a4317822f04ea000c434808e851718a4397878482f31c140bc8784820f041c30742858bfe0034356427b84f609cc11b82f706060c0414b82990486179400c85bf09c226a4057427b8176172a0adc15b0db1099e0b8818d0c89056e0ad868c83ab06642e2410985460422008c1d5002109964d28010814b0294008416f82de0042088c111002106de0db8010847b1b840084235892a0042112c475002107260e48010802b0054008420d841a004210fc3950021085e19c801082f705ec00842158b9a004204dc09b0021082e4bc801083cb1b9c00840eb81d60042005c00b00210786334801083bf089400841dd885e00420ebc31f0021073e3e7801080bb017400841cd83c200420e5c1dd0021018e03180108387073400841b383ca0042033c067002106760ce8010833f0854008419b842e00420c8c0f109620c6c0d9418f8a921c620c5c3c708dd060e151843883030c8415e82928287060c008405f80be0042097c1cb0021044e0f687e881fb063c00840f5865a26da077c4ef11ad024e12181de811b111c0468093037d03b600882310a460e741e4842f095a17cc065862481d30044217828e81bf000434940cd8e7a0042025c0f9014e03ea021c28b0ce100de3638408805f073c008402b83fa00ac01b802f09221db4308804b019a107c0098195008503363d4818b033e17f2017c02b0d5600ac01b842b03fa122c3b6804b0f52037c270402b83fa00ac150802f0c22182c025835d09c206540f5841f0087050c2fa402b874a0e8c18287eb09c21d1412b8265030218440eb819b0056182a017c2a1005d00de30580370a5200ba01bc7290f1600be308802b80860b340e185fb01de142c0fe80cd009617d404081c30bf6142c07480f1010e142c132802f09be00ac25d8037034608fc11c80c50f5a1dca017c0f1010e00bc18b81a3093e) (ReplayFast.packedGroup 6 0x2ea05ec0b90166052205dc1c302910256148828d012a077204fc0e503b90026004809e805b03b40af802d082e073412a400981fe061c11b81990b8a02ec34680090de604040b4828304a502d602e83410f460a74202814507c20182004c0090c16030c05e80b5030e1712061c0090c1602ec061868c8013047c00480bb0d1a01cc0ad411f82b602ec346807301761a3408f82410c8a13a406b888905c204d442b8844818f0ff422a80c7093905ae075825100020c34033415b84a604040c381d4825302bc04d81dd011204cc14740098db202ec346811f04821914274812901960022094c12501c1048e4498123025208fc07783e7034a1152070c19311260382004c4e911a203243e880ef0011047e11b80ff817e07ba05dc2750176056a04dc09b01fd02be057829e8177066404985c5016a099c102810104a6095c0e589a3023d00be05d802e82d3140c282899d0ea903fe07f825282cf017c044412b82560002089c00d0061017602087b2807b019c05d81130079008602e83190041059603180b90235025e04b808282c7002c38a41578202094a03dc07b02ad058602f8063082e21fc30d81010689021604a80850111057e02f802c81831a4439a80c082bb054c02f811a82ab04042f2414f8216053a046c12101190286080820a809b013405c80fa80ab01541a7805f0141054e05f80b70bc9053e0868848823302e405985e4805b0464016414d82aa00b20a3c165005904f6185802c82770e340164139878a00b209bc1530059017e02f802c80c7018c01640b9817200b205fc0bf005904ce0b1802c823b0574016411182be00b2059c0b3005902de05b802c82170f3c01640ff81fe00b2083c10b00590406080802c8207142c29940018a420002075c523000103961e4800081ab08c400040bb81ca0002057c26f0001026e1388000812b09b4000408584d60002039c269000101c6294800080cf02bc000406589ca0002030c095082501661de81d280930b94199403b87860c4a011c08701a90046011801080630044343401986de0b22005c22b0092002c008800d003a07f2005c049005a08ac06e803100be0574005881d00320bec075830305a602e4000805900c10066016803102ba017c024881d04ea00ec00c4059803a0c2a01dc22b005a012400e81328063037401d8031026d00ee016804904ea00ec08180ff011204ec00cc00103ca006201dc0dd0075012601682590456002c03289990092019c039807100b101ce005810101fa186a033c22b137a09641028049005a0194005899900e611bc45e806713460472039c22b04b201240168071803a05da024c02d0016096417d830501d6186c03280fd00e205744cc8049045609d4124890e80e3019409b80dd0061019612c8106803b1c4400e40618276073c030401d805a0074008800d0bf20b4c000800b02221772030c08908521c9a01dc25300630b4c2148000803b007433d8011001a17e405c82d3000204ec228890b12fe072407e89a90c650076008800d00620964016800b00c217740328069003a0a04240803a80c30ee403040658062096400883b903a600ee0ce8676803b00c40168011001a09642fc800b0f8a0ee419380610bba018c4ee801d00c61a5422482ef081609f434d833703f6000409d845112c2022200ec01107720ca42d6854d00e2079c492801d00761012030c5f9005a1d04025c7a50ce500ee1dc80230f4a0fba00ec03104ee00b4008800d04b217e400587c508a20ee434a84f3066e100c3e880010222177400e806313ba02244b0819f137a0d0435840318e9e00460188a21002100c60088671005a00c4005819d02e6164c07585d2806300ec01881af04ea1b743dc8085127213ec489804a80770184008803b000204e400880730e2901860308010806300440308065002200ec0008031033a05ac2e9817b036a087c328403180760004057801100261c6404d863f040a019403c8031093e131c23c82c702d600a2018c0af05ea00c2032c03b0002004403280bb0273065436e40bb813618fc008807312b1026e0a8801080cb004403281510c7d019613a86ad10d6026c1fa806500760004008802d02e60724328409b81360042032c309040a01940de409b8086256c36540658022004c01d8001015e10cc0d1803d057a0d0442087d9032e07b423185870b3612ca008c6d904ea0044302809b005a019436e84250ce2010c05d83f502c2116411240658c7e0814302803b0002044400585d312fa062c09d845100ca04e209dc12f0eb904e6328878f0391026e0088605007600040168143022203f42e9401180221b7404d803b01bf0004099802c81371c4433881471076063431f40118db2011c2798131008609d41fa867100220944016898703c20e3425b4011826219c401d8001085209bc045802d096e06dc0058165075e004427b85d309a203f400e840f0c7d01ce12c8061944219c201dc03b09e6142c13a853101be010a01dc02d0dba01cc01d863f06160182039c6dd0a1609d40168533013501860a180fd08e200b40808257025e072c0398118805f00bc18a403b80c2142c01686d905a61b7413a820510aa0704461809b007614cc38487bd03d1018628586dd04ea0182098c22d04b213443c6412b873a000208fc24f022b0454016411b823a00b208bc1170059)))) (q (q (ReplayFast.packedGroup 6 0x216c005801700060024008808f0c6619cc010866a805701440058011002e00ac011c103004500ae03380510012005c01588e104f221ec048805901470694113823881230444051835706d20ebc0b280930bba020e121806f81a608da015c017001600242fc8003065e00ac043860680cf002400b800b10f609e4023801110fa1e6c15d8327055a088c2c1825f04650146023800b00221a4430781110e220142031c1330229011e00584e9002e20e4004403b882e1f441a78376802f005c0188075001600ec36e8047101e0ebc38880578ce2024c0e2811b022e018c25f403b810200c200bc00b00de005c03f803b00160044348813d00ad005e033800b0076084c0dc8011002d00ee01d800b00df13a40048067090e0044240878d101e23241da881f132a002c004857111ca0caa01dc71100ea00ec04080518cf6058406980b8807701d403381b9007619ec125822f042d00ee048808100de0024028879f007501be033800900de00ec028c00b00ce04943bd801100a20efc07040518012031406480cb00a21b940b6835f07d501be151804105b6130c0e040578126046402b40678016019c00888af001201bc240800b101e0ef41da84e90f1a0044388808280df019c03780af027a1ec405b40af8f6219ea037c3af016e01bc05740b780ea19ec107802d117502be40f800880df1c4403740678016019c008818d0c69019e00580110456019c27480090f1a120440783b5077a020e12d80090afe21f4195406780ce020609e831280cf192401a8143070500ee35a8067045e00ec1b982030e4101be23c820f0cf5019e18986b480b3002c077845480af046c08b806302a901260858066804f0224097825480431ce41c4838f0106009c02b400f80de04fc157400b8016002402c800f009202042798020810302dc05f82950126174a010c02101fd01f6039887e80f7041c12a404980120164005800f04ea01ec07b8481009219c203dc00900b201c6240881e80b3003c005805900e2024c07f83830043066c099802080df215c13c887b00dd01de0c6864880e3003c006c071001901662188059001d019e086865080b301c4101899d0a0a0434388884a80af015c04080fb129e084403d404d80e60a22007c04d001e002c0c6801c809b003c38886e2801f003c31a800b0012016400e804d0a0e04340858885014209ca026c479009a1e14033818f04e501360e3804c808b140c3678504801f003c0898017001d008e2828503021a086a00bc0dd049a1c44333818702a608da007c03100ee008c0078187042a02dc03e400f80b2008c004800b001e10844da8507075e166434a8421143a08140de81c1035201142a6854b081a0b7c0a088b2801f002402c8077030e019c00b8507021a042c017800e802f061c23c81c70412003c0c781990601003e007801704f501de011801d0015008e2fd8059001600244578031030e06642f2817910fa008c23c85070142053a011c0a30f3e232421d868105520ab401180770d11016602c8113017501660578059018217d202cc0af00b2030407340598176002401880590015030608e80fe81770c8c00540af8012002c05780bb0c921a6408f85f481770c8c018805901ce034c07f805f0173045408083ea80b308141dc848100b207cc14084c7065206f40f680e3107502be00580ad803a0c8a04fc0d501ca0f2c074409b81aa02ea032c065025500ce082803280a31b941c586b502121b72019c075051d002e019800a800301d406a806700e60a3c0ee80e5000100ce06a8073015e1364147809f02d5003603981288017037c004800b006600c4006805102c61acc33d40518d660142006c00d012212043cf828501fe051c0cf805480a31204098879f0cd601fc04d80af041a022402f834f00a1013610488848017013400580db0be90136005800900660134018409183fa183a026c00d03fa039c09885f901fe017c0a3804d0126057c08d80a900fb02fc19d404d801a07f40738481075e01341668134809b24042ff403381be1a4400480330062199c2408049075e01340a6814701710136049815d01fd012606184fc8067002417f80308017012400580df0c91002e018800b0092030406f867b00120134166839101a6081403f80dd00fa11e404881c101f200cc08b80f3015a0faa048c9a9005d01f6102843b05520ab40e084cb01221542026c00910b61ad2005c0490182002c4ac404980620124004804d0d3201fc03e811f81a603fc21b805f099a1c9408d407d89e626f40ba8632809b0024024807f00fa0e4402680d3023d04d610284810996131c49e81f309ee0aa426884ed0ada0ca42d085c1069212cc04881d8823f120410282cb075e046c265805f066e006c07280b9815e0222026c07f009201f40048131009a02e405980930bb901360048049026201fc486839100120124098807f027204ec4258249009a024c05085dc80fb002403e80d3023e0b2a07fc0af0136022203ec009026201f43354049809201fc333803101a6002424080ff09fa047e1d7811b015e026c0b340ff8902199c069807f01860ebc08d8063077a0ed424088c9133e21f422a80a3030e1792061c93d09ee07cc15484ed05f1012603f800909e605d416583af009102ee0828234812b01d406a80948043017c08d811501da04041e881d70042) (ReplayFast.packedGroup 5 0xebc0a787a3080a00f406c80190015007e018806300f61a24027807912a2019a00bc0ad0013010c001800d0011002e005801f002e0bc4162845d07dd002600180590e220022005c34100821dfc46c8045006d002633d86710772012c3388633077209d41b780090cd61e8c1a08069080a048400580dd003f005c16285910b1a15ac04c806d0295005e3cb87bb007201840a581a7143e1592005c66b0c6619c402e80890bf20b4402280b4801301f402f4003800601bc00540038086002c027800b002e037402c800904ea000c00f80d1024a21ec28383af03120094357810f00c200fc4274025875e01ac086876308c220dc131401f8e22021c0498057004a177200bc01f00160164004808700f60e643888016804b0d7c03840178bf219ac044863300ba21ec06b82bd024a0a9414e85070432005c085846110950026338804f0006009413a802d00121ab41a080a500b218fc0928507075e1e8c20283db09e601240308461007e10441878034805b000c01282750c0a035c28383af00b218fc03d81250d5a1e8c0a280608017002c018809d06450026004807a8017010c00f836f005a1c4402c827505c2002a016c05900f5007e388801e801719c433d866b0c6623ac274802d04b615f42bd85830b1a0b143dd8159083a002c193402d8ce220ac33d402781da00b40998137082e009a044c5f90cd61dfc319407b810e004c03180f1072d01be081806e80bb18cc2fc805d0cd5002604b8008802b0054004405b80b60022027c04f001100d601a80f480f306b4004407784ca0022038c1eb001101be066800880d707e4004401380260022033c2c70011018e03c800880bf07dc004405982a2002202bc19d0011014e01a855a80a300d42134047887a002201bc2c50d4a16340a285af006d01160d381ff037d010e0b88008806b10cc004401787fa031c0d2821c801f00e416b4009801e00c43888009001e19c40498035009202840cc85d2801712bc4444009801e1b7400b800b00120a2c0388042806b003c02186710126015c14381c5046d008e09b813303ba105c044812f00f606ca010c0a30a7d003e0058017008e00440118051001e008401a818d10e900d601a8237008a09cc14181568043019c00780210016002400b80110c66000c06b86730126014c13c80fd10b61774047866b015602a4053834506f2022c1eb82ce80a703f4015c09300561772028c00f008e1c4403b867a8047008c348402b82020d1402f8062801f002c0048017004223840928407034a003a010c00b0022019c01580210c6a18e410940218056019c01085f50bf20904035402180ce00ac029806f0012)) (q (ReplayFast.packedGroup 4 0x3c000863300ea259c004400f801e020c00781110e22024c00580bd00ae00aa007c043000b1c44001c00100b2092c31981ab000606f43bd81fb0099000e0998023082e01dc3f580268003000c00a80430e22001400186710002005c03f800b027204ec03b802f1095002e049890d02ca02cc2ee400180060002002c0050015001e050805a800b1c4400880590cf619ac319867104ea001400f825b0afe028c0078013000e033c11d401f89d2234449c88b705e60c9c00780a30a8e01441c2400f854a1d0a002c4e9003e096c2be858d058a003c0108005070a235c029401f89d2234409284f9127222dc15d83270b1a0b14288800f097a0b6401f87d105de049c11d82290245004e1138229000d003e152800e8023004c00888ae803704e409d884a80270164001801f0e2219ec27486330ce209d4166807b0ce62344009825b0afa15fc2c1858d0586249c1f283e9064e0ae423e84a3098d004e33884e911a20e4403a8063059a004c3c087d7116e24e423c83af057600ec2c682c3124e1f741eb80c500360d2c0238093005204040ef8361016602c200fc0590e22018c2fc818100f619ca00cc0310e22005e0968666801700c404e88ae80130354082803300aa0212001c0430012000c00b801d0cce016400f8681068218d4009804f00f2) (q (ReplayFast.packedGroup 3 0x7403f800b000e006a000c04300020062001c8af0003010c0018005001a1c4400080d5001219ac0088633035601cc032800f0ce50046123809a801f0afc000400d80060004040800d0dba0efc403400d89d2201c00040038e220004004866b0682000c02c8633095206ac06e82750222002c1d7840b011a1012004c043001200340078059002200243f78078802300043bd863e801f0164000877b0c65002600480830002003c00480130e0a127c008871101aa01d40058073013e03aa009c05913650026021800880231dec00040098012003c02c800100221922004c00f001200040dc801184961dec04a40098e22) (ReplayFast.packedGroup 0 0x86000c0b180010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  intro h3 h10 h14 h22 h27 h28 h31 h33 h44 h52 h56 h58 h60 h64 h82 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z1191 56),Z2439,Z3949⟩,⟨(R u71 Z327 71),Z1637,(R u56 Z2764 56),Z4067⟩,⟨(R u93 Z631 93),(R u101 Z1898 101),(R (R Z3205 u122 122) u125 125),(R u93 Z631 93)⟩,⟨(R u65 Z856 65),Z2218,Z3603,(R u65 Z856 65)⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),(R u57 (R u27 Z1239 27) 57),(R u57 Z2490 57),(R Z3970 u14 14)⟩,⟨Z386,Z1725,(R u56 Z2807 56),Z4092⟩,⟨(R u7 Z714 7),(R u101 Z1941 101),(R Z3260 u125 125),(R u7 Z714 7)⟩,⟨(R u82 Z913 82),(R u101 Z2304 101),Z3690,(R u82 Z913 82)⟩⟩,⟨⟨Z161,Z1431,Z2613,Z3991⟩,⟨(R Z488 u106 106),(R (R Z1787 u3 3) u33 33),(R u56 Z2869 56),Z4118⟩,⟨Z768,(R u56 Z2028 56),Z3322,Z768⟩,⟨(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148),(R Z2354 u14 14),Z3820,(R (R (R (R Z996 u18 18) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z288,(R (R (R Z1525 u14 14) u22 22) u29 29),Z2700,(R Z4012 u22 22)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1868,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4141⟩,⟨Z797,(R u121 Z2109 121),Z3427,Z797⟩,⟨Z1112,Z2389,Z3919,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u56 Z1202 56),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1653 u94 94),(R Z2778 u22 22),Z4071⟩,⟨Z679,Z1905,(R (R Z3210 u94 94) u122 122),Z679⟩,⟨(R u82 Z897 82),Z2222,Z3635,(R u82 Z897 82)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R u57 (R u27 Z1251 27) 57),(R u121 Z2516 121),(R Z3974 u14 14)⟩,⟨(R u65 Z418 65),Z1729,(R u56 Z2813 56),Z4103⟩,⟨(R (R Z728 u31 31) u143 143),(R u37 (R u7 Z1971 7) 37),Z3294,(R (R Z728 u31 31) u143 143)⟩,⟨Z924,(R u101 Z2317 101),Z3742,Z924⟩⟩,⟨⟨Z178,(R (R Z1442 u91 91) u124 124),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3997⟩,⟨(R u27 Z499 27),Z1813,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4122⟩,⟨Z778,Z2033,Z3328,Z778⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),Z2369,Z3825,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R Z296 u69 69),(R u93 Z1583 93),(R Z2722 u181 181),Z4021⟩,⟨Z578,(R u37 Z1875 37),(R u57 Z3106 57),Z4147⟩,⟨Z801,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3473,Z801⟩,⟨(R u7 Z1135 7),Z2401,Z3926,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1213,Z2475,Z3959⟩,⟨(R u7 Z341 7),(R Z1658 u94 94),Z2796,Z4077⟩,⟨Z685,(R u37 Z1910 37),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z685⟩,⟨(R u82 Z903 82),Z2267,Z3651,(R u82 Z903 82)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58) u154 154),(R u121 Z2532 121),(R Z3980 u22 22)⟩,⟨(R Z436 u89 89),(R Z1737 u33 33),Z2824,Z4108⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),(R (R Z3312 u120 120) u124 124),(R u71 Z745 71)⟩,⟨(R Z940 u3 3),Z2330,Z3754,(R Z940 u3 3)⟩⟩,⟨⟨Z184,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2644,(R Z4004 u22 22)⟩,⟨(R u27 Z512 27),Z1822,(R u57 Z2925 57),Z4130⟩,⟨Z785,Z2064,Z3359,Z785⟩,⟨(R u93 Z1060 93),(R Z2376 u106 106),Z3896,(R u93 Z1060 93)⟩⟩,⟨⟨(R u7 Z314 7),(R u93 Z1595 93),(R u101 Z2738 101),(R Z4025 u106 106)⟩,⟨Z593,(R u37 Z1885 37),(R u57 Z3117 57),Z4153⟩,⟨Z808,Z2183,Z3522,Z808⟩,⟨(R u71 Z1167 71),Z2411,Z3938,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1225,Z2485,(R Z3965 u14 14)⟩,⟨(R u71 Z362 71),(R u101 (R u65 Z1704 65) 101),(R Z2801 u120 120),Z4084⟩,⟨(R Z702 u94 94),(R u101 Z1933 101),Z3247,(R Z702 u94 94)⟩,⟨(R u82 Z907 82),(R (R Z2275 u106 106) u124 124),Z3666,(R u82 Z907 82)⟩⟩,⟨⟨Z157,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z2565 u18 18) u52 52) u58 58) u178 178),Z3987⟩,⟨Z477,(R Z1762 u106 106),(R Z2855 u120 120),(R Z4114 u106 106)⟩,⟨(R u71 Z751 71),Z2022,Z3318,(R u71 Z751 71)⟩,⟨Z970,Z2341,Z3773,Z970⟩⟩,⟨⟨Z191,Z1513,Z2677,(R (R Z4008 u22 22) u106 106)⟩,⟨(R Z544 u91 91),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4134 u106 106)⟩,⟨Z791,(R u57 Z2076 57),Z3386,Z791⟩,⟨(R u82 Z1103 82),Z2383,Z3904,(R u82 Z1103 82)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2753,Z4029⟩,⟨Z597,(R u101 Z1891 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4161⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3598,(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z1175 71),Z2430,Z3942,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1199,Z2444,Z3950⟩,⟨(R u71 Z328 71),Z1639,(R u56 Z2765 56),Z4068⟩,⟨(R u93 Z635 93),(R u101 Z1899 101),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u93 Z635 93)⟩,⟨(R u82 Z891 82),Z2219,Z3604,(R u82 Z891 82)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R u57 Z1244 57),(R u57 Z2493 57),(R (R Z3971 u14 14) u106 106)⟩,⟨Z387,Z1726,(R u56 Z2808 56),Z4094⟩,⟨(R u7 Z716 7),Z1957,(R Z3261 u125 125),(R u7 Z716 7)⟩,⟨Z917,(R u101 Z2307 101),Z3691,Z917⟩⟩,⟨⟨(R Z162 u3 3),Z1432,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3992⟩,⟨(R Z490 u106 106),(R (R Z1788 u3 3) u33 33),(R u56 Z2875 56),Z4119⟩,⟨Z775,Z2029,Z3323,Z775⟩,⟨(R u82 Z1010 82),Z2358,Z3821,(R u82 Z1010 82)⟩⟩,⟨⟨Z290,(R (R Z1526 u14 14) u22 22),(R u37 Z2703 37),(R Z4015 u22 22)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1869,(R u121 Z3036 121),Z4142⟩,⟨Z798,(R Z2112 u106 106),Z3469,Z798⟩,⟨(R u82 Z1121 82),Z2392,Z3920,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1203 u22 22),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3954⟩,⟨Z334,(R Z1654 u94 94),Z2784,Z4072⟩,⟨Z680,(R u37 Z1906 37),Z3211,Z680⟩,⟨(R u82 Z899 82),Z2254,Z3644,(R u82 Z899 82)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1288,(R u121 Z2519 121),(R Z3975 u14 14)⟩,⟨(R u65 Z422 65),Z1730,(R u56 Z2815 56),Z4104⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1973 7) 37),Z3300,(R u71 Z736 71)⟩,⟨(R u27 Z926 27),(R u101 Z2320 101),Z3746,(R u27 Z926 27)⟩⟩,⟨⟨Z180,(R (R Z1444 u91 91) u124 124),Z2641,Z3998⟩,⟨(R u27 Z503 27),Z1814,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4123⟩,⟨(R Z779 u14 14),Z2048,Z3351,(R Z779 u14 14)⟩,⟨(R u93 Z1051 93),Z2370,Z3854,(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 Z304 7),Z1588,(R u101 Z2729 101),Z4022⟩,⟨Z582,(R u37 Z1876 37),(R u57 Z3110 57),Z4148⟩,⟨Z802,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3475,Z802⟩,⟨(R u7 Z1139 7),Z2404,Z3928,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1219,Z2477,(R Z3960 u14 14)⟩,⟨(R u7 Z342 7),(R u101 (R u65 Z1692 65) 101),Z2797,Z4078⟩,⟨Z696,(R u37 Z1911 37),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z696⟩,⟨(R u82 Z904 82),(R (R Z2270 u106 106) u124 124),Z3661,(R u82 Z904 82)⟩⟩,⟨⟨Z141,(R (R (R (R Z1313 u10 10) u18 18) u58 58) u154 154),Z2541,Z3981⟩,⟨Z467,Z1750,Z2832,Z4109⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),(R (R Z3315 u120 120) u124 124),(R u71 Z746 71)⟩,⟨Z947,Z2332,Z3756,Z947⟩⟩,⟨⟨Z185,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2645,(R Z4005 u22 22)⟩,⟨(R Z515 u3 3),Z1831,(R u57 Z2926 57),Z4131⟩,⟨Z787,(R u57 Z2067 57),Z3382,Z787⟩,⟨(R u93 Z1064 93),(R Z2377 u106 106),(R Z3898 u14 14),(R u93 Z1064 93)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1604 u91 91),(R u101 Z2742 101),Z4026⟩,⟨Z594,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3158,Z4156⟩,⟨Z809,Z2188,Z3524,Z809⟩,⟨(R u71 Z1169 71),Z2414,(R Z3939 u14 14),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1230 u120 120),Z2486,(R Z3967 u14 14)⟩,⟨(R u71 Z364 71),Z1712,(R Z2802 u120 120),(R Z4086 u106 106)⟩,⟨(R Z703 u94 94),(R u101 Z1936 101),Z3257,(R Z703 u94 94)⟩,⟨(R u82 Z908 82),Z2276,Z3668,(R u82 Z908 82)⟩⟩,⟨⟨Z158,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z2567 u18 18) u52 52) u58 58) u178 178),Z3988⟩,⟨Z478,(R Z1763 u106 106),(R Z2856 u120 120),(R Z4115 u106 106)⟩,⟨Z758,(R u56 Z2023 56),Z3319,Z758⟩,⟨Z976,Z2343,Z3774,Z976⟩⟩,⟨⟨Z284,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2683,(R Z4009 u22 22)⟩,⟨(R Z545 u91 91),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2936 121),(R Z4135 u106 106)⟩,⟨Z794,(R u57 Z2080 57),Z3388,Z794⟩,⟨Z1105,Z2385,Z3910,Z1105⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u56 Z2754 56),Z4032⟩,⟨Z598,(R u101 Z1892 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4167⟩,⟨(R u82 (R u65 Z843 65) 82),Z2198,Z3599,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1182,Z2432,Z3945,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z1200 56),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3951 u106 106)⟩,⟨(R u71 Z331 71),Z1650,(R u56 Z2767 56),Z4069⟩,⟨(R u93 Z644 93),(R u101 Z1901 101),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u93 Z644 93)⟩,⟨(R u82 Z892 82),Z2220,Z3613,(R u82 Z892 82)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R u57 Z1245 57),(R u57 Z2497 57),(R Z3972 u14 14)⟩,⟨(R (R Z410 u10 10) u137 137),Z1727,(R u56 Z2810 56),Z4100⟩,⟨(R u7 Z720 7),Z1958,(R Z3263 u125 125),(R u7 Z720 7)⟩,⟨(R u27 Z919 27),(R u101 Z2311 101),Z3692,(R u27 Z919 27)⟩⟩,⟨⟨(R Z163 u3 3),Z1434,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3993⟩,⟨Z493,(R (R Z1791 u3 3) u33 33),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4120⟩,⟨Z776,(R u56 Z2030 56),Z3324,Z776⟩,⟨(R u82 Z1011 82),Z2359,Z3823,(R u82 Z1011 82)⟩⟩,⟨⟨Z291,(R u93 Z1581 93),(R u37 Z2712 37),(R Z4016 u22 22)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1870,(R u121 Z3037 121),Z4145⟩,⟨Z799,Z2122,Z3470,Z799⟩,⟨(R Z1126 u94 94),Z2394,(R Z3922 u106 106),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1209,Z2465,Z3955⟩,⟨(R u7 Z339 7),(R Z1655 u94 94),Z2786,Z4073⟩,⟨Z682,(R u37 Z1907 37),Z3225,Z682⟩,⟨(R u82 Z901 82),Z2256,Z3645,(R u82 Z901 82)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z1310 u18 18) u28 28) u58 58) u154 154),(R u121 Z2525 121),(R Z3978 u14 14)⟩,⟨(R u65 Z424 65),Z1732,Z2817,(R Z4105 u106 106)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),Z3306,(R u71 Z739 71)⟩,⟨(R u27 Z932 27),(R Z2325 u125 125),Z3752,(R u27 Z932 27)⟩⟩,⟨⟨Z182,(R (R Z1445 u91 91) u124 124),Z2642,(R Z3999 u22 22)⟩,⟨(R u27 Z505 27),Z1818,(R u57 Z2923 57),Z4128⟩,⟨(R Z780 u14 14),Z2052,Z3352,(R Z780 u14 14)⟩,⟨(R u93 Z1054 93),Z2371,Z3866,(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z305 7),Z1589,(R u101 Z2732 101),Z4023⟩,⟨Z588,(R u37 Z1879 37),(R u57 Z3111 57),Z4151⟩,⟨Z803,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3501,Z803⟩,⟨(R u7 Z1148 7),Z2406,Z3930,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,Z2483,(R (R Z3961 u14 14) u22 22)⟩,⟨(R u7 Z343 7),(R u101 (R u65 Z1698 65) 101),Z2798,Z4080⟩,⟨(R Z699 u94 94),(R u37 Z1913 37),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R Z699 u94 94)⟩,⟨(R u82 Z905 82),(R (R Z2272 u106 106) u124 124),Z3663,(R u82 Z905 82)⟩⟩,⟨⟨Z155,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3984⟩,⟨Z469,Z1754,Z2843,Z4112⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),(R (R Z3316 u120 120) u124 124),(R u71 Z748 71)⟩,⟨Z950,Z2335,Z3757,Z950⟩⟩,⟨⟨Z186,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2646,(R Z4006 u22 22)⟩,⟨Z523,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2927 57),(R Z4132 u106 106)⟩,⟨Z788,(R u57 Z2070 57),Z3384,Z788⟩,⟨(R u93 Z1067 93),(R Z2380 u106 106),Z3900,(R u93 Z1067 93)⟩⟩,⟨⟨(R u7 Z316 7),Z1606,(R u101 Z2745 101),Z4027⟩,⟨Z595,(R u101 Z1889 101),Z3178,Z4157⟩,⟨Z811,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3546,Z811⟩,⟨(R u71 Z1171 71),Z2418,Z3940,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z35,(R Z1233 u120 120),Z2487,(R Z3968 u14 14)⟩,⟨(R u71 Z368 71),Z1723,(R Z2805 u120 120),Z4088⟩,⟨(R Z704 u94 94),(R u101 Z1939 101),(R Z3258 u125 125),(R Z704 u94 94)⟩,⟨(R u82 Z909 82),(R u37 Z2278 37),Z3670,(R u82 Z909 82)⟩⟩,⟨⟨Z159,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2588 u122 122),Z3989⟩,⟨Z480,Z1765,(R u56 Z2862 56),Z4116⟩,⟨Z764,(R u56 Z2025 56),Z3320,Z764⟩,⟨(R (R (R (R Z992 u18 18) u28 28) u52 52) u148 148),Z2346,Z3810,(R (R (R (R Z992 u18 18) u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z285,(R (R Z1522 u22 22) u29 29),(R (R Z2698 u120 120) u124 124),(R Z4010 u22 22)⟩,⟨Z546,Z1861,(R u121 Z2937 121),(R Z4138 u106 106)⟩,⟨Z795,(R u121 Z2102 121),Z3390,Z795⟩,⟨(R u82 Z1108 82),Z2386,Z3914,(R u82 Z1108 82)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u56 Z2755 56),Z4033⟩,⟨Z599,(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z599⟩,⟨(R u82 (R u65 Z847 65) 82),Z2205,Z3601,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1187,Z2435,Z3947,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u56 Z1201 56),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3952⟩,⟨(R u71 Z332 71),Z1651,Z2770,(R Z4070 u106 106)⟩,⟨(R Z647 u69 69),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z647 u69 69)⟩,⟨(R u82 Z895 82),Z2221,Z3632,(R u82 Z895 82)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1250 27) 57),(R Z2511 u33 33),(R Z3973 u14 14)⟩,⟨(R u65 Z415 65),Z1728,(R u56 Z2811 56),Z4102⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1962 7) 37),Z3293,(R u7 Z723 7)⟩,⟨(R u27 Z922 27),(R u101 Z2313 101),Z3696,(R u27 Z922 27)⟩⟩,⟨⟨(R Z164 u3 3),Z1437,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3994⟩,⟨(R u27 Z496 27),Z1799,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4121⟩,⟨Z777,(R u56 Z2031 56),Z3327,Z777⟩,⟨Z1021,Z2365,Z3824,Z1021⟩⟩,⟨⟨Z293,(R u93 Z1582 93),(R u37 Z2714 37),Z4019⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u37 Z1873 37),(R u121 Z3039 121),Z4146⟩,⟨Z800,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3472,Z800⟩,⟨Z1129,Z2398,Z3924,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1210,Z2473,Z3958⟩,⟨(R u7 Z340 7),(R Z1656 u94 94),Z2788,Z4074⟩,⟨Z683,(R u37 Z1908 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z683⟩,⟨(R u82 Z902 82),Z2258,Z3647,(R u82 Z902 82)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u121 Z2529 121),(R Z3979 u14 14)⟩,⟨(R u65 Z431 65),(R Z1734 u33 33),Z2821,Z4106⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),(R (R Z3311 u120 120) u124 124),(R u71 Z742 71)⟩,⟨(R u27 Z935 27),Z2329,Z3753,(R u27 Z935 27)⟩⟩,⟨⟨Z183,(R u93 Z1487 93),Z2643,(R Z4002 u22 22)⟩,⟨(R u27 Z509 27),Z1819,(R u57 Z2924 57),Z4129⟩,⟨(R Z782 u14 14),Z2055,Z3353,(R Z782 u14 14)⟩,⟨(R u93 Z1058 93),Z2375,Z3868,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z306 7),(R u93 Z1594 93),(R u101 Z2736 101),Z4024⟩,⟨Z591,(R u37 Z1880 37),(R u57 Z3116 57),Z4152⟩,⟨Z804,Z2170,Z3505,Z804⟩,⟨(R u71 Z1163 71),Z2408,Z3936,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2484,(R Z3962 u14 14)⟩,⟨(R u7 Z344 7),(R u101 (R u65 Z1703 65) 101),Z2799,Z4083⟩,⟨(R Z701 u94 94),(R u101 Z1932 101),Z3244,(R Z701 u94 94)⟩,⟨(R u82 Z906 82),(R (R Z2273 u106 106) u124 124),Z3665,(R u82 Z906 82)⟩⟩,⟨⟨Z156,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),Z3986⟩,⟨Z472,(R Z1760 u106 106),Z2850,Z4113⟩,⟨(R u71 Z749 71),Z2011,Z3317,(R u71 Z749 71)⟩,⟨(R Z964 u91 91),Z2340,Z3769,(R Z964 u91 91)⟩⟩,⟨⟨Z187,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2676,(R Z4007 u22 22)⟩,⟨(R Z540 u91 91),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2928 57),(R Z4133 u106 106)⟩,⟨Z790,(R u57 Z2074 57),Z3385,Z790⟩,⟨(R Z1072 u69 69),Z2382,(R Z3902 u22 22),(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1620,(R Z2748 u125 125),Z4028⟩,⟨Z596,(R u101 Z1890 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4160⟩,⟨(R u1 Z827 1),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3551,(R u1 Z827 1)⟩,⟨(R u71 Z1174 71),Z2420,(R Z3941 u22 22),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1234 u120 120),Z2488,(R Z3969 u14 14)⟩,⟨(R u71 Z370 71),Z1724,Z2806,Z4090⟩,⟨(R u7 Z710 7),(R u101 Z1940 101),(R Z3259 u125 125),(R u7 Z710 7)⟩,⟨(R u82 Z910 82),(R Z2299 u173 173),Z3689,(R u82 Z910 82)⟩⟩,⟨⟨Z160,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2594,(R Z3990 u106 106)⟩,⟨Z483,Z1773,(R u56 Z2863 56),Z4117⟩,⟨Z765,(R u56 Z2027 56),Z3321,Z765⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R Z2353 u14 14),Z3818,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z287,(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R Z2699 u120 120) u124 124),(R Z4011 u22 22)⟩,⟨Z551,Z1866,(R u121 Z2942 121),(R Z4139 u106 106)⟩,⟨Z796,(R u121 Z2106 121),Z3425,Z796⟩,⟨(R u82 Z1109 82),Z2388,Z3916,(R u82 Z1109 82)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2758,Z4066⟩,⟨(R u93 Z628 93),(R u101 Z1896 101),Z3198,(R u93 Z628 93)⟩,⟨(R u65 Z849 65),Z2217,Z3602,(R u65 Z849 65)⟩,⟨(R u56 Z1189 56),Z2437,Z3948,(R u56 Z1189 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
